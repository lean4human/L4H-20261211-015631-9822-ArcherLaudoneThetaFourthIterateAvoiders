import Mathlib

def wishpool_target_prop : Prop :=
  let image (permutation : List ℕ) (label : ℕ) : ℕ :=
    permutation.getD (label - 1) 0
  let cycleFrom (permutation : List ℕ) (label : ℕ) : List ℕ :=
    label :: ((List.range permutation.length).map
      fun i => (image permutation)^[i + 1] label).takeWhile (· ≠ label)
  let theta (permutation : List ℕ) : List ℕ :=
    ((List.range' 1 permutation.length).filter fun label =>
      decide (∀ value ∈ cycleFrom permutation label, value ≤ label)).flatMap
      (cycleFrom permutation)
  let contains (pattern permutation : List ℕ) : Prop :=
    ∃ rankValues : ℕ → ℕ,
      (∀ i, 1 ≤ i → i < pattern.length → rankValues i < rankValues (i + 1)) ∧
      (∀ i, 1 ≤ i → i ≤ pattern.length → rankValues i ∈ permutation) ∧
      (pattern.map rankValues).Sublist permutation
  let fixedAvoiders (n : ℕ) (pattern : List ℕ) : Set (List ℕ) :=
    {permutation | permutation.Perm (List.range' 1 n) ∧
      ¬ contains pattern permutation ∧ (theta^[4]) permutation = permutation}
  let series (pattern : List ℕ) : PowerSeries ℤ :=
    PowerSeries.mk fun n => ((fixedAvoiders n pattern).ncard : ℤ)
  let x : PowerSeries ℤ := PowerSeries.X
  ∀ pattern ∈ ({[2, 3, 1], [3, 1, 2]} : Set (List ℕ)),
    series pattern * (1 - x - x ^ 2 - 2 * x ^ 4 - x ^ 5 - x ^ 6) = 1
