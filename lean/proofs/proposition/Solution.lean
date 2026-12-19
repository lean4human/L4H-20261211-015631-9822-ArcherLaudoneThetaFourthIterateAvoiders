import Target

def AL.image (permutation : List ℕ) (label : ℕ) : ℕ :=
  permutation.getD (label - 1) 0

def AL.cycleFrom (permutation : List ℕ) (label : ℕ) : List ℕ :=
  label :: ((List.range permutation.length).map
    fun i => (AL.image permutation)^[i + 1] label).takeWhile (· ≠ label)

def AL.theta (permutation : List ℕ) : List ℕ :=
  ((List.range' 1 permutation.length).filter fun label =>
    decide (∀ value ∈ AL.cycleFrom permutation label, value ≤ label)).flatMap
    (AL.cycleFrom permutation)

def AL.contains (pattern permutation : List ℕ) : Prop :=
  ∃ rankValues : ℕ → ℕ,
    (∀ i, 1 ≤ i → i < pattern.length → rankValues i < rankValues (i + 1)) ∧
    (∀ i, 1 ≤ i → i ≤ pattern.length → rankValues i ∈ permutation) ∧
    (pattern.map rankValues).Sublist permutation

def AL.fixedAvoiders (n : ℕ) (pattern : List ℕ) : Set (List ℕ) :=
  {permutation | permutation.Perm (List.range' 1 n) ∧
    ¬ AL.contains pattern permutation ∧ (AL.theta^[4]) permutation = permutation}

noncomputable def AL.series (pattern : List ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((AL.fixedAvoiders n pattern).ncard : ℤ)

def AL.tri (s : List ℕ) : Bool :=
  match s with
  | [x, y, z] => decide (z < x ∧ x < y)
  | _ => false

def AL.has231 (p : List ℕ) : Bool := (p.sublistsLen 3).any AL.tri

theorem AL.contains_iff (p : List ℕ) : AL.contains [2, 3, 1] p ↔ AL.has231 p = true := by
  constructor
  · rintro ⟨r, hlt, -, hsub⟩
    have h1 := hlt 1 le_rfl (by simp)
    have h2 := hlt 2 (by norm_num) (by simp)
    simp only [Nat.reduceAdd] at h1 h2
    simp only [AL.has231, List.any_eq_true]
    refine ⟨[r 2, r 3, r 1], ?_, ?_⟩
    · rw [List.mem_sublistsLen]
      exact ⟨by simpa using hsub, rfl⟩
    · simp [AL.tri]
      omega
  · intro h
    simp only [AL.has231, List.any_eq_true, List.mem_sublistsLen] at h
    obtain ⟨s, ⟨hsub, hlen⟩, hf⟩ := h
    rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, s⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp only [AL.tri, decide_eq_true_eq] at hf
      refine ⟨fun i => if i = 1 then z else if i = 2 then x else y, ?_, ?_, ?_⟩
      · intro i hi hi3
        simp only [List.length_cons, List.length_nil] at hi3
        interval_cases i <;> simp <;> omega
      · intro i hi hi3
        simp only [List.length_cons, List.length_nil] at hi3
        have hx : x ∈ p := hsub.subset (by simp)
        have hy : y ∈ p := hsub.subset (by simp)
        have hz : z ∈ p := hsub.subset (by simp)
        interval_cases i <;> simpa
      · simpa using hsub
    · simp at hlen

def AL.L (n : ℕ) : List (List ℕ) :=
  (List.range' 1 n).permutations'.filter
    fun p => !AL.has231 p && decide ((AL.theta^[4]) p = p)

theorem AL.ncard_eq (n : ℕ) : (AL.fixedAvoiders n [2, 3, 1]).ncard = (AL.L n).length := by
  have hset : AL.fixedAvoiders n [2, 3, 1] = ↑((AL.L n).toFinset) := by
    ext p
    simp [AL.fixedAvoiders, AL.L, List.mem_permutations', AL.contains_iff]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup]
  exact ((List.permutations_perm_permutations' _).nodup_iff.mp
    (List.nodup_permutations _ (List.nodup_range' 1))).filter _

theorem AL.len0 : (AL.L 0).length = 1 := by decide +kernel
theorem AL.len1 : (AL.L 1).length = 1 := by decide +kernel
theorem AL.len2 : (AL.L 2).length = 2 := by decide +kernel
theorem AL.len4 : (AL.L 4).length = 7 := by decide +kernel
theorem AL.len5 : (AL.L 5).length = 13 := by decide +kernel
theorem AL.len6 : (AL.L 6).length = 25 := by decide +kernel

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro H
  have H' : ∀ pattern ∈ ({[2, 3, 1], [3, 1, 2]} : Set (List ℕ)),
      AL.series pattern * (1 - PowerSeries.X - PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 4 -
        PowerSeries.X ^ 5 - PowerSeries.X ^ 6) = 1 := H
  have h := H' [2, 3, 1] (by simp)
  set A := AL.series [2, 3, 1] with hA
  have e : A * (1 - PowerSeries.X - PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 4 -
      PowerSeries.X ^ 5 - PowerSeries.X ^ 6) =
      A - A * PowerSeries.X ^ 1 - A * PowerSeries.X ^ 2 - A * PowerSeries.X ^ 4 -
        A * PowerSeries.X ^ 4 - A * PowerSeries.X ^ 5 - A * PowerSeries.X ^ 6 := by ring
  have v : ∀ n, PowerSeries.coeff n A = ((AL.L n).length : ℤ) := by
    intro n
    simp only [hA, AL.series, PowerSeries.coeff_mk, AL.ncard_eq]
  have h6 := congrArg (PowerSeries.coeff 6) h
  rw [e] at h6
  simp only [map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one, v] at h6
  norm_num at h6
  simp only [AL.len0, AL.len1, AL.len2, AL.len4, AL.len5, AL.len6] at h6
  norm_num at h6
