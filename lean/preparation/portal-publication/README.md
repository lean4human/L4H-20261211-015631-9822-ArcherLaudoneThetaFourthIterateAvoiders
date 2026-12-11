# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Archer–Laudone’s fourth-iterate formula for 231- and 312-avoiders

## Original statement

    For each $\sigma\in\{231,312\}$ and each integer $n\ge 0$, let $f_n^4(\sigma)$ count the permutations $\pi\in S_n$ that avoid $\sigma$ and satisfy $\theta^4(\pi)=\pi$. The empty permutation is included at $n=0$.
    
    Let $F_\sigma^4(x)=\sum_{n\ge 0} f_n^4(\sigma)x^n$. Archer and Laudone conjecture the following identity of formal power series for each of the two patterns.
    
    $$
    F_\sigma^4(x)=\frac{1}{1-x-x^2-2x^4-x^5-x^6}.
    $$

## Source or original work

    Kassie Archer and Robert P. Laudone, Pattern avoidance and the fundamental bijection, arXiv:2407.06338v1 (8 July 2024), DOI 10.48550/arXiv.2407.06338. Section 5, page 19, the second displayed formula in Conjecture 5.6, for the fourth iterate.

## Definitions and assumptions

    Here $S_n$ is the symmetric group on $[n]=\{1,\ldots,n\}$. A permutation $\pi=\pi_1\cdots\pi_n$ contains the classical pattern $\sigma=\sigma_1\sigma_2\sigma_3$ if there are indices $1\le i_1<i_2<i_3\le n$ such that $\pi_{i_r}<\pi_{i_s}$ if and only if $\sigma_r<\sigma_s$ for all $r,s\in\{1,2,3\}$. It avoids the pattern if no such indices exist.
    
    To form the fundamental bijection $\theta(\pi)$, write each cycle of $\pi$ starting at its largest entry and following the action of $\pi$. Order the cycles by increasing largest entry and erase the parentheses to obtain the one-line notation of $\theta(\pi)$. The notation $\theta^4$ means four compositions of this map. The pattern-avoidance condition is imposed on $\pi$ itself, and the fixed-point condition allows periods dividing four.
