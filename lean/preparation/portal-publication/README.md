# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kalmykov–Karp Conjecture 3 on negative real zeros of generalized hypergeometric functions

## Original statement

    Let $\mathbf a=(a_1,\ldots,a_p)\in\mathbb R^p$ and $\mathbf b=(b_1,\ldots,b_q)\in\mathbb R^q$. With $(x)_n=\prod_{r=0}^{n-1}(x+r)$ and empty products equal to one, define
    
    $$
    {}_pF_q(\mathbf a;\mathbf b;z)
    =\sum_{n=0}^{\infty}
      \frac{\prod_{i=1}^{p}(a_i)_n}{n!\,\prod_{j=1}^{q}(b_j)_n}\,z^n .
    $$
    
    Under the stated assumptions, must every zero $z\in\mathbb C$ of this function lie on the strictly negative real axis?

## Source or original work

    S. I. Kalmykov and D. B. Karp proposed Conjecture 3 in §3 of arXiv:1611.06724v1 (2016). Alan D. Sokal gave the later written disproof in arXiv:2204.01045v1 (2022), Theorem 5 and Appendix A.

## Definitions and assumptions

    Take $p,q$ to be nonnegative integers with $p<q$. Require $b_j>0$ for every $1\le j\le q$ and $a_k>b_k$ for every $1\le k\le p$. The defining series converges for all $z\in\mathbb C$.
