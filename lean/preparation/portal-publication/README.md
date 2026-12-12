# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mane’s Conjecture 8.8 on a strict bound for negative-index Fibonacci root amplitudes

## Original statement

    For every $k,q,r\in\mathbb{N}$ and $n\in\mathbb{Z}$ satisfying
    $$
    k\ge 3,\qquad n<0,\qquad 1\le r<k,\qquad 1-n=qk+r,\qquad q>k+r+1,
    $$
    prove or disprove the strict inequality
    $$
    \zeta_{n,k}<\frac{q}{r}.
    $$

## Source or original work

    S. R. Mane, version five of the preprint on identically vanishing generalized Fibonacci polynomials, dated October twenty-six, 2026. Section Eight, subsection Five, Conjecture Eight dot Eight, Equation Eight dot Thirteen, the positive remainder case.

## Definitions and assumptions

    The polynomials $\mathcal F_{m,k}(x)\in\mathbb{Z}[x]$ are initialized by $\mathcal F_{1,k}(x)=1$ and $\mathcal F_{m,k}(x)=0$ for $2-k\le m\le 0$. For $m\le 1-k$, extend them to lower indices by
    $$
    \mathcal F_{m,k}(x)=\mathcal F_{m+k,k}(x)-\sum_{j=1}^{k-1}x^{j}\mathcal F_{m+j,k}(x).
    $$
    If $\mathcal F_{n,k}$ is nonzero and has nonzero complex roots, define $\zeta_{n,k}$ as the maximum of $|z|^k$ over those roots $z$. Set $\zeta_{n,k}=0$ when the polynomial vanishes identically or has no nonzero complex roots. The integers $q$ and $r$ are the quotient and remainder of $1-n$ upon division by $k$. The bound uses the real quotient $\frac{q}{r}$.
