# Squarefree roots of near-perfect squares

If a near-perfect square has its square root $m$ as the omitted divisor and $m$ is squarefree, Lean verifies that every prime divisor of $m$ is $1$ modulo $3$. An exact rational calculation then requires at least 192 distinct prime divisors. The existence question remains open. [McCormack and Zelinsky, Question 40](https://arxiv.org/html/2312.11661v4#Thmtheorem40) · [Frozen Lean target](../../lean/targets/proposition/Target.lean)

Adding the omitted divisor and the square itself to the sum gives $\sigma(m^2)=m(2m+1)$. For squarefree $m$, the left side is $\prod_{q\mid m}(1+q+q^2)$ over prime divisors. If a prime $p\equiv2\pmod3$ divides this product, one factor vanishes modulo $p$. This would give a nonzero cube root of unity in $\mathbb F_p$. Since $p-1\equiv1\pmod3$, the root must be $1$. That would force $p\mid3$, a contradiction.

If $3$ divides $m$ and there are at least two other prime factors, each gives a factor $1+q+q^2$ divisible by $3$. Then $9$ divides $\sigma(m^2)$, whereas $m$ is squarefree and $2m+1$ is coprime to $3$. With zero or one other prime divisor the divisor sum is strictly below $2m^2$. Lean checks both exclusions.

Since $(1+p+p^2)/p^2$ decreases with $p$, the ratio $\sigma(m^2)/m^2$ for at most 191 allowed prime divisors is at most the product of these ratios for the first 191 primes congruent to $1$ modulo $3$. The script below computes this product using exact rationals and checks that it is below $2$. For instance, at $m=91=7\cdot13$ both primes pass the residue restriction and the divisor sum is $57\cdot183=10{,}431$, below the required $16{,}653$.

## Verification

With Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, put this directory and the built dependency libraries on `LEAN_PATH`. From this directory run `lean --trust=0 -DwarningAsError=true -o Target.olean ../../lean/targets/proposition/Target.lean`, then `lean --trust=0 -DwarningAsError=true SquarefreeRoot.lean`. The axiom audit reports `propext`, `Classical.choice` and `Quot.sound`.

Run `python3 abundancy-bound.py` to replay the inequality. It reports $2689$ as the 191st eligible prime and $2707$ as the 192nd, with the products respectively below and above $2$. Original files in this directory are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
