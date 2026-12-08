import Mathlib

open scoped BigOperators

/-- All positive proper divisors except the specified proper divisor sum to the integer. -/
def q40NearPerfectOmitting (n k : ℕ) : Prop :=
  0 < n ∧ k ∈ n.properDivisors ∧ ∑ d ∈ n.properDivisors.erase k, d = n

/-- McCormack and Zelinsky, arXiv:2312.11661v4, Question 40. -/
def wishpool_target_prop : Prop :=
  ∃ m : ℕ, 0 < m ∧ q40NearPerfectOmitting (m ^ 2) m
