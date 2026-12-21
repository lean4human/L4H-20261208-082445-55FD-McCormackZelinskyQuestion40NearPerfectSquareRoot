import Target

open scoped BigOperators ArithmeticFunction.sigma

namespace NearPerfectSquare

theorem sigma_from_redundant_root {m : ℕ} (h : q40NearPerfectOmitting (m ^ 2) m) :
    σ 1 (m ^ 2) = 2 * m ^ 2 + m := by
  obtain ⟨_, mem, total⟩ := h
  have restored := Finset.sum_erase_add (m ^ 2).properDivisors (fun d => d) mem
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    ← restored, total]
  omega

private theorem sigma_square_of_squarefree {m : ℕ} (nonzero : m ≠ 0) (squarefree : Squarefree m) :
    σ 1 (m ^ 2) = ∏ p ∈ m.primeFactors, (1 + p + p ^ 2) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (pow_ne_zero 2 nonzero), Nat.primeFactors_pow _ (by decide)]
  apply Finset.prod_congr rfl
  intro p member
  have single := Nat.factorization_eq_one_of_squarefree squarefree
    (Nat.prime_of_mem_primeFactors member) (Nat.dvd_of_mem_primeFactors member)
  rw [Nat.factorization_pow]
  simp [single, Finset.sum_range_succ]

private theorem no_prime_two_mod_three_dvd_factor {p : ℕ} (prime : p.Prime)
    (residue : p % 3 = 2) (q : ℕ) : ¬ p ∣ 1 + q + q ^ 2 := by
  intro dvd
  let : Fact p.Prime := ⟨prime⟩
  let x : ZMod p := q
  have poly : 1 + x + x ^ 2 = 0 := by
    have zero := (ZMod.natCast_eq_zero_iff (1 + q + q ^ 2) p).mpr dvd
    simpa [x] using zero
  have nonzero : x ≠ 0 := by
    intro h
    simp [h] at poly
  have cube : x ^ 3 = 1 := by
    calc
      x ^ 3 = (x - 1) * (1 + x + x ^ 2) + 1 := by ring
      _ = 1 := by simp [poly]
  have powOne := ZMod.pow_card_sub_one_eq_one nonzero
  have div : p - 1 = 3 * (p / 3) + 1 := by omega
  rw [div, pow_add, pow_mul, cube, one_pow, one_mul, pow_one] at powOne
  rw [powOne] at poly
  have threeZero : (3 : ZMod p) = 0 := by
    convert poly using 1
    norm_num
  have dividesThree := (ZMod.natCast_eq_zero_iff 3 p).mp threeZero
  have cases : p = 1 ∨ p = 3 := (Nat.dvd_prime Nat.prime_three).mp dividesThree
  omega

theorem prime_divisors_of_squarefree_root {m p : ℕ} (root : q40NearPerfectOmitting (m ^ 2) m)
    (squarefree : Squarefree m) (prime : p.Prime) (divides : p ∣ m) :
    p = 3 ∨ p % 3 = 1 := by
  have nonzero : m ≠ 0 := by
    intro h
    have pos := root.1
    simp [h] at pos
  have product :=
    (sigma_square_of_squarefree nonzero squarefree).symm.trans (sigma_from_redundant_root root)
  have dividesProduct : p ∣ ∏ q ∈ m.primeFactors, (1 + q + q ^ 2) := by
    rw [product, show 2 * m ^ 2 + m = m * (2 * m + 1) by ring]
    exact divides.mul_right _
  have noTwo : p % 3 ≠ 2 := by
    intro residue
    have obstruction (s : Finset ℕ) : ¬ p ∣ ∏ q ∈ s, (1 + q + q ^ 2) := by
      induction s using Finset.induction_on with
      | empty => simpa using prime.not_dvd_one
      | insert q s fresh ih =>
        rw [Finset.prod_insert fresh]
        exact fun h => (prime.dvd_mul.mp h).elim
          (no_prime_two_mod_three_dvd_factor prime residue q) ih
    exact obstruction m.primeFactors dividesProduct
  by_cases zero : p % 3 = 0
  · have divides := Nat.dvd_of_mod_eq_zero zero
    exact Or.inl (((Nat.dvd_prime prime).mp divides).resolve_left (by decide)).symm
  · exact Or.inr (by omega)

theorem three_does_not_divide_squarefree_root {m : ℕ}
    (root : q40NearPerfectOmitting (m ^ 2) m) (squarefree : Squarefree m) : ¬3 ∣ m := by
  intro threeDiv
  have nonzero : m ≠ 0 := by
    intro h
    have pos := root.1
    simp [h] at pos
  let factors := m.primeFactors
  let term (q : ℕ) := 1 + q + q ^ 2
  have threeMem : 3 ∈ factors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, threeDiv, nonzero⟩
  have product : (∏ q ∈ factors, term q) = 2 * m ^ 2 + m :=
    (sigma_square_of_squarefree nonzero squarefree).symm.trans (sigma_from_redundant_root root)
  have threeDvdTerm {q : ℕ} (member : q ∈ factors.erase 3) : 3 ∣ term q := by
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp member
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp mem
    have qMod := (prime_divisors_of_squarefree_root root squarefree prime divides).resolve_left ne
    rw [Nat.dvd_iff_mod_eq_zero]
    simp [term, Nat.add_mod, Nat.pow_mod, qMod]
  have atMostOne {q r : ℕ} (qMem : q ∈ factors.erase 3) (rMem : r ∈ factors.erase 3) :
      q = r := by
    by_contra distinct
    have qOriginal := (Finset.mem_erase.mp qMem).2
    have rOriginal := (Finset.mem_erase.mp rMem).2
    have rAfterQ := Finset.mem_erase.mpr ⟨Ne.symm distinct, rOriginal⟩
    have dvdSmall : 3 * 3 ∣ term r * term q :=
      Nat.mul_dvd_mul (threeDvdTerm rMem) (threeDvdTerm qMem)
    have nineDiv : 3 * 3 ∣ ∏ v ∈ factors, term v := by
      rw [← Finset.prod_erase_mul factors term qOriginal,
        ← Finset.prod_erase_mul (factors.erase q) term rAfterQ, mul_assoc]
      exact dvdSmall.mul_left _
    rw [product, show 2 * m ^ 2 + m = m * (2 * m + 1) by ring] at nineDiv
    have noDiv : ¬3 ∣ 2 * m + 1 := by
      have hm := Nat.dvd_iff_mod_eq_zero.mp threeDiv
      rw [Nat.dvd_iff_mod_eq_zero]
      simp [Nat.add_mod, Nat.mul_mod, hm]
    have coprime : (3 ^ 2).Coprime (2 * m + 1) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr noDiv).pow_left 2
    have forbidden := coprime.dvd_of_dvd_mul_right (show 3 ^ 2 ∣ m * (2 * m + 1) from nineDiv)
    exact (Nat.squarefree_iff_prime_squarefree.mp squarefree 3 Nat.prime_three) forbidden
  by_cases hasOther : (factors.erase 3).Nonempty
  · obtain ⟨q, qMem⟩ := hasOther
    obtain ⟨notThree, qOriginal⟩ := Finset.mem_erase.mp qMem
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp qOriginal
    have qResidue := (prime_divisors_of_squarefree_root root squarefree prime divides)
      |>.resolve_left notThree
    have qTwo := prime.two_le
    have qLarge : 4 ≤ q := by omega
    have single : factors.erase 3 = {q} := by
      ext r
      simp only [Finset.mem_singleton]
      exact ⟨fun rMem => atMostOne rMem qMem, fun equal => equal.symm ▸ qMem⟩
    have mEq : m = q * 3 := by
      have h := (Finset.prod_erase_mul factors (fun x => x) threeMem).trans
        (Nat.prod_primeFactors_of_squarefree squarefree)
      rw [single, Finset.prod_singleton] at h
      exact h.symm
    rw [← Finset.prod_erase_mul factors term threeMem, single, Finset.prod_singleton, mEq] at product
    dsimp [term] at product
    have qLower := Nat.mul_le_mul_right q qLarge
    nlinarith
  · have empty := Finset.not_nonempty_iff_eq_empty.mp hasOther
    have mEq : m = 3 := by
      have h := (Finset.prod_erase_mul factors (fun x => x) threeMem).trans
        (Nat.prod_primeFactors_of_squarefree squarefree)
      rw [empty, Finset.prod_empty, one_mul] at h
      exact h.symm
    rw [← Finset.prod_erase_mul factors term threeMem, empty, Finset.prod_empty, mEq] at product
    norm_num [term] at product

theorem squarefree_root_prime_divisors_one_mod_three {m p : ℕ}
    (root : q40NearPerfectOmitting (m ^ 2) m) (squarefree : Squarefree m)
    (prime : p.Prime) (divides : p ∣ m) : p % 3 = 1 := by
  exact (prime_divisors_of_squarefree_root root squarefree prime divides).resolve_left
    (fun equal => three_does_not_divide_squarefree_root root squarefree (equal ▸ divides))

end NearPerfectSquare

#print axioms NearPerfectSquare.prime_divisors_of_squarefree_root

#print axioms NearPerfectSquare.squarefree_root_prime_divisors_one_mod_three
