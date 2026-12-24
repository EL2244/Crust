import Frm.EvRuns
namespace Frm.Ev
open Skel Skel.Dist

theorem multiples_le {p : Nat} (hp : 0 < p) (M : Nat) : lsum (List.range M) (fun h => ind (decide (h % p = 0))) ≤ (M : Rat) / p + 1 := by
  have c : ∃ c : Nat, lsum (List.range M) (fun h => ind (decide (h % p = 0))) = c ∧ c * p < M + p := by
    induction M with
    | zero => exact ⟨0, rfl, by omega⟩
    | succ M ih =>
      obtain ⟨c, e, b⟩ := ih
      rw [List.range_succ, lsum_append, e, lsum_cons, lsum_nil, Rat.add_zero]
      by_cases d : M % p = 0
      · refine ⟨c + 1, by rw [decide_eq_true d, ind_true, Rat.natCast_add]; rfl, ?_⟩
        obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero d
        have : c < u + 1 := Nat.lt_of_mul_lt_mul_right (a := p) (by rw [Nat.add_mul, Nat.mul_comm u]; omega)
        have := Nat.mul_le_mul_right p (show c ≤ u by omega)
        rw [Nat.add_mul, Nat.mul_comm p u]; omega
      · exact ⟨c, by rw [decide_eq_false d, ind_false, Rat.add_zero], by omega⟩
  obtain ⟨c, e, b⟩ := c
  have p0 : (0 : Rat) < p := Rat.natCast_pos.2 hp
  have b' : (c : Rat) * p ≤ M + p := by rw [← Rat.natCast_mul, ← Rat.natCast_add]; exact Rat.natCast_le_natCast.2 (Nat.le_of_lt b)
  have := Rat.mul_le_mul_of_nonneg_right b' (inv_nonneg' (Rat.le_of_lt p0))
  rw [Rat.mul_assoc, Rat.add_mul, Rat.mul_inv_cancel _ (Rat.ne_of_lt p0).symm, Rat.mul_one] at this
  rw [e, Rat.div_def]; exact this
theorem coprime_prime {p h : Nat} (hp : Arith.PrimeMod p) (n : h % p ≠ 0) : Nat.Coprime h p := by
  have f := hp.fermat h n
  have t := hp.three_le
  obtain ⟨j, e⟩ : ∃ j, p - 1 = j + 1 := ⟨p - 2, by omega⟩
  have u : Nat.Coprime (h ^ (p - 1)) p := by unfold Nat.Coprime; rw [Nat.gcd_comm, Nat.gcd_rec, f, Nat.gcd_one_left]
  rw [e, Nat.pow_succ] at u
  exact (Nat.coprime_mul_iff_left.1 u).2
theorem inv_anti {a b : Nat} (ha : 0 < a) (h : a ≤ b) : (b : Rat)⁻¹ ≤ (a : Rat)⁻¹ := by
  have a0 : (0 : Rat) < a := Rat.natCast_pos.2 ha
  have b0 : (0 : Rat) < b := Rat.natCast_pos.2 (by omega)
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h)
    (Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt a0)) (inv_nonneg' (Rat.le_of_lt b0)))
  rwa [← Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_lt a0).symm, Rat.one_mul, Rat.mul_comm (a : Rat)⁻¹, ← Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_lt b0).symm, Rat.one_mul] at this

/-- **Non-units are rare**: for moduli p q with primes p, q ≥ P and values of H uniform below M, the term is at most 2/P + 2/M. -/
theorem nonUnit_le {gen : Dist (Int × Int × Int)} {P M : Nat} (hP : 0 < P) (hM : 0 < M)
    (h : ∀ k, gen.Supp k → ∃ p q, Arith.PrimeMod p ∧ Arith.PrimeMod q ∧ P ≤ p ∧ P ≤ q ∧ k.2.1.toNat = p * q) :
    nonUnit gen (List.range M) ≤ 2 / P + 2 / M := by
  have M0 : (0 : Rat) < M := Rat.natCast_pos.2 hM
  have iM := inv_nonneg' (Rat.le_of_lt M0)
  have iP := inv_nonneg' (Rat.le_of_lt (Rat.natCast_pos.2 hP))
  have one : ∀ p, P ≤ p → (unif (List.range M)).E (fun h => ind (decide (h % p = 0))) ≤ (P : Rat)⁻¹ + (M : Rat)⁻¹ := fun p l => by
    have := Rat.mul_le_mul_of_nonneg_right (multiples_le (show 0 < p by omega) M) iM
    rw [Rat.add_mul, Rat.one_mul, Rat.div_def, Rat.mul_comm (M : Rat), Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_lt M0).symm,
      Rat.mul_one] at this
    rw [E_unif, List.length_range]
    have := inv_anti hP l
    grind
  refine Rat.le_trans (E_mono_supp (g := fun _ => 2 / P + 2 / M) fun k s => ?_) (E_le_const _ (by grind) fun _ _ => Rat.le_refl)
  obtain ⟨p, q, hp, hq, lp, lq, e⟩ := h k s
  refine Rat.le_trans (E_mono _ (g := fun h => ind (decide (h % p = 0)) + ind (decide (h % q = 0))) fun h => ?_) ?_
  · show ind (decide (Nat.gcd h k.2.1.toNat ≠ 1)) ≤ _
    have := ind_nonneg (decide (h % p = 0))
    have := ind_nonneg (decide (h % q = 0))
    have := ind_le_one (decide (Nat.gcd h k.2.1.toNat ≠ 1))
    by_cases a : h % p = 0
    · rw [decide_eq_true a, ind_true]; grind
    · by_cases b : h % q = 0
      · rw [decide_eq_true b, ind_true]; grind
      · rw [decide_eq_false (p := Nat.gcd h k.2.1.toNat ≠ 1) fun n => n (e ▸ (coprime_prime hp a).mul_right (coprime_prime hq b)), ind_false]
        grind
  · rw [E_add]
    have := one p lp
    have := one q lq
    grind
/-- **Numbers.** For primes of 1024 bits and H uniform on 2040 bits or more, the term is at most 2^(−1021). It is not 0, since
0 is a value of H. -/
theorem nonUnit_2048 {gen : Dist (Int × Int × Int)} (hg : gen.mass = 1) {M : Nat} (hM : 2 ^ 2040 ≤ M)
    (h : ∀ k, gen.Supp k → ∃ p q, Arith.PrimeMod p ∧ Arith.PrimeMod q ∧ 2 ^ 1023 ≤ p ∧ 2 ^ 1023 ≤ q ∧ k.2.1.toNat = p * q) :
    nonUnit gen (List.range M) ≤ 1 / 2 ^ 1021 ∧ 1 / M ≤ nonUnit gen (List.range M) := by
  have M0 : 0 < M := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hM
  refine ⟨Rat.le_trans (nonUnit_le (Nat.two_pow_pos _) M0 h) ?_, ?_⟩
  · have := inv_anti (Nat.two_pow_pos 1023) (Nat.le_trans (Nat.pow_le_pow_right (n := 2) (i := 1023) (j := 2040) (by decide) (by decide)) hM)
    have e : (1 : Rat) / 2 ^ 1021 = 4 * ((2 ^ 1023 : Nat) : Rat)⁻¹ := by decide +kernel
    rw [e]; grind
  · refine leL (show _ = gen.E fun _ => 1 / (M : Rat) by rw [E_const, hg, Rat.one_mul]) (E_mono_supp fun k s => ?_)
    obtain ⟨p, q, hp, hq, -, -, e⟩ := h k s
    have := le_lsum_of_mem (u := List.range M) (f := fun h => ind (decide (Nat.gcd h k.2.1.toNat ≠ 1))) (fun _ _ => ind_nonneg _)
      (List.mem_range.2 M0)
    have n : Nat.gcd 0 k.2.1.toNat ≠ 1 := by
      have := Nat.mul_le_mul hp.three_le hq.three_le
      rw [Nat.gcd_zero_left, e]; omega
    simp only [decide_eq_true n, ind_true] at this
    have := Rat.mul_le_mul_of_nonneg_right this (inv_nonneg' (Rat.le_of_lt (Rat.natCast_pos.2 M0)))
    rw [Pr, E_unif, List.length_range]
    grind

end Frm.Ev
