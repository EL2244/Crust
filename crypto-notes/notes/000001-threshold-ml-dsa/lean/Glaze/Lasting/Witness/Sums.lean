import Glaze.Lasting.Proof.Sums
import Glaze.Lasting.Witness.Primes

/-! # The claim on sums at the numbers of proofs/glaze-lasting-pool.md, and two controls

Rows hold `k = 12` values at the points 1 to 12, with `d = 8`, the columns 13 to 43 and digits below `2^11`. -/

noncomputable section

namespace Glaze.Lasting.Witness

open Finset Polynomial
open scoped Classical

/-- The digits below `2^11`, modulo `Q`. -/
def digit (Q : ℕ) (δ : Fin (2 ^ 11)) : ZMod Q := (δ.val : ℕ)
/-- The points 1 to 12. -/
def point (Q : ℕ) (p : Fin 12) : ZMod Q := (p.val + 1 : ℕ)
/-- The columns 13 to 43. -/
def column (Q : ℕ) (c : Fin (2 * 12 - 1 + 8)) : ZMod Q := (c.val + 13 : ℕ)

theorem cast_inj {Q a b : ℕ} (ha : a < Q) (hb : b < Q) (h : (a : ZMod Q) = b) : a = b := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- Digits, points and columns differ modulo each `Q ≥ 2^11`. -/
theorem distinct (Q : ℕ) (hQ : 2 ^ 11 ≤ Q) :
    Function.Injective (digit Q) ∧ Function.Injective (point Q) ∧ Function.Injective (column Q) :=
  ⟨fun a b h => Fin.ext (cast_inj (by omega) (by omega) h),
    fun a b h => Fin.ext (by have := cast_inj (by omega) (by omega) h; omega),
    fun a b h => Fin.ext (by have := cast_inj (by omega) (by omega) h; omega)⟩

/-- Both moduli of Table 3 in proofs/glaze-lasting-pool.md are primes over `2^120`, at which digits, points and columns differ. -/
theorem moduli : ∀ Q ∈ ({2 ^ 132 - 10239, 2 ^ 160 - 67583} : Finset ℕ), Q.Prime ∧ 2 ^ 120 < Q ∧
    Function.Injective (digit Q) ∧ Function.Injective (point Q) ∧ Function.Injective (column Q) := by
  intro Q hQ
  rcases mem_insert.1 hQ with rfl | hQ
  · exact ⟨prime_late, by norm_num, distinct _ (by norm_num)⟩
  · rw [mem_singleton.1 hQ]
    exact ⟨prime_main, by norm_num, distinct _ (by norm_num)⟩

/-- An honest prover passes at all digits: rows, cover and handed polynomial are true, and the hash holds the like sums
of tags. -/
theorem honest {F Digit Row : Type} [Field F] [Fintype Digit] [Fintype Row] (ι : Digit → F) (x tag₀ : F) (tag : Row → F)
    (S W : Row → F[X]) (M : F[X]) :
    passing ι ((M + ∑ r, W r * S r).eval x) (M.eval x + ∑ r, (W r).eval x * (S r).eval x)
      (tag₀ + ∑ r, (W r).eval x * tag r) (tag₀ + ∑ r, (W r).eval x * tag r) = univ := by
  ext δ
  simp [passing, eval_finsetSum]

/-- A prover that guesses the digits of any set `J` of columns passes with a polynomial that differs from the like sum of
vectors at each column of `J`, and the columns then known are just those of `J`. So the premises of the third part of
`SumClaim` are met with up to eight false columns. -/
theorem guessed (Q : ℕ) [Fact Q.Prime] (hQ : 2 ^ 11 ≤ Q) (J : Finset (Fin (2 * 12 - 1 + 8))) (R : (ZMod Q)[X])
    (Δ : Fin (2 * 12 - 1 + 8) → Fin (2 ^ 11)) :
    ∃ U₀ y : Fin (2 * 12 - 1 + 8) → ZMod Q,
      let pass := fun c => passing (digit Q) (R.eval (column Q c)) (U₀ c) 0 (y c)
      (∀ c ∈ J, R.eval (column Q c) ≠ U₀ c) ∧ (∀ c, Δ c ∈ univ ∩ pass c) ∧ ∀ c, (univ ∩ pass c).card = 1 ↔ c ∈ J := by
  refine ⟨fun c => R.eval (column Q c) - if c ∈ J then 1 else 0, fun c => if c ∈ J then digit Q (Δ c) else 0,
    fun c hc => by simp [hc, eq_sub_iff_add_eq], fun c => ?_, fun c => ?_⟩
  · by_cases hc : c ∈ J <;> simp [passing, hc, mul_sub]
  · by_cases hc : c ∈ J
    · refine iff_of_true (card_eq_one.2 ⟨Δ c, ?_⟩) hc
      ext δ
      simp [passing, hc, mul_sub, (distinct Q hQ).1.eq_iff, eq_comm]
    · refine iff_of_false ?_ hc
      simp [passing, hc]

/-- Control: off nine columns no sum is fixed for a cover. Two polynomials of degree below 23 agree on the 22 other
columns and have different sums over the points. -/
theorem nineColumns (Q : ℕ) [Fact Q.Prime] (hQ : 2 ^ 120 < Q) :
    ∃ J : Finset (Fin (2 * 12 - 1 + 8)), J.card = 9 ∧ ¬ ∃ cov : (Fin (2 * 12 - 1 + 8) → ZMod Q) → ZMod Q,
      ∀ U (M : (ZMod Q)[X]), M.degree < (2 * 12 - 1 : ℕ) → (∀ c ∉ J, U c = M.eval (column Q c)) →
        cov U = ∑ p, M.eval (point Q p) := by
  let I : Finset (Fin (2 * 12 - 1 + 8)) := univ.filter fun c => 9 ≤ c.val
  refine ⟨Iᶜ, by decide +kernel, fun ⟨cov, h⟩ => ?_⟩
  have h0 := h 0 0 (by rw [degree_zero]; exact WithBot.bot_lt_coe _) fun _ _ => by simp
  have h1 := h 0 (∏ c ∈ I, (X - C (column Q c))) (by
    rw [degree_prod, sum_congr rfl fun c _ => degree_X_sub_C _, sum_const, show I.card = 22 by decide +kernel]
    decide) fun c hc => by
      rw [eval_prod]
      exact (prod_eq_zero (not_not.1 fun e => hc (mem_compl.2 e)) (by simp)).symm
  have e : (((∑ p : Fin 12, ∏ c ∈ I, (((p.val + 1 : ℕ) : ℤ) - (c.val + 13 : ℕ)) : ℤ)) : ZMod Q) = 0 := by
    rw [h0] at h1
    simp only [eval_zero, sum_const_zero, eval_prod, eval_sub, eval_X, eval_C, point, column] at h1
    push_cast at h1 ⊢
    exact h1.symm
  have hz : 0 < ∑ p : Fin 12, ∏ c ∈ I, (((p.val + 1 : ℕ) : ℤ) - (c.val + 13 : ℕ)) ∧
      ∑ p : Fin 12, ∏ c ∈ I, (((p.val + 1 : ℕ) : ℤ) - (c.val + 13 : ℕ)) < 2 ^ 120 := by decide +kernel
  have := Int.le_of_dvd hz.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).1 e)
  have hQ' : (2 : ℤ) ^ 120 < Q := by exact_mod_cast hQ
  linarith [hz.2]

/-- Control: if digits coincide in pairs, two handed polynomials with different sums pass on one cover while no column
becomes known. -/
theorem sameDigits (Q : ℕ) [Fact Q.Prime] (hQ : 2 ^ 11 ≤ Q) :
    let ι : Fin (2 ^ 11) → ZMod Q := fun δ => (δ.val / 2 : ℕ)
    ¬ ∃ cov : (Fin (2 * 12 - 1 + 8) → ZMod Q) → ZMod Q,
      ∀ (U₀ tag₀ y : Fin (2 * 12 - 1 + 8) → ZMod Q) (R : (ZMod Q)[X]) (Δ : Fin (2 * 12 - 1 + 8) → Fin (2 ^ 11)),
        R.degree < (2 * 12 - 1 : ℕ) → (∀ c, Δ c ∈ passing ι (R.eval (column Q c)) (U₀ c) (tag₀ c) (y c)) →
        (∀ c, (passing ι (R.eval (column Q c)) (U₀ c) (tag₀ c) (y c)).card ≠ 1) → ∑ p, R.eval (point Q p) = cov U₀ := by
  rintro ι ⟨cov, h⟩
  have key : ∀ r : ZMod Q, ∑ p, (C r).eval (point Q p) = cov 0 := fun r =>
    h 0 0 0 (C r) (fun _ => 0) (degree_C_le.trans_lt (by decide)) (fun c => by simp [passing, ι]) fun c =>
      (one_lt_card.2 ⟨0, by simp [passing, ι], 1, by simp [passing, ι], by decide⟩).ne'
  have e := (key 1).trans (key 0).symm
  simp only [eval_C, sum_const, card_univ, Fintype.card_fin, smul_zero, nsmul_eq_mul, mul_one] at e
  exact absurd (cast_inj (Q := Q) (a := 12) (b := 0) (by omega) (by omega) (by simpa using e)) (by decide)

end Glaze.Lasting.Witness

end
