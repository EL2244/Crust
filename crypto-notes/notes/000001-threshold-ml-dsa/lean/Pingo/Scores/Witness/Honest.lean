import Pingo.Scores.Statement
import Pingo.Scores.Proof.Ends
import Pingo.Scores.Proof.Rounding
import JointTest.Witness.Nonce

/-! # Pingo: the premises on honest signers can be met at a row of `proofs/pingo.md`

At the first row (5 of 5 on a ramp key, three active signers) a part with eleven nonzero polynomials and an integer `κ` passes the
key check. With a good matrix and a challenge of 49 signs, two such signers meet all premises of lemma 9 (b) and (e). -/
noncomputable section
namespace Pingo.Scores.Witness
open Finset Glaze.Witness Glaze.Proof JointTest Pingo.Coin Pingo.Relation

/-- The first row. -/
def row : Row :=
  ⟨.ramp, 5, 5, 2, 3, 115000, 20250, 658, 107, 12, 398162, 396, 2612, 5376, 7374370726287385786, 14323120023788740558, 50⟩

/-- A rest of constant polynomials, and the constant `κ = 56,000` at the scale `ϖ`. -/
def part : Part := ⟨0, fun p => const (if p.val < 5 then 180 else 30), fun t => if t.val = 0 then 56000 else 0⟩

theorem variances_row : variances row = (4408333333, 131095094) := by
  simp only [variances, row]; norm_num

theorem kappa_part : (part.checked row).kappa = const (56000 / varpi) := funext fun m => by
  simp only [Part.checked, part, whole, const]
  by_cases h : m = 0
  · subst h; simp
  · have : m.val ≠ 0 := fun e => h (Fin.ext e)
    have : 256 - m.val ≠ 0 := by omega
    rw [if_neg h]
    split_ifs <;> simp_all

theorem varpi_mem : 6050000 < varpi ∧ varpi < 6052000 := by
  obtain ⟨a, b⟩ := Proof.delta_mem
  rw [varpi, lt_div_iff₀ Proof.delta_pos, div_lt_iff₀ Proof.delta_pos]
  constructor <;> linarith

theorem reserve_part : (part.checked row).reserve = 1200 ^ 2 / 131095094 := by
  simp only [Part.checked, variances_row]; norm_num

theorem dev_part (p : Fin 11) : (part.checked row).dev p ^ 2 = if p.val < 5 then 4408333333 else 131095094 := by
  simp only [Part.checked, variances_row]
  exact Real.sq_sqrt (by split_ifs <;> norm_num)

/-- The row is one of `proofs/pingo.md`, no polynomial of the rest is zero, and the part passes the key check. -/
theorem part_passes : row ∈ rows ∧ (∀ p, part.rest p ≠ 0) ∧ part.Passes row := by
  obtain ⟨v0, v1⟩ := varpi_mem
  have vp : 0 < varpi := by linarith
  have hk : (part.checked row).kappaSq = fun _ => (56000 / varpi) ^ 2 := funext fun j => by
    simp only [Glaze.Checked.kappaSq, kappa_part, value_const, Complex.ofReal_re]
  have hl : (part.checked row).load = fun _ => 5 * (180 ^ 2 / 4408333333) + 6 * (30 ^ 2 / 131095094) := funext fun j => by
    simp only [Glaze.Checked.load, dev_part]
    simp only [Part.checked, part, value_const, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp [Fin.sum_univ_succ]
    ring
  have lo : 0.00925 ≤ 56000 / varpi := by rw [le_div_iff₀ vp]; linarith
  refine ⟨by decide, fun p h => ?_, kappa_part ▸ selfAdjoint_const _, fun j => ?_, fun j => ?_, ?_⟩
  · have := congrFun h 0
    simp only [part, const, if_true, Pi.zero_apply] at this
    split_ifs at this <;> norm_num at this
  · rw [kappa_part, value_const, Complex.ofReal_re]; exact le_trans (by norm_num) lo
  · rw [hk, hl, reserve_part]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) lo 2)
  · rw [hk, avg_const, sd_const, mul_zero, add_zero]
    show _ ≤ ((398162 : ℕ) / varpi) ^ 2
    rw [div_pow, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- At some matrix, two signers with this part are honest at a challenge of 49 signs, with `η = 2⁻¹¹⁰` and the deviation of the
row. Under every rotation and shift their latents are bounded, with the floor on the radius and without it. -/
theorem attempt_met : ∃ A, AllHonest (images A) (2⁻¹ ^ 110) (dev row) (fun _ : Fin 2 => part.party row challenge)
      (fun _ _ => (part.party row challenge).chal) ∧
    ∀ O σ, Bounded (m := 256) cutFactor (latent 257 O σ) ∧
      Bounded (m := 256) (cutFactor * (1 + 2⁻¹ ^ 110)) (latent' 257 O σ) := by
  obtain ⟨A, hA⟩ := JointTest.Witness.good_exists
  have vp : 0 < varpi := by linarith [varpi_mem.1]
  have range : (part.checked row).InRange := by
    refine ⟨fun p => ?_, ?_, ?_, ?_⟩
    · simp only [Part.checked, variances_row]; exact Real.sqrt_pos.2 (by split_ifs <;> norm_num)
    · rw [reserve_part]; norm_num
    · rw [reserve_part]; norm_num
    · exact div_nonneg (Nat.cast_nonneg _) vp.le
  have h := (JointTest.Proof.checks _ _ _ 49 44.76 A (part.checked row) _ (by positivity) (by norm_num) (by norm_num) hA range
    (fun p => ?_) part_passes.2.2 challenge_admissible.2.2).1
  · rw [show (1 / 2 ^ 110 : ℝ) = 2⁻¹ ^ 110 by norm_num] at h
    exact ⟨A, fun _ _ => ⟨rfl, h⟩, fun O σ => ⟨⟨(Proof.latentDensity 257 O σ (by norm_num)).1,
      (Proof.latentDensity 257 O σ (by norm_num)).2.2⟩, Proof.latentFloor.2 O σ⟩⟩
  · rw [reserve_part, dev_part]
    split_ifs
    · rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · norm_num

end Pingo.Scores.Witness
