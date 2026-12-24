import Gyre.Band.Proof.Plan
import Gyre.Band.Proof.WaveCore
/-! # The bounds by moduli and by squares -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity Common.Regularity.Windows
open Finset hiding image
open Common hiding law
open scoped BigOperators

theorem waveAll : WaveAll := by
  intro A y w
  have h := Core.orth (ZMod.isPrimitive_stdAddChar q) (A.app y - w)
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
    div_eq_iff (pow_ne_zero _ (by norm_num [q]))] at h
  simp only [Pi.sub_apply, mul_comm (A.app y _ - _), sub_eq_zero, ite_mul, one_mul, zero_mul] at h
  unfold wave
  convert h

/-- The mean character of the first `W` values. -/
theorem norm_window {W : ℕ} (hW : W ≤ q) (x : Fq) :
    ‖𝔼 a : Fin W, (ZMod.stdAddChar (x * (a.val : Fq)) : ℂ)‖ = dir W x := by
  rw [expect_eq_sum_div_card, norm_div, card_univ, Fintype.card_fin, Complex.norm_natCast, dir, hat, span,
    sum_image (span_injOn 0 hW), sum_range]
  simp

theorem spread_neg (x : Fq) : spread (fun a => -(a.val : Fq)) x = dir 32768 x := by
  rw [← norm_window (by norm_num [q]), spread, ← RCLike.norm_conj, map_expect]
  simp only [mul_neg, AddChar.map_neg_eq_conj, RCLike.conj_conj]

theorem norm_coef (A : Mat) (η : Vec 5 (Fin 32768 → Fq)) (s t f) :
    ‖Core.coef ZMod.stdAddChar (adj A) η (fun a : Fin 8192 => (a.val : Fq)) s t f‖ =
      (∏ k ∈ tᶜ, dir 8192 (f k)) * ∏ i ∈ sᶜ, spread (η i) (adj A f i) := by
  rw [Core.coef, norm_mul, norm_prod, norm_prod]
  simp only [norm_window (show 8192 ≤ q by norm_num [q]), spread]

theorem moduli : Moduli := by
  intro Z V _ _ _ _ r A S D hD
  have h := Core.moduli (ψ := ZMod.stdAddChar) (adj_dot A) r.hy r.hw hD.1 hD.2 S
  simp only [norm_coef] at h
  exact h

theorem squares : Squares := by
  intro Z V _ _ _ _ r A S D P hD hP
  have h := Core.squares (adj_dot A) r.hy r.hw hD.1 hD.2 S (ZMod.isPrimitive_stdAddChar q) P hP r.flat
  simp only [norm_coef, mul_pow, ← prod_pow] at h
  exact h
end Gyre.Band
