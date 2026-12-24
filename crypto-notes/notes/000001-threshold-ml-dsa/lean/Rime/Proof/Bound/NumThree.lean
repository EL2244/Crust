import Rime.Proof.Bound.NumMean
import Rime.Proof.Bound.NumPut
noncomputable section
namespace Rime.Num
open Real Rime.Constants
open Rime.Lemmas.GaussianHints (gP mP dBar yOf)
variable {ℓ : Line} {P : Place} {a t n : ℕ} {c : Cert} (f : (ofPlace ℓ P).Fine 1) (hf : Floored P) (h : shapeOk (ofPlace ℓ P) a c = true)
  (k : putOk P t n = true) (ha : a ≤ 4096)
include f hf h k
theorem y_le : 0 ≤ yOf eps (ofPlace ℓ P).ω (ofPlace ℓ P).M (dOpen P) (ofPlace ℓ P).bmax ∧
    yOf eps (ofPlace ℓ P).ω (ofPlace ℓ P).M (dOpen P) (ofPlace ℓ P).bmax ≤ 0.91 / 2 ^ 48 := by
  have b := dbar_le f h (dOpen_le f hf puts).1; have d := dOpen_small f hf k
  exact ⟨b.2.2.1, b.2.2.2.trans (by norm_num at d ⊢; linarith)⟩
include ha
theorem mean_le (g : gOk (ofPlace ℓ P) c) : (1 + yOf eps (ofPlace ℓ P).ω (ofPlace ℓ P).M (dOpen P) (ofPlace ℓ P).bmax) ^ (a : ℝ) * gb3 ℓ P a ≤
    (1 + 1 / 2 ^ 32) * gUp (ofPlace ℓ P) c + a ^ 2 / 2 ^ 98 := by
  have d0 := (dOpen_le f hf puts).1; have d := dOpen_small f hf k; have y := y_le f hf h k
  have a1 : (a : ℝ) ≤ 4096 := by exact_mod_cast ha
  have r := rpow_small (z := 1 / 2 ^ 36) y.1 (show (0 : ℝ) ≤ a by positivity)
    ((mul_le_mul y.2 a1 (by positivity) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have e := exp_dbar f h ha d0 d; have G := gUp_nonneg g; have b := gbar_le f h g; have m := mP_le f h
  have M1 := f.one_lt_M; have M3 := f.M_le; have x := exp_b f
  unfold gb3; dsimp only
  generalize ofPlace ℓ P = s at *
  have m1 : mP s.ω s.M s.bmax ≤ 1 / 2 ^ 49 := by nlinarith [m.1, m.2]
  have u : s.M * exp (s.bmax ^ 2) / 2 + 1 / s.M ≤ 2.6 := by
    have := mul_le_mul M3 x (exp_pos _).le (by norm_num)
    have : 1 / s.M ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have u0 : 0 ≤ s.M * exp (s.bmax ^ 2) / 2 + 1 / s.M := by positivity
  have v : dOpen P * (ec * (mP s.ω s.M s.bmax + dOpen P * (s.M * exp (s.bmax ^ 2) / 2 + 1 / s.M))) ≤ 1 / 2 ^ 99 :=
    (mul_le_mul d (mul_le_mul ec_le (add_le_add m1 (mul_le_mul d u u0 (by norm_num))) (add_nonneg m.1 (by positivity)) (by norm_num))
      (mul_nonneg (by linarith [one_le_ec]) (add_nonneg m.1 (by positivity))) (by norm_num)).trans (by norm_num)
  have w := mul_le_mul_of_nonneg_left v (sq_nonneg (a : ℝ))
  have w0 : (0 : ℝ) ≤ a ^ 2 := sq_nonneg _
  rw [mul_assoc ((a : ℝ) ^ 2)]
  have z := (mul_le_mul_of_nonneg_left (add_le_add b w) (exp_pos (2 * a * s.dbar (dOpen P))).le).trans
    (mul_le_mul_of_nonneg_right e (by positivity))
  refine (mul_le_mul_of_nonneg_left z (rpow_nonneg (by linarith [y.1]) _)).trans ((mul_le_mul_of_nonneg_right r (by positivity)).trans ?_)
  generalize (a : ℝ) ^ 2 = x at w0; norm_num; nlinarith
theorem fF3_le : fF3 ℓ P a ≤ a ^ 2 / 2 ^ 94 := by
  have y := y_le f hf h k; have δ := delta0_ge f hf k; have q := qe_le f hf; have M := M_ge f hf
  have a1 : (a : ℝ) ≤ 4096 := by exact_mod_cast ha
  have η : eta = 1 / 2 ^ 59 := zneg 59
  unfold fF3; dsimp only; rw [η]
  generalize yOf eps (ofPlace ℓ P).ω (ofPlace ℓ P).M (dOpen P) (ofPlace ℓ P).bmax = y' at *
  generalize 1 - 1 / (ofPlace ℓ P).M - delta0 P = qe at *
  generalize (ofPlace ℓ P).M = M' at *
  generalize delta0 P = δ' at *
  have δ0 : 0 < δ' := lt_of_lt_of_le (by norm_num) δ
  have u : y' / M' ≤ 0.7 / 2 ^ 48 := by rw [div_le_iff₀ (by linarith)]; norm_num at y ⊢; linarith [y.2]
  have u0 : 0 ≤ y' / M' := div_nonneg y.1 (by linarith)
  have t1 : 1 / 2 ^ 59 / δ' ≤ 1 / 2 ^ 39 := by rw [div_le_iff₀ δ0]; norm_num at δ ⊢; linarith
  have t2 : (y' / M' + 1 / 2 ^ 59) / qe ≤ 1 / 2 ^ 39 := by rw [div_le_iff₀ (by linarith)]; norm_num at u ⊢; linarith
  have e : exp (a * max y' (max (1 / 2 ^ 59 / δ') ((y' / M' + 1 / 2 ^ 59) / qe))) ≤ 1 + 2 * (1 / 2 ^ 27) :=
    exp_small ((mul_le_mul a1 (max_le (y.2.trans (by norm_num)) (max_le t1 t2)) (le_max_of_le_left y.1) (by norm_num)).trans
      (by norm_num)) (by norm_num) (by norm_num)
  have b1 : y' ^ 2 / M' ≤ 0.64 / 2 ^ 96 := by
    rw [pow_two, mul_div_assoc]; exact (mul_le_mul y.2 u u0 (by norm_num)).trans (by norm_num)
  have b2 : (1 / 2 ^ 59) ^ 2 / δ' ≤ 0.25 / 2 ^ 96 := by rw [div_le_iff₀ δ0]; norm_num at δ ⊢; linarith
  have b3 : (y' / M' + 1 / 2 ^ 59) ^ 2 / qe ≤ 5 / 2 ^ 96 := by
    rw [div_le_iff₀ (by linarith)]
    have := pow_le_pow_left₀ (by positivity) (add_le_add u (le_refl (1 / 2 ^ 59 : ℝ))) 2
    norm_num at this ⊢; linarith
  have z := mul_le_mul e (add_le_add (add_le_add b1 b2) b3)
    (add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (by positivity)) (div_nonneg (sq_nonneg _) (by linarith))) (by norm_num)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left z (by positivity)).trans ?_
  have w0 : (0 : ℝ) ≤ a ^ 2 := sq_nonneg _
  generalize (a : ℝ) ^ 2 = x at w0; norm_num; nlinarith
end Rime.Num
