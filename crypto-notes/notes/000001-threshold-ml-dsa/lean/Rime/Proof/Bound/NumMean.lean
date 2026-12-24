import Rime.Proof.Bound.NumShape
noncomputable section
namespace Rime.Num
open Real Rime.Constants
open Rime.Lemmas.RenyiNumbers (expNeg exp_neg_le)
open Rime.Lemmas.GaussianHints (gP mP dBar yOf)
open Rime.Lemmas.Renyi.Resp (e1)

theorem zneg (m : ℕ) : (2 : ℝ) ^ (-(m : ℤ)) = 1 / 2 ^ m := by rw [zpow_neg, zpow_natCast, one_div]
theorem eps_eq : eps = 1 / 2 ^ 110 := zneg 110
theorem ec_near : ec ≤ 1 + 1 / 2 ^ 108 := by unfold ec; rw [eps_eq, div_le_iff₀ (by norm_num)]; norm_num
theorem exp_small {x y : ℝ} (h : x ≤ y) (h0 : 0 ≤ y) (h1 : y ≤ 1) : exp x ≤ 1 + 2 * y := by
  have := (abs_le.1 (Real.abs_exp_sub_one_le (x := y) (by rwa [abs_of_nonneg h0]))).2
  rw [abs_of_nonneg h0] at this; linarith [exp_le_exp.2 h]
theorem rpow_small {y p z : ℝ} (h0 : 0 ≤ y) (hp : 0 ≤ p) (h : y * p ≤ z) (z0 : 0 ≤ z) (z1 : z ≤ 1) : (1 + y) ^ p ≤ 1 + 2 * z :=
  (rpow_le_rpow (y := exp y) (by linarith) (by linarith [add_one_le_exp y]) hp).trans (by rw [← exp_mul]; exact exp_small h z0 z1)
def gUp (s : Shape) (c : Cert) : ℚ := 8 * expNeg (s.off / 2 ^ 30 - 1 / 2 ^ 13 - c.t)
def gOk (s : Shape) (c : Cert) : Prop := 0 ≤ s.off / 2 ^ 30 - 1 / 2 ^ 13 - c.t
variable {s : Shape} {D a κ : ℕ} {c : Cert} (f : s.Fine D) (h : shapeOk s a c κ = true)
theorem gUp_nonneg (g : gOk s c) : (0 : ℝ) ≤ gUp s c := by
  have := (exp_pos _).le.trans (exp_neg_le g); unfold gUp; push_cast at this ⊢; linarith
include f h
theorem gbar_le (g : gOk s c) : s.gbar a ≤ (1 + 1 / 2 ^ 70) * gUp s c := by
  have e := exp_neg_le g
  have z := zneg 74; push_cast at e z
  have k : exp (1 / 2 ^ 13 - (s.off : ℝ) / 2 ^ 30) * s.env a ≤ expNeg (s.off / 2 ^ 30 - 1 / 2 ^ 13 - c.t) :=
    (mul_le_mul_of_nonneg_left (env_le f h) (exp_pos _).le).trans (by rw [← exp_add]; exact le_trans (le_of_eq (by congr 1; ring)) e)
  have n := (exp_pos _).le.trans e
  have u : ec * (1 + 1 / 2 ^ 74) ≤ 1 + 1 / 2 ^ 70 := (mul_le_mul_of_nonneg_right ec_near (by norm_num)).trans (by norm_num)
  have u0 : 0 ≤ ec * (1 + 1 / 2 ^ 74) := mul_nonneg (by linarith [one_le_ec]) (by norm_num)
  unfold Shape.gbar gUp; rw [z]; push_cast
  calc _ = 8 * (ec * (1 + 1 / 2 ^ 74) * (exp (1 / 2 ^ 13 - (s.off : ℝ) / 2 ^ 30) * s.env a)) := by ring
    _ ≤ 8 * ((1 + 1 / 2 ^ 70) * _) := by gcongr 8 * ?_; exact (mul_le_mul_of_nonneg_left k u0).trans (mul_le_mul_of_nonneg_right u n)
    _ = _ := by ring
theorem dbar_le {d : ℝ} (d0 : 0 ≤ d) : 0 ≤ s.dbar d ∧ s.dbar d ≤ 1.01 * (1 / 2 ^ κ + 3 * d) ∧
    0 ≤ yOf eps s.ω s.M d s.bmax ∧ yOf eps s.ω s.M d s.bmax ≤ 1.03 * (1 / 2 ^ κ + 3 * d) := by
  have m := mP_le f h; have M1 := f.one_lt_M; have M3 := f.M_le; have e := ec_le; have e' := one_le_ec; have x := (cap_le h).1
  generalize (1 / 2 ^ κ : ℝ) = z at m x ⊢
  have u : s.M * (mP s.ω s.M s.bmax + d) ≤ z + 3 * d := by nlinarith [m.2]
  have u0 : 0 ≤ s.M * (mP s.ω s.M s.bmax + d) := mul_nonneg (by linarith) (by linarith [m.1])
  have b : s.dbar d = ec * (s.M * (mP s.ω s.M s.bmax + d)) := mul_assoc ..
  have b1 : s.dbar d ≤ 1.01 * (z + 3 * d) := b ▸ mul_le_mul e u u0 (by norm_num)
  have b0 : 0 ≤ s.dbar d := b ▸ mul_nonneg (by linarith) u0
  have y : yOf eps s.ω s.M d s.bmax = 3 * eps + ec * s.dbar d := rfl
  have := mul_le_mul e b1 b0 (by norm_num)
  refine ⟨b0, b1, by rw [y]; have := eps_pos; positivity, ?_⟩
  rw [y, eps_eq]; norm_num at this x ⊢; linarith
omit h in
theorem exp_b : exp (s.bmax ^ 2) ≤ 1 + 2 * (1 / 64) :=
  exp_small (by nlinarith [f.bmax_le, f.bmax_pos]) (by norm_num) (by norm_num)
variable (ha : a ≤ 4096)
include ha
theorem exp_dbar {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2 ^ 51) : exp (2 * a * s.dbar d) ≤ 1 + 2 * (1 / 2 ^ 35) := by
  have b := dbar_le f h d0; have a1 : (a : ℝ) ≤ 4096 := by exact_mod_cast ha
  have x := (cap_le h).2
  generalize (1 / 2 ^ κ : ℝ) = z at b x
  have := mul_le_mul a1 (b.2.1.trans (show _ ≤ 1.4 / 2 ^ 48 by norm_num at d1 x ⊢; linarith)) b.1 (by norm_num)
  have e := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1.4 / 2 ^ 35) (by rw [abs_of_nonneg (by norm_num)]; norm_num))).2
  refine (exp_le_exp.2 (show _ ≤ (1.4 / 2 ^ 35 : ℝ) by norm_num at this ⊢; linarith)).trans ?_
  generalize exp (1.4 / 2 ^ 35) = w at e; norm_num at e ⊢; linarith

omit f h ha in
theorem dMasked_eq : dMasked = 1 / 2 ^ 58 := zneg 58
theorem gb_le (g : gOk s c) : gb s a ≤ (1 + 1 / 2 ^ 33) * (gUp s c + a ^ 2 / 2 ^ 115) := by
  have e := exp_dbar f h ha (d := dMasked) dMasked_le.1 (by rw [dMasked_eq]; norm_num)
  have G := gUp_nonneg g; have b := gbar_le f h g
  have u : ec * s.M * exp (s.bmax ^ 2) / 2 ≤ 2 := by
    have := mul_le_mul (mul_le_mul ec_le f.M_le (by linarith [f.one_lt_M]) (by norm_num)) (exp_b f) (exp_pos _).le (by norm_num)
    linarith
  have v : (a : ℝ) ^ 2 * dMasked ^ 2 * (ec * s.M * exp (s.bmax ^ 2) / 2) ≤ a ^ 2 / 2 ^ 115 :=
    (mul_le_mul_of_nonneg_left u (by positivity)).trans (le_of_eq (by rw [dMasked_eq]; ring))
  have w : (0 : ℝ) ≤ a ^ 2 / 2 ^ 115 := by positivity
  unfold gb
  refine (mul_le_mul_of_nonneg_left (add_le_add b v) (exp_pos _).le).trans ((mul_le_mul_of_nonneg_right e (by positivity)).trans ?_)
  generalize (a : ℝ) ^ 2 / 2 ^ 115 = x at w; norm_num; nlinarith
theorem top_small : fR s a s.bmax ≤ 1 / 2 ^ 26 := by
  have e := exp_dbar f h ha (d := dMasked) dMasked_le.1 (by rw [dMasked_eq]; norm_num)
  have a1 : (a : ℝ) ≤ 4096 := by exact_mod_cast ha
  have M0 : 0 ≤ s.M := by linarith [f.one_lt_M]
  have u : (a : ℝ) ^ 2 * dMasked ^ 2 * s.M * exp (s.bmax ^ 2) / 2 ≤ 1 / 2 ^ 40 := by
    have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a1 2) (sq_nonneg dMasked)) f.M_le M0
      (by positivity)) (exp_b f) (exp_pos _).le (by positivity)
    rw [dMasked_eq] at this ⊢; norm_num at this ⊢; linarith
  have v : exp (2 * a * s.dbar dMasked) * ec * s.M ≤ 3.1 :=
    (mul_le_mul (mul_le_mul e ec_le (by linarith [one_le_ec]) (by norm_num)) f.M_le M0 (by norm_num)).trans (by norm_num)
  have v0 : 0 ≤ exp (2 * a * s.dbar dMasked) * ec * s.M := by have := one_le_ec; positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add (top_le f h) u) v0).trans ((mul_le_mul_of_nonneg_right v (by norm_num)).trans (by norm_num))
theorem fF_le (hM : 5 / 4 ≤ s.M) : fF s a ≤ 4 * a ^ 2 * (1 / 2 ^ κ) ^ 2 := by
  have b := dbar_le f h dMasked_le.1; have a1 : (a : ℝ) ≤ 4096 := by exact_mod_cast ha
  have x := cap_le h
  generalize (1 / 2 ^ κ : ℝ) = z at b x ⊢
  have y2 : yOf eps s.ω s.M dMasked s.bmax ≤ 1.05 * z := b.2.2.2.trans (by rw [dMasked_eq]; norm_num at x ⊢; linarith [x.1])
  have y1 : yOf eps s.ω s.M dMasked s.bmax ≤ 1.05 / 2 ^ 48 := y2.trans (by norm_num at x ⊢; linarith [x.2])
  have m : max 1 (1 / (s.M - 1)) ≤ 4 := max_le (by norm_num) (by rw [div_le_iff₀ (by linarith)]; linarith)
  have e : exp (a * (yOf eps s.ω s.M dMasked s.bmax * max 1 (1 / (s.M - 1)))) ≤ 1 + 2 * (1 / 2 ^ 30) :=
    exp_small ((mul_le_mul a1 (mul_le_mul y1 m (by positivity) (by norm_num)) (mul_nonneg b.2.2.1 (by positivity)) (by norm_num)).trans
      (by norm_num)) (by norm_num) (by norm_num)
  have q := mul_le_mul e (pow_le_pow_left₀ b.2.2.1 y2 2) (sq_nonneg _) (by norm_num)
  unfold fF Lemmas.GaussianHints.fF
  rw [div_le_iff₀ (by linarith), mul_assoc]
  refine (mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans ?_
  have w : (0 : ℝ) ≤ a ^ 2 * z ^ 2 := by positivity
  nlinarith [mul_nonneg w (sub_nonneg.2 hM)]
end Rime.Num
