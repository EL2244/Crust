import Rime.Estimates.Proof.Bound.NumCert
open Rime.Constants
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Num
open Real Finset Rime.Num
open Rime.Constants (ofRow)
open Rime.Lemmas.Hybrids.TN (expUp1 exp_le_expUp1)
open Rime.Lemmas.RenyiNumbers (expNeg exp_neg_le)
theorem pow_near {x δ z : ℝ} {n : ℕ} (h0 : 0 ≤ x) (h : x ≤ 1 + δ) (hz : n * δ ≤ z) (z0 : 0 ≤ z) (z1 : z ≤ 1) : x ^ n ≤ 1 + z + z ^ 2 := by
  have a := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := z) (by rwa [abs_of_nonneg z0]))).2
  refine (pow_le_pow_left₀ h0 (h.trans (by linarith [add_one_le_exp δ] : _ ≤ exp δ)) n).trans ?_
  rw [← exp_nat_mul]; linarith [exp_le_exp.2 hz]
theorem ec_close : ec ≤ 1 + 1.01 / 2 ^ 109 := by unfold ec; rw [eps_eq, div_le_iff₀ (by norm_num)]; norm_num
theorem ec_pow {n : ℕ} (h : n ≤ 10000 * 2 ^ 64) : ec ^ n ≤ 1 + 1 / 2 ^ 31 := by
  have : (n : ℝ) ≤ 10000 * 2 ^ 64 := by exact_mod_cast h
  exact (pow_near (z := 10100 / 2 ^ 45) (by linarith [one_le_ec]) ec_close
    ((mul_le_mul_of_nonneg_right this (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)).trans (by norm_num)
theorem vector_le : 0 ≤ vector ∧ 2 ^ 64 * vector ≤ 1 / 128000 := by
  have a : (2 : ℝ) ^ (-0.43 : ℝ) ≤ 1000 / 1347 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show 100 ≠ 0 by norm_num), ← rpow_natCast, ← rpow_mul (by norm_num),
      show (-0.43 : ℝ) * (100 : ℕ) = -(43 : ℕ) by norm_num, rpow_neg (by norm_num), rpow_natCast]
    norm_num
  have b : (2 : ℝ) ^ (-92.43 : ℝ) = 1 / 2 ^ 92 * 2 ^ (-0.43 : ℝ) := by
    rw [show (-92.43 : ℝ) = -(92 : ℕ) + -0.43 by norm_num, rpow_add (by norm_num), rpow_neg (by norm_num), rpow_natCast, one_div]
  have c : (2 : ℝ) ^ (-118.1 : ℝ) ≤ 1 / 2 ^ 118 := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show (-118.1 : ℝ) ≤ -(118 : ℕ) by norm_num)).trans (le_of_eq ?_)
    rw [rpow_neg (by norm_num), rpow_natCast, one_div]
  unfold vector
  refine ⟨by positivity, ?_⟩
  rw [b]; norm_num at a c ⊢; linarith
theorem vector_mul {q k j : ℕ} (hq : q ≤ 2 ^ 64) (hj : j ≤ 2 ^ 64) : (q : ℝ) * k * vector + j * vector ≤ (k + 1 : ℕ) / 128000 := by
  have v := vector_le; have q1 : (q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
  have j1 : (j : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hj
  have a := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right q1 v.1).trans v.2) (show (0 : ℝ) ≤ k by positivity)
  have b := (mul_le_mul_of_nonneg_right j1 v.1).trans v.2
  push_cast; linarith
def loop : ℝ := ec ^ 2 / (1 - (1 - Constants.p0 / (8 * ec)) ^ 512)
theorem loop_le : 0 ≤ loop ∧ loop ≤ 1 + 0.8 / 2 ^ 97 := by
  have e1 := one_le_ec; have e2 := ec_close
  have r1 : 1 - Constants.p0 / (8 * ec) ≤ 0.87651 := by
    have : 0.12349 ≤ Constants.p0 / (8 * ec) := by unfold Constants.p0; rw [le_div_iff₀ (by linarith)]; norm_num at e2 ⊢; linarith
    linarith
  have r0 : 0 ≤ 1 - Constants.p0 / (8 * ec) := by
    have : Constants.p0 / (8 * ec) ≤ 1 := by unfold Constants.p0; rw [div_le_one (by linarith)]; linarith
    linarith
  have s : (1 - Constants.p0 / (8 * ec)) ^ 512 ≤ 0.79 / 2 ^ 97 := (pow_le_pow_left₀ r0 r1 512).trans (by norm_num)
  have q := pow_le_pow_left₀ (by linarith) e2 2
  unfold loop
  generalize (1 - Constants.p0 / (8 * ec)) ^ 512 = w at s
  have w1 : 0 < 1 - w := by norm_num at s; linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ w1]; norm_num at s q ⊢; linarith
theorem loop_pow {n : ℕ} (h : n ≤ 1000 * 2 ^ 64) : loop ^ n ≤ 1 + 1 / 2 ^ 20 := by
  have : (n : ℝ) ≤ 1000 * 2 ^ 64 := by exact_mod_cast h
  exact (pow_near (z := 800 / 2 ^ 33) loop_le.1 loop_le.2 ((mul_le_mul_of_nonneg_right this (by norm_num)).trans (by norm_num))
    (by norm_num) (by norm_num)).trans (by norm_num)
theorem points_le {n : ℕ} (h : n ≤ 1000 * 2 ^ 64) : 0 ≤ cell ∧ 8 * (n : ℝ) ^ 2 * cell + 8 * n / 2 ^ 384 ≤ 1 / 2 ^ 307 := by
  have n1 : (n : ℝ) ≤ 1000 * 2 ^ 64 := by exact_mod_cast h
  have c0 : 0 ≤ cell := by unfold cell; positivity
  have c1 : cell ≤ 1 / 2 ^ 480 := by
    rw [← zneg 480]; unfold cell; exact zpow_le_zpow_right₀ one_le_two (by omega)
  have := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) n1 2) (show (0 : ℝ) ≤ 8 by norm_num)) c1 c0 (by norm_num)
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left n1 (show (0 : ℝ) ≤ 8 by norm_num)) (show (0 : ℝ) ≤ 2 ^ 384 by positivity)
  refine ⟨c0, ?_⟩
  norm_num at *; linarith
theorem deltas : 0 ≤ deltaA ∧ 0 ≤ deltaE ∧ deltaA + deltaE ≤ 1 / 2 ^ 218 := by
  have a : deltaA = 1 / 2 ^ 219 := zneg 219
  have b : deltaE = 1 / 2 ^ 250 := zneg 250
  rw [a, b]; norm_num
theorem plain_le {s l X X' e x : ℝ} {k Λ a : ℕ} (hs : s ≤ k / 128000) (hl : l ≤ Λ) (ha : 1 ≤ a) (X0 : 0 ≤ X) (hX : X ≤ X')
    (x0 : 0 ≤ x) : deltaA + deltaE + exp s * ((√(exp (l / a) * X ^ (1 - 1 / a : ℝ) + e) + x) ^ 2) ^ (1 - 1 / 16384 : ℝ) ≤
    1 / 2 ^ 218 + exp (k / 128000) * ((√(exp (Λ / a) * X' ^ (1 - 1 / a : ℝ) + e) + x) ^ 2) ^ (1 - 1 / 16384 : ℝ) := by
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have θ : (0 : ℝ) ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; exact a1
  exact add_le_add deltas.2.2 (mul_le_mul (exp_le_exp.2 hs) (rpow_le_rpow (sq_nonneg _)
    (pow_le_pow_left₀ (by positivity) (add_le_add (sqrt_le_sqrt (add_le_add (mul_le_mul (exp_le_exp.2 (by gcongr))
      (rpow_le_rpow X0 hX θ) (rpow_nonneg X0 _) (exp_pos _).le) le_rfl)) le_rfl) 2) (by norm_num)) (rpow_nonneg (sq_nonneg _) _)
    (exp_pos _).le)
theorem le_foldr {α : Type} [LinearOrder α] [Zero α] {l : List α} {x : α} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih => rcases List.mem_cons.1 h with rfl | h
                   exacts [le_max_left .., le_max_of_le_right (ih h)]
theorem log_ec {a : ℝ} (h : 0 ≤ a) : a * log ec ≤ a / 2 ^ 108 := by
  have := log_le_sub_one_of_pos (show 0 < ec by linarith [one_le_ec])
  exact (mul_le_mul_of_nonneg_left (show log ec ≤ 1 / 2 ^ 108 by linarith [ec_near]) h).trans (le_of_eq (by ring))
theorem order_le (high : Bool) : 1 ≤ order high ∧ order high ≤ 4096 := by cases high <;> simp [order]
theorem least_le {L Z f : ℕ} (hf : 1000 < f) (h : expNeg (L / Z) ≤ 1 - 1000 / f) :
    0 ≤ exp (L / Z) / (exp (L / Z) - 1) ∧ exp (L / Z) / (exp (L / Z) - 1) ≤ f / 1000 := by
  have a := exp_neg_le (y := L / Z) (by positivity); have b := (Rat.cast_le (K := ℝ)).2 h
  push_cast at a b; rw [exp_neg] at a
  have c := a.trans b; have p := exp_pos ((L : ℝ) / Z)
  generalize exp ((L : ℝ) / Z) = M at *
  have f0 : (1000 : ℝ) < f := by exact_mod_cast hf
  have k : (0 : ℝ) < 1000 / f := by positivity
  have e : M / (M - 1) = 1 / (1 - M⁻¹) := by
    rw [← mul_div_mul_left 1 _ p.ne', mul_one, mul_sub, mul_one, mul_inv_cancel₀ p.ne']
  rw [e]
  exact ⟨div_nonneg zero_le_one (by linarith), (one_div_le_one_div_of_le k (by linarith)).trans (le_of_eq (by field_simp))⟩
theorem gamma_le (L Z lo m : ℕ) : let γ : ℝ := ⨆ h : Icc lo m, (h : ℝ) / exp (L / Z) ^ (h : ℕ)
    0 ≤ γ ∧ γ ≤ gammaUp (L / Z) lo m := by
  have z : (0 : ℚ) ≤ gammaUp (L / Z) lo m := by
    unfold gammaUp; generalize List.map _ _ = l; induction l with
    | nil => rfl
    | cons a l ih => exact le_max_of_le_right ih
  refine ⟨Real.iSup_nonneg fun h => by positivity, Real.iSup_le (fun h => ?_) (by exact_mod_cast z)⟩
  have hm := mem_Icc.1 h.2
  have a : (h : ℕ) * expNeg ((h : ℕ) * (L / Z)) ≤ gammaUp (L / Z) lo m :=
    le_foldr (List.mem_map.2 ⟨h, List.mem_range.2 (by omega), if_pos hm.1⟩)
  have b := exp_neg_le (y := (h : ℕ) * (L / Z)) (by positivity)
  have a' := (Rat.cast_le (K := ℝ)).2 a
  push_cast at a' b
  refine le_trans ?_ a'
  rw [← exp_nat_mul, div_eq_mul_inv, ← exp_neg]
  exact mul_le_mul_of_nonneg_left b (by positivity)
theorem lam_le {ρ : Row} (f : (ofRow ρ).Fine ρ.L) {q l : ℕ} (hq : q ≤ 2 ^ 64) {lam high κ c} (h : FitsFlags ρ lam high κ c) (hl : l < ρ.t)
    (ht : ρ.t ≤ 10) (hL : ρ.Z ≤ 4 * ρ.lnMZ) {γ : ℝ} (γ0 : 0 ≤ γ) (γ1 : γ ≤ gammaUp (ρ.lnMZ / ρ.Z) (ρ.t - l) (min ρ.t (ρ.n - l))) :
    let a : ℝ := order high; let m : ℕ := min ρ.t (ρ.n - l); let s := ofRow ρ
    q * ρ.K * (γ * (1 + (ec - 1)) ^ (a * m) * exp (m * fR s a s.bmax) * (s.M * gb s a) +
      m * (fF s a + a * log ec)) ≤ pick high (lam.getD l (0, 0)) := by
  have ha := (order_le high).2
  obtain ⟨s, g, k⟩ := h
  have k' := (Rat.cast_le (K := ℝ)).2 (k _ hl); push_cast at k'
  rw [← Nat.cast_min] at k'
  have m5 : ((min ρ.t (ρ.n - l) : ℕ) : ℝ) ≤ 10 := by exact_mod_cast (min_le_left _ _).trans ht
  dsimp only
  generalize min ρ.t (ρ.n - l) = m at *
  have a1 : ((order high : ℕ) : ℝ) ≤ 4096 := by exact_mod_cast ha
  have Z0 : (0 : ℝ) < ρ.Z := f.Z_pos
  have L1 : (1 / 4 : ℝ) ≤ ρ.lnMZ / ρ.Z := by
    rw [le_div_iff₀ Z0]; have : (ρ.Z : ℝ) ≤ 4 * ρ.lnMZ := by exact_mod_cast hL
    linarith
  have M1 : 5 / 4 ≤ (ofRow ρ).M := by change _ ≤ exp (ρ.lnMZ / ρ.Z); linarith [add_one_le_exp ((ρ.lnMZ : ℝ) / ρ.Z)]
  have M2 : (ofRow ρ).M ≤ expUp1 (ρ.lnMZ / ρ.Z) := by
    have := exp_le_expUp1 (x := ρ.lnMZ / ρ.Z) (by positivity) (by
      have : (((ρ.lnMZ / ρ.Z : ℚ)) : ℝ) ≤ 1 := by push_cast; exact (div_le_one Z0).2 (by exact_mod_cast f.2.2.2.2.1)
      exact_mod_cast this)
    push_cast at this; exact this
  have G := gUp_nonneg g
  have r := rpow_small (y := ec - 1) (p := (order high : ℕ) * (m : ℕ)) (z := 1 / 2 ^ 90) (by linarith [one_le_ec])
    (by positivity) ((mul_le_mul (show ec - 1 ≤ 1 / 2 ^ 108 by linarith [ec_near]) (mul_le_mul a1 m5 (by positivity) (by norm_num))
      (by positivity) (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have e : exp ((m : ℕ) * fR (ofRow ρ) (order high) (ofRow ρ).bmax) ≤ 1 + 2 * (1 / 2 ^ 22) :=
    exp_small ((mul_le_mul_of_nonneg_left (top_small f s ha) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right m5 (by norm_num)).trans (by norm_num))) (by norm_num) (by norm_num)
  have mean : (ofRow ρ).M * gb (ofRow ρ) (order high) ≤
      (1 + 1 / 2 ^ 33) * (expUp1 (ρ.lnMZ / ρ.Z) * (gUp (ofRow ρ) c + (order high : ℕ) ^ 2 / 2 ^ 115)) :=
    (mul_le_mul_of_nonneg_left (gb_le f s ha g) (by linarith)).trans
      ((mul_le_mul_of_nonneg_right M2 (by positivity)).trans (le_of_eq (by ring)))
  have w0 : (0 : ℝ) ≤ expUp1 (ρ.lnMZ / ρ.Z) * (gUp (ofRow ρ) c + (order high : ℕ) ^ 2 / 2 ^ 115) :=
    mul_nonneg (by linarith) (by positivity)
  have small := add_le_add (fF_le f s ha M1) (log_ec (show (0 : ℝ) ≤ (order high : ℕ) by positivity))
  have q1 : (q : ℝ) * ρ.K ≤ 2 ^ 64 * ρ.K := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity)
  refine le_trans ?_ k'
  generalize (expUp1 (ρ.lnMZ / ρ.Z) * (gUp (ofRow ρ) c + (order high : ℕ) ^ 2 / 2 ^ 115) : ℝ) = w at *
  have p0 := rpow_nonneg (show 0 ≤ 1 + (ec - 1) by linarith [one_le_ec]) ((order high : ℕ) * (m : ℕ) : ℝ)
  have x : (1 + (ec - 1)) ^ ((order high : ℕ) * (m : ℕ) : ℝ) *
      exp ((m : ℕ) * fR (ofRow ρ) (order high) (ofRow ρ).bmax) * ((ofRow ρ).M * gb (ofRow ρ) (order high)) ≤
      (1 + 1 / 2 ^ 20) * w :=
    (mul_le_mul_of_nonneg_left mean (mul_nonneg p0 (exp_pos _).le)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul r e (exp_pos _).le (by norm_num)) (by positivity)).trans (by norm_num; nlinarith))
  have y := (mul_le_mul_of_nonneg_left x γ0).trans (mul_le_mul_of_nonneg_right γ1 (by positivity))
  have y0 := mul_nonneg (γ0.trans γ1) (show 0 ≤ (1 + 1 / 2 ^ 20) * w by positivity)
  rw [← mul_assoc γ, ← mul_assoc γ] at y
  exact (mul_le_mul_of_nonneg_left (add_le_add y (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg m))) (by positivity)).trans
    (mul_le_mul_of_nonneg_right q1 (add_nonneg y0 (by positivity)))
end Rime.Estimates.Num
