import LatticeFold.Setting
import DiscreteGaussianTails
/-! Tools for the count of lattice points in an ellipsoid: a bound on Gaussian sums over cosets, and (1 + eps(π / log 4N))^N ≤ 2. -/
open Finset Matrix Real IntegerGaussian LatticeThetaSums
noncomputable section
namespace LatticeFold
open Classical

/-- A Gaussian sum over any coset, times √det G, is at most (1 + eps a)^n if the diagonal entries of G are at most a. -/
theorem theta_le (a : ℝ) (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ) (pd : G.PosDef) (hd : ∀ i, G i i ≤ a) (c : Fin n → ℝ) :
    √G.det * th G c ≤ (1 + eps a) ^ n := by
  induction n with
  | zero => simp [th, gs]
  | succ n ih =>
    obtain ⟨D, g, s, pD, s0, dt, h, -⟩ := block G pd
    have inj : ∀ x y : ℝ, exp (-π * x) ≤ exp (-π * y) → y ≤ x := fun x y k => by
      have := exp_le_exp.1 k; nlinarith [pi_pos]
    have hD : ∀ i, D i i ≤ a := fun i => le_trans (inj _ _ (le_of_eq (by
      have := h 0 (Pi.single i 1)
      have e : (Fin.cons 0 (Pi.single i 1) : Fin (n + 1) → ℝ) = Pi.single i.succ 1 := by
        ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [Pi.single_apply, (Fin.succ_ne_zero _).symm]
      simpa [gs, w, e] using this))) (hd i.succ)
    have hs : s ≤ a := le_trans (inj _ _ (by
      have := h 1 0
      have e : (Fin.cons 1 0 : Fin (n + 1) → ℝ) = Pi.single 0 1 := by
        ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
      rw [e] at this
      have k : gs D (0 + (1 : ℝ) • g) ≤ 1 := exp_le_one_iff.2 (by nlinarith [qnn D pD (0 + (1 : ℝ) • g), pi_pos])
      have := this.trans_le (mul_le_of_le_one_right (exp_pos _).le k)
      simpa [gs, w] using this)) (hd 0)
    have S1 := (ce n).summable_iff.2 (sumN G pd c)
    have d0 := sqrt_pos.2 pD.det_pos
    have e0 : 0 ≤ eps a := tsum_nonneg fun _ => by positivity
    have z : √s * Z s (c 0) ≤ 1 + eps a := by linarith [(abs_le.1 (smooth s (c 0) s0)).2, eps_mono s0 hs]
    have b : th G c ≤ Z s (c 0) * ((1 + eps a) ^ n / √D.det) := by
      rw [th, ← (ce n).tsum_eq]
      refine (S1.tsum_prod.trans (Summable.tsum_comm (f := fun y k => gs G (re (ce n (y, k)) - c)) S1).symm).trans_le ?_
      rw [Z, ← tsum_mul_right]
      refine (S1.prod_symm.prod).tsum_le_tsum (fun k => ?_) ((w_sum s (c 0) s0).mul_right _)
      simp only [ce_re, h, w_sh, tsum_mul_left, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      rw [le_div_iff₀' d0]
      have := ih D pD hD (Fin.tail c - (k - c 0) • g)
      simpa only [th, sub_sub_eq_add_sub, add_sub_right_comm] using this
    rw [dt, sqrt_mul s0.le, pow_succ']
    calc √s * √D.det * th G c ≤ √s * √D.det * (Z s (c 0) * ((1 + eps a) ^ n / √D.det)) := by gcongr
      _ = √s * Z s (c 0) * (1 + eps a) ^ n := by field_simp
      _ ≤ _ := by gcongr

theorem eps_pow {N : ℕ} (N0 : 0 < N) : (1 + eps (π / log (4 * N))) ^ N ≤ 2 := by
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast N0
  have l0 : 0 < log (4 * N : ℝ) := log_pos (by linarith)
  set x : ℝ := (4 * N : ℝ)⁻¹ with hx
  have x0 : 0 < x := by positivity
  have x1 : x < 1 := by rw [hx, inv_lt_one₀ (by positivity)]; linarith
  have g := (hasSum_geometric_of_lt_one x0.le x1).mul_left x
  have hs : HasSum (fun n : ℤ => if n = 0 then 0 else x ^ n.natAbs) (x * (1 - x)⁻¹ + 0 + x * (1 - x)⁻¹) := by
    have := HasSum.of_add_one_of_neg_add_one (f := fun n : ℤ => if n = 0 then 0 else x ^ n.natAbs)
      (m := x * (1 - x)⁻¹) (m' := x * (1 - x)⁻¹) ?_ ?_
    · simpa using this
    all_goals
      convert g using 2 with n
      rw [if_neg (by omega), ← pow_succ']; congr 1
  have e : eps (π / log (4 * N)) ≤ x * (1 - x)⁻¹ + 0 + x * (1 - x)⁻¹ := by
    refine hasSum_le (fun n => ?_) (sm' _ (by positivity)).hasSum hs
    split_ifs with c; · rfl
    have : x = exp (-log (4 * N)) := by rw [Real.exp_neg, exp_log (by positivity)]
    rw [this, ← exp_nat_mul, exp_le_exp, show -π / (π / log (4 * N)) = -log (4 * N) by field_simp]
    have a : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.2 c
    have b : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by simp
    rw [b]; nlinarith [mul_nonneg (mul_nonneg l0.le (by linarith : (0 : ℝ) ≤ n.natAbs)) (sub_nonneg.2 a)]
  have e0 : 0 ≤ eps (π / log (4 * N)) := tsum_nonneg fun _ => by positivity
  have f : x * (1 - x)⁻¹ = (4 * N - 1 : ℝ)⁻¹ := by
    have : (4 * N - 1 : ℝ) ≠ 0 := by linarith
    rw [hx]; field_simp
  have k : (N : ℝ) * eps (π / log (4 * N)) ≤ log 2 := by
    have : (N : ℝ) * (4 * N - 1 : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
    rw [f] at e
    nlinarith [log_two_gt_d9]
  calc _ ≤ exp (eps (π / log (4 * N))) ^ N := by gcongr; linarith [add_one_le_exp (eps (π / log (4 * N)))]
    _ ≤ exp (log 2) := by rw [← exp_nat_mul]; exact exp_le_exp.2 k
    _ = 2 := exp_log two_pos
end LatticeFold
