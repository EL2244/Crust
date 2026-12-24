import Graupel.Flat.Proof.Fit.Bounds
import Graupel.Flat.Proof.Fit.Ring
/-! # Flat Graupel: reading a gate key from a phase, before and after the product with a lock secret -/
noncomputable section
namespace Graupel.Flat.Shift
open Classical Finset Function Common
open Graupel.Proof Graupel.Proof.Actual Graupel.Proof.Two.Actual
open Graupel.Proof.Two.Rows (wide le_wide wide_mul wide_sq placed_held)
variable {y : RQ} {r : Fin 14 → ℝ} {cap B : ℝ}

theorem coef_nat (n : ℕ) (x : RQ) (i) : coefficients (n * x) i = n * coefficients x i := by
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
theorem wide_of {e : Coefficients} (B0 : 0 ≤ B) (size : ∑ᶠ σ : RingOk →+* ℂ, ‖σ (RingOk.element e)‖ ^ 2 ≤ (B * realQ) ^ 2) :
    ‖wide (RingOk.element e)‖ ≤ B * realQ := by
  rw [finsum_eq_sum_of_fintype, ← wide_sq] at size
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg B0 (by norm_num [realQ])) size
theorem close_one {x : ZQ} {t : ℝ} (h : Within (fun _ : Fin 1 => x) (fun _ => t) cap) (c : 0 ≤ cap) : Close x t cap :=
  within_each h c 0
theorem holds_read (h : HoldsKey y r cap B) (c : 0 ≤ cap) (B0 : 0 ≤ B) (l : Fin 14) :
    Close (coefficients y ⟨16 * l, by omega⟩) (r l) (cap + B / 16) := by
  obtain ⟨v, J, e, rfl, free, near, size⟩ := h
  have small := within_each (within_red (u := e) (b := B / 16) (by linarith [le_wide e, wide_of B0 size])) (by positivity)
    ⟨16 * l, by omega⟩
  have := (close_one (near l) c).add small
  rw [Pi.zero_apply, add_zero] at this
  convert this using 1
  have := l.2
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, window_at, smul_eq_mul, mul_ite, mul_one,
    mul_zero, sum_ite_eq, mem_univ, if_true, free ⟨16 * l, by omega⟩ (.inl (by dsimp only; omega)), add_zero]
theorem holds_window (h : HoldsKey y r cap B) (c : 0 ≤ cap) (B0 : 0 ≤ B) {D : LockSecret} (small : ∀ i, |D i| ≤ 1)
    (light : ∑ i, D i ^ 2 ≤ 729) (top : ∀ i : Fin (4 * 256), 240 ≤ i.val % 256 → D i = 0) (n : ℕ) (R : Fin 14 → ℕ) {t : Fin 14 → ℝ}
    {ρ s : ℝ} (hR : ∀ l, Close (R l) (t l) ρ) (ρ0 : 0 ≤ ρ) (s0 : 0 ≤ s) {out : RQ}
    (near : Within (coefficients (out - ringElement (lockInRows D) * (n * y - ∑ l, R l * window l))) 0 s) (l : Fin 14) (i) :
    Close (windowColumns l (coefficients out) i) (D i * (n * r l - t l)) (n * cap + ρ + n * (729 * (B / 16)) + s) := by
  obtain ⟨v, J, e, rfl, free, hv, size⟩ := h
  unfold windowColumns lockColumns
  split_ifs with hi
  swap
  · exact ⟨0, by rw [abs_zero]; positivity, by simp [EqModOne, top i (not_lt.1 hi)]⟩
  have := i.2; have := l.2
  let p := lockPosition ⟨240 * (i / 256) + i % 256, by omega⟩
  have low : p.val % 256 < 16 := by simp only [p, lockPosition]; omega
  have at' : lockInRows D p = D i := (dif_pos hi).symm.trans (congrFun ((placed_held D).2 top) i)
  obtain ⟨u, hu⟩ := RingOk.element_bijective.2 (RingOk.element e * RingOk.element (lockInRows D))
  have := (le_wide u).trans ((congrArg (‖wide ·‖) hu).trans_le (wide_mul _ (by norm_num) (lane_le _ light)))
  have err := within_each (within_red (u := u) (b := 729 * (B / 16)) (by linarith [wide_of B0 size])) (by positivity) (slide l p)
  rw [show ringElement u = ringElement (lockInRows D) * ringElement e by
    rw [ringElement, ringElement, ringElement, hu, ← map_mul, mul_comm]] at err
  have one : |(D i : ℝ)| ≤ 1 := by exact_mod_cast small i
  have all := (((((close_one (hv l) c).times n (c := n) (by simp)).add (hR l).neg).times (D i) one).add
    (err.times n (c := n) (by simp))).add (within_each near s0 (slide l p))
  simp only [Pi.zero_apply, mul_zero, add_zero, one_mul, Int.cast_natCast, ← sub_eq_add_neg] at all
  convert all using 1
  show coefficients out (slide l p) = _
  generalize hG : ringElement (lockInRows D) = G
  have w (l') : coefficients (G * window l') (slide l p) = if l = l' then (D i : ZQ) else 0 := by
    rw [← hG, window_moves (placed_held D).1 l l' p low, at']
  have z : coefficients (G * J) (slide l p) = 0 := hG ▸ free_misses (placed_held D).1 free _ (by simp only [slide]; omega)
  rw [show G * (n * (∑ l, v l • window l + J + ringElement e) - ∑ l, R l * window l) =
      n * (∑ l, v l • (G * window l) + G * J + G * ringElement e) - ∑ l, R l * (G * window l) by
    simp only [mul_add, mul_sub, mul_sum, mul_left_comm G, mul_smul_comm]]
  simp only [map_sub, map_add, map_sum, map_smul, coef_nat, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, w, z,
    smul_eq_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  ring
end Graupel.Flat.Shift
