import Ml87.Glaze.Centred.JointTest.Proof.Hosts
import Ml87.Glaze.Centred.JointTest.Proof.CosetMass
import Ml87.Glaze.JointTest.Nonce.Main
-- A copy of `Glaze.Centred.JointTest.Proof.CosetSum` at the constants of ML-DSA-87.
/-! # A sum of Gaussians on cosets is a Gaussian on the summed coset -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Test Units
open Finset hiding image
open scoped ENNReal
/-- The deviations of a sum of `h` nonces. -/
def widened (h : ℕ) (σ : RealPair) : RealPair := √(h : ℝ) • σ
theorem Above.smul {s1 s2 t : ℝ} {σ : RealPair} (a : Above s1 s2 σ) (p1 : 0 < s1) (p2 : 0 < s2) (ht : (√2)⁻¹ ≤ t) :
    Above (s1 / √2) (s2 / √2) (t • σ) := by
  have r : (0 : ℝ) ≤ (√2)⁻¹ := by positivity
  exact ⟨fun i => (div_eq_inv_mul ..).trans_le (mul_le_mul ht (a.1 i) p1.le (r.trans ht)),
    fun i => (div_eq_inv_mul ..).trans_le (mul_le_mul ht (a.2 i) p2.le (r.trans ht))⟩
theorem le_widened {s1 s2 : ℝ} {σ : RealPair} (a : Above s1 s2 σ) (p1 : 0 < s1) (p2 : 0 < s2) {h : ℕ} (hh : 0 < h) :
    Above (s1 / √2) (s2 / √2) (widened h σ) :=
  a.smul p1 p2 ((inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)).trans (Real.one_le_sqrt.2 (Nat.one_le_cast.2 hh)))
variable {η s1 s2 : ℝ} {σ : RealPair} {A : Mat} (h0 : 0 ≤ η) (h1 : η < 1) (p1 : 0 < s1) (p2 : 0 < s2) (up : Above s1 s2 σ)
  (even : Smoothing.Even η (s1 / √2) (s2 / √2) A)
include h0 h1 p1 p2 up even
/-- The image of a wide Gaussian is within the smoothing factor of uniform, both ways. -/
theorem image_band {h : ℕ} (hh : 0 < h) (u : RealPair) (w : Common.Vec 8 Fq) :
    (.ofReal (smoothFactor η))⁻¹ * ((q : ℝ≥0∞) ^ 2048)⁻¹ ≤ (spread (widened h σ) u).map (image A) w ∧
    (spread (widened h σ) u).map (image A) w ≤ .ofReal (smoothFactor η) * ((q : ℝ≥0∞) ^ 2048)⁻¹ := by
  obtain ⟨w1, w2⟩ := le_widened up p1 p2 hh
  have r : (0 : ℝ) < √2 := by positivity
  have s := Smoothing.even_smooths η _ _ A (div_pos p1 r) (div_pos p2 r) h1 even (widened h σ) u w1 w2
  dsimp only at s
  obtain ⟨a, b⟩ := s
  unfold spread
  have e : Common.unif (Common.Vec 8 Fq) w = ((q : ℝ≥0∞) ^ 2048)⁻¹ := by
    rw [Smoothing.unif_vec, ENNReal.ofReal_inv_of_pos (pow_pos (by norm_num [q]) _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have f0 : ENNReal.ofReal (smoothFactor η) ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos (by linarith) (by linarith))).ne'
  rw [← e, ENNReal.inv_mul_le_iff f0 ENNReal.ofReal_ne_top]
  unfold smoothFactor RatioLe at *
  exact ⟨b w, a w⟩
omit h0 in
theorem coset_each : ∀ (n : ℕ) (u : Fin (n + 1) → RealPair) (w : Fin (n + 1) → Common.Vec 8 Fq),
    RatioLe (.ofReal (smoothFactor η) ^ n) ((each (n + 1) fun i => given (spread σ (u i)) (image A · = w i)).map fun y => ∑ i, y i)
      (given (spread (widened (n + 1) σ) (∑ i, u i)) (image A · = ∑ i, w i))
  | 0, u, w => by
    have : ((each (0 + 1) fun i => given (spread σ (u i)) (image A · = w i)).map fun y => ∑ i, y i) =
        given (spread σ (u 0)) (image A · = w 0) := ext_mean fun g => by
      simp only [each, mean_map, mean_bind', mean_pure', Fin.sum_univ_succ, Fin.cons_zero, univ_eq_empty, sum_empty, add_zero]
    rw [this, Fin.sum_univ_succ u, Fin.sum_univ_succ w]
    simp only [univ_eq_empty, sum_empty, add_zero, widened, zero_add, Nat.cast_one, Real.sqrt_one, one_smul, pow_zero]
    exact RatioLe.refl _
  | n + 1, u, w => by
    have ih := coset_each n (fun i => u i.succ) fun i => w i.succ
    have r : (0 : ℝ) < √2 := by positivity
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have q1 := Real.sq_sqrt (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity)
    have q2 := Real.sq_sqrt (show (0 : ℝ) ≤ (n + 1 + 1 : ℕ) by positivity)
    have c0 : (0 : ℝ) < √(n + 1 + 1 : ℕ) := by positivity
    have v : (√2)⁻¹ ≤ √(n + 1 : ℕ) / √(n + 1 + 1 : ℕ) := by
      rw [← Real.sqrt_div (by positivity), ← Real.sqrt_inv]
      gcongr
      rw [le_div_iff₀ (by positivity)]; push_cast; linarith
    have one := le_widened up p1 p2 one_pos
    simp only [widened, Nat.cast_one, Real.sqrt_one, one_smul] at one
    have e (s : ℝ) : (√(n + 1 + 1 : ℕ) * s) ^ 2 = s ^ 2 + (√(n + 1 : ℕ) * s) ^ 2 ∧
        √(n + 1 : ℕ) / √(n + 1 + 1 : ℕ) * s * (√(n + 1 + 1 : ℕ) * s) = s * (√(n + 1 : ℕ) * s) :=
      ⟨by simp only [mul_pow, q1, q2]; push_cast; ring, by field_simp⟩
    have step := coset_conv h1 (div_pos p1 r) (div_pos p2 r) even one (le_widened up p1 p2 n.succ_pos) (le_widened up p1 p2 (n + 1).succ_pos)
      (up.smul p1 p2 v) (fun i => e _) (fun i => e _)
      (u 0) (∑ i : Fin (n + 1), u i.succ) (w 0) (∑ i : Fin (n + 1), w i.succ)
    rw [Gauss.sum_each_succ, Fin.sum_univ_succ u, Fin.sum_univ_succ w, pow_succ]
    simpa only [one_mul] using ((RatioLe.refl _).conv ih).trans step
/-- Independent draws on cosets sum to a draw on the coset of the summed images, within one factor for each draw. -/
theorem coset_sum {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → RealPair) (w : ι → Common.Vec 8 Fq) :
    RatioLe (.ofReal (smoothFactor η) ^ Fintype.card ι)
      ((indep fun i => given (spread σ (u i)) (image A · = w i)).map fun y => ∑ i, y i)
      (given (spread (widened (Fintype.card ι) σ) (∑ i, u i)) (image A · = ∑ i, w i)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  have key : ∀ (m : ℕ) (e : ι ≃ Fin m), m = n + 1 → RatioLe (.ofReal (smoothFactor η) ^ m)
      ((each m fun k => given (spread σ (u (e.symm k))) (image A · = w (e.symm k))).map fun x => ∑ i, x (e i))
      (given (spread (widened m σ) (∑ i, u i)) (image A · = ∑ i, w i)) := by
    rintro _ e rfl
    rw [← e.symm.sum_comp u, ← e.symm.sum_comp w, show (fun x : Fin (n + 1) → Pair => ∑ i, x (e i)) = fun x => ∑ i, x i from
      funext fun x => e.sum_comp x]
    refine (coset_each h1 p1 p2 up even n _ _).mono (pow_le_pow_right₀ (ENNReal.one_le_ofReal.2 ?_) n.le_succ)
    rw [smoothFactor, one_le_div (by linarith)]; linarith
  rw [indep, PMF.map_comp]
  exact key _ _ hn
omit h0 h1 p1 p2 up even in
/-- A shift by an integer vector moves centre and coset. -/
theorem given_shift {τ : RealPair} (t : Wide τ) (u : RealPair) (w : Common.Vec 8 Fq) (d : Pair) :
    (given (spread τ u) (image A · = w)).map (· + d) = given (spread τ (u + real d)) (image A · = w + image A d) := by
  have sh (y : Pair) : spread τ (u + real d) y = spread τ u (y - d) := by
    rw [spread, spread, Gauss.indep₂_apply, Gauss.indep₂_apply]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i _ => Gauss.gauss_add_int (t.1 i).ne' _ _ _)
      (prod_congr rfl fun i _ => Gauss.gauss_add_int (t.2 i).ne' _ _ _)
  have e : spread τ u = (spread τ (u + real d)).map (Equiv.addRight d).symm := by
    ext y; rw [map_equiv_apply, sh, Equiv.symm_symm, Equiv.coe_addRight, add_sub_cancel_right]
  rw [← given_map_equiv (Equiv.addRight d) (spread τ (u + real d)), ← e]
  exact congrArg (fun t => (given (spread τ u) t).map (· + d)) (funext fun y => by
    simp only [Equiv.coe_addRight]; rw [Common.image_add, add_left_inj])
end JointTest.Proof
