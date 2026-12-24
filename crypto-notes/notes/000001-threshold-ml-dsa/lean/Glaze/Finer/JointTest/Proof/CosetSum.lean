import Glaze.Finer.JointTest.Proof.Hosts
import Glaze.Finer.JointTest.Proof.CosetMass
import Glaze.Finer.JointTest.Nonce.Main
-- A copy of `JointTest.Proof.CosetSum` for cells of 11 bits and more signers.
/-! # A sum of Gaussians on cosets is a Gaussian on the summed coset -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical Test Units
open Finset hiding image
open scoped ENNReal
/-- The deviations of a sum of `h` nonces. -/
def widened (h : ℕ) (σ : ℝ × ℝ) : ℝ × ℝ := (√h * σ.1, √h * σ.2)
theorem le_widened {σ : ℝ × ℝ} (s1 : 2 ≤ σ.1) (s2 : 2 ≤ σ.2) {h : ℕ} (hh : 0 < h) :
    σ.1 / √2 ≤ (widened h σ).1 ∧ σ.2 / √2 ≤ (widened h σ).2 := by
  have a : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have b : (1 : ℝ) ≤ √h := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hh)
  exact ⟨(div_le_self (by linarith) a).trans (le_mul_of_one_le_left (by linarith) b),
    (div_le_self (by linarith) a).trans (le_mul_of_one_le_left (by linarith) b)⟩
variable {η : ℝ} {σ : ℝ × ℝ} {A : Mat} (h0 : 0 ≤ η) (h1 : η < 1) (s1 : 2 ≤ σ.1) (s2 : 2 ≤ σ.2)
  (even : Smoothing.Even η (σ.1 / √2) (σ.2 / √2) A)
include h0 h1 s1 s2 even
/-- The image of a wide Gaussian is within the smoothing factor of uniform, both ways. -/
theorem image_band {h : ℕ} (hh : 0 < h) (u : RealPair) (w : Common.Vec 6 Fq) :
    (.ofReal (smoothFactor η))⁻¹ * ((q : ℝ≥0∞) ^ 1536)⁻¹ ≤ (around (widened h σ) u).map (image A) w ∧
    (around (widened h σ) u).map (image A) w ≤ .ofReal (smoothFactor η) * ((q : ℝ≥0∞) ^ 1536)⁻¹ := by
  obtain ⟨w1, w2⟩ := le_widened s1 s2 hh
  have r : (0 : ℝ) < √2 := by positivity
  have s := Smoothing.even_smooths η _ _ A (div_pos (by linarith) r) (div_pos (by linarith) r) h1 even
    (fun _ => (widened h σ).1, fun _ => (widened h σ).2) u (fun _ => w1) fun _ => w2
  dsimp only at s
  obtain ⟨a, b⟩ := s
  unfold around
  have e : Common.unif (Common.Vec 6 Fq) w = ((q : ℝ≥0∞) ^ 1536)⁻¹ := by
    rw [Smoothing.unif_vec, ENNReal.ofReal_inv_of_pos (pow_pos (by norm_num [q]) _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have f0 : ENNReal.ofReal (smoothFactor η) ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos (by linarith) (by linarith))).ne'
  rw [← e, ENNReal.inv_mul_le_iff f0 ENNReal.ofReal_ne_top]
  unfold smoothFactor RatioLe at *
  exact ⟨b w, a w⟩
omit h0 in
theorem coset_each : ∀ (n : ℕ) (u : Fin (n + 1) → RealPair) (w : Fin (n + 1) → Common.Vec 6 Fq),
    RatioLe (.ofReal (smoothFactor η) ^ n) ((each (n + 1) fun i => given (around σ (u i)) (image A · = w i)).map fun y => ∑ i, y i)
      (given (around (widened (n + 1) σ) (∑ i, u i)) (image A · = ∑ i, w i))
  | 0, u, w => by
    have : ((each (0 + 1) fun i => given (around σ (u i)) (image A · = w i)).map fun y => ∑ i, y i) =
        given (around σ (u 0)) (image A · = w 0) := ext_mean fun g => by
      simp only [each, mean_map, mean_bind', mean_pure', Fin.sum_univ_succ, Fin.cons_zero, univ_eq_empty, sum_empty, add_zero]
    rw [this, Fin.sum_univ_succ u, Fin.sum_univ_succ w]
    simp only [univ_eq_empty, sum_empty, add_zero, widened, zero_add, Nat.cast_one, Real.sqrt_one, one_mul, pow_zero]
    exact RatioLe.refl _
  | n + 1, u, w => by
    have ih := coset_each n (fun i => u i.succ) fun i => w i.succ
    have r : (0 : ℝ) < √2 := by positivity
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have q1 := Real.sq_sqrt (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity)
    have q2 := Real.sq_sqrt (show (0 : ℝ) ≤ (n + 1 + 1 : ℕ) by positivity)
    have c0 : (0 : ℝ) < √(n + 1 + 1 : ℕ) := by positivity
    have v {s : ℝ} (hs : 2 ≤ s) : s / √2 ≤ s * (√(n + 1 : ℕ) / √(n + 1 + 1 : ℕ)) := by
      rw [div_eq_mul_inv, ← Real.sqrt_div (by positivity), ← Real.sqrt_inv]
      gcongr
      rw [le_div_iff₀ (by positivity)]; push_cast; linarith
    have one := le_widened s1 s2 one_pos
    simp only [widened, Nat.cast_one, Real.sqrt_one, one_mul] at one
    have step := coset_conv h1 (div_pos (by linarith) r) (div_pos (by linarith) r) even (a := σ) (b := widened (n + 1) σ)
      (c := widened (n + 1 + 1) σ) (v := (σ.1 * (√(n + 1 : ℕ) / √(n + 1 + 1 : ℕ)), σ.2 * (√(n + 1 : ℕ) / √(n + 1 + 1 : ℕ))))
      one (le_widened s1 s2 n.succ_pos) (le_widened s1 s2 (n + 1).succ_pos) ⟨v s1, v s2⟩
      (by simp only [widened, mul_pow, q1, q2]; push_cast; ring) (by simp only [widened, mul_pow, q1, q2]; push_cast; ring)
      (by simp only [widened]; field_simp) (by simp only [widened]; field_simp)
      (u 0) (∑ i : Fin (n + 1), u i.succ) (w 0) (∑ i : Fin (n + 1), w i.succ)
    rw [Gauss.sum_each_succ, Fin.sum_univ_succ u, Fin.sum_univ_succ w, pow_succ]
    simpa only [one_mul] using ((RatioLe.refl _).conv ih).trans step
/-- Independent draws on cosets sum to a draw on the coset of the summed images, within one factor for each draw. -/
theorem coset_sum {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → RealPair) (w : ι → Common.Vec 6 Fq) :
    RatioLe (.ofReal (smoothFactor η) ^ Fintype.card ι)
      ((indep fun i => given (around σ (u i)) (image A · = w i)).map fun y => ∑ i, y i)
      (given (around (widened (Fintype.card ι) σ) (∑ i, u i)) (image A · = ∑ i, w i)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  have key : ∀ (m : ℕ) (e : ι ≃ Fin m), m = n + 1 → RatioLe (.ofReal (smoothFactor η) ^ m)
      ((each m fun k => given (around σ (u (e.symm k))) (image A · = w (e.symm k))).map fun x => ∑ i, x (e i))
      (given (around (widened m σ) (∑ i, u i)) (image A · = ∑ i, w i)) := by
    rintro _ e rfl
    rw [← e.symm.sum_comp u, ← e.symm.sum_comp w, show (fun x : Fin (n + 1) → Pair => ∑ i, x (e i)) = fun x => ∑ i, x i from
      funext fun x => e.sum_comp x]
    refine (coset_each h1 s1 s2 even n _ _).mono (pow_le_pow_right₀ (ENNReal.one_le_ofReal.2 ?_) n.le_succ)
    rw [smoothFactor, one_le_div (by linarith)]; linarith
  rw [indep, PMF.map_comp]
  exact key _ _ hn
omit h0 h1 s1 s2 even in
/-- A shift by an integer vector moves centre and coset. -/
theorem given_shift {τ : ℝ × ℝ} (t1 : τ.1 ≠ 0) (t2 : τ.2 ≠ 0) (u : RealPair) (w : Common.Vec 6 Fq) (d : Pair) :
    (given (around τ u) (image A · = w)).map (· + d) = given (around τ (u + real d)) (image A · = w + image A d) := by
  have sh (y : Pair) : around τ (u + real d) y = around τ u (y - d) := by
    rw [around, around, Gauss.indep₂_apply, Gauss.indep₂_apply]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i _ => Gauss.gauss_add_int t1 _ _ _)
      (prod_congr rfl fun i _ => Gauss.gauss_add_int t2 _ _ _)
  have e : around τ u = (around τ (u + real d)).map (Equiv.addRight d).symm := by
    ext y; rw [map_equiv_apply, sh, Equiv.symm_symm, Equiv.coe_addRight, add_sub_cancel_right]
  rw [← given_map_equiv (Equiv.addRight d) (around τ (u + real d)), ← e]
  exact congrArg (fun t => (given (around τ u) t).map (· + d)) (funext fun y => by
    simp only [Equiv.coe_addRight]; rw [Common.image_add, add_left_inj])
end JointTest.Proof
