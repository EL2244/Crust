import Rime.Proof.Figures.Smooth
import Rime.Proof.Figures.SplitCore
import Rime.Proof.Lemmas.Gaussian.HintSplitFlag
open Common Rime.Lemmas Rime.Lemmas.GaussianHints
noncomputable section
namespace Rime.Constants
open Classical Finset Shared.Games Real
open scoped ENNReal
open Rime.Lemmas.Ring (Ix Vq Abar blk)
open Rime.Lemmas.GaussianHints (aT dBar yOf gP mP)
open Rime.Lemmas.Hybrids (wP DG nsq rho SR)
variable {s : Shape} {D : ℕ} {d0 : ℝ}

theorem Shape.Ok.V0 (h : s.Ok D d0) : 0 < s.V := lt_of_lt_of_le (by norm_num) h.V
theorem Shape.Ok.Z0 (h : s.Ok D d0) : (0 : ℝ) < s.Z := by
  have := h.D0; have := h.V0; rw [h.Z]; positivity
theorem Shape.Ok.M1 (h : s.Ok D d0) : 1 < s.M := one_lt_exp_iff.2 (div_pos (by exact_mod_cast h.L) h.Z0)
theorem Shape.Ok.omega (h : s.Ok D d0) : 0 < s.ω ∧ s.ω < 1 := by
  have v : (2 : ℝ) * 1183 ^ 2 ≤ s.V := by exact_mod_cast h.V
  have : 1183 < √(s.V : ℝ) := lt_sqrt_of_sq_lt (by linarith)
  exact ⟨div_pos (by norm_num) (by linarith), (div_lt_one (by linarith)).2 this⟩
theorem Shape.Ok.bmax0 (h : s.Ok D d0) : 0 < s.bmax := sqrt_pos.2 (div_pos (by linarith [h.XE]) h.Z0)
theorem Shape.Ok.norm (h : s.Ok D d0) (c : Challenge) (N : Pair) : √(nsq (sig s.V) (shiftOf D c N)) = s.b (energy c N) := by
  rw [nsq_shift h.D0 h.V0, Shape.b, h.Z]
theorem sig_pos {V : ℕ} (h : 0 < V) (i) : 0 < sig V i :=
  Ring.blk_pos (width_pos one_pos h).1 (width_pos one_pos h).2 i
theorem aT_eq (h : s.Ok D d0) (c : Challenge) (N x : Pair) : aT (sig s.V) (shiftOf D c N) s.M (ix x) =
    exp (-((2 * D * cross c N x + energy c N + s.L : ℤ) : ℝ) / s.Z) := by
  have e : nsq (sig s.V) (fun i => ((ix x i : ℤ) : ℝ) + shiftOf D c N i) = nsq (sig s.V) (fun i => ((ix x i : ℤ) : ℝ)) +
      2 * ∑ i, ((ix x i : ℤ) : ℝ) * shiftOf D c N i / sig s.V i ^ 2 + nsq (sig s.V) (shiftOf D c N) := by
    simp only [nsq, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [aT, rho, rho, Shape.M, ← exp_add, ← exp_sub, e, inner_shift h.D0 h.V0, nsq_shift h.D0 h.V0, ← h.Z]
  congr 1; push_cast; ring
theorem weight_zero (V : ℕ) (x : Pair) :
    weight √((1 : ℕ) * (32 * V) : ℝ) √((1 : ℕ) * V : ℝ) 0 x = rho (sig V) fun i => ((ix x i : ℤ) : ℝ) := by
  simp only [weight, ix_zero, Pi.zero_apply, sub_zero]
theorem weight_centre (V D : ℕ) (c : Challenge) (N x : Pair) : weight √((1 : ℕ) * (32 * V) : ℝ) √((1 : ℕ) * V : ℝ) (centre D c N) x =
    rho (sig V) fun i => ((ix x i : ℤ) : ℝ) + shiftOf D c N i := by simp only [weight, shiftOf, sub_eq_add_neg]
theorem wP_comp {α β : Type} [Inhabited α] [Inhabited β] (e : α ≃ β) {g : β → ℝ≥0∞} (h0 : ∑' z, g z ≠ 0)
    (h1 : ∑' z, g z ≠ ∞) : (wP fun x => g (e x)).map e = wP g := by
  ext z
  rw [map_equiv_apply, wP_apply h0 h1, wP_apply (by rwa [e.tsum_eq]) (by rwa [e.tsum_eq]), e.tsum_eq, e.apply_symm_apply]

attribute [local instance 2000] Classical.propDecidable in
theorem laws {β : Type} (A : Mat) {V : ℕ} (hV : 0 < V) (D : ℕ) (c : Challenge) (N : Pair) (k : Pair → PMF β) (y : β) (w : Vec 6 Fq) :
    let W : ((Ix 6 5 → ℤ) → ℝ) → (Ix 6 5 → ℤ) → ℝ≥0∞ := fun f z => if abar A z = vq w then ENNReal.ofReal (f z) else 0
    let ac := fun z => (k (ix.symm z) y).toReal
    let P := W fun z => rho (sig V) (fun i => z i) * ac z
    (onCoset A (wide 1 V 0) w).bind k y = (∑' z, P z) * (∑' z, W (fun z => rho (sig V) fun i => z i) z)⁻¹ ∧
    (∑' z, P z ≠ 0 → (onCoset A (wide 1 V 0) w).bind k y ≠ 0 ∧
      ∀ a, moment a (after (onCoset A (wide 1 V 0) w) k (· = y)) (onCoset A (wide 1 V (centre D c N)) w) =
        SR a (wP P) (wP (W fun z => rho (sig V) fun i => z i + shiftOf D c N i))) := by
  intro W ac P
  obtain ⟨p₁, p₂⟩ := width_pos (h := 1) one_pos hV
  obtain ⟨e, h0, h1⟩ := onCoset_eq p₁ p₂ A 0 w
  obtain ⟨e', h0', h1'⟩ := onCoset_eq p₁ p₂ A (centre D c N) w
  simp only [weight_zero, weight_centre, image_eq_iff] at e h0 h1 e' h0' h1'
  have t0 := ix.tsum_eq (W fun z => rho (sig V) fun i => z i)
  have t1 := ix.tsum_eq (W fun z => rho (sig V) fun i => z i + shiftOf D c N i)
  have pw : ∀ x, onCoset A (wide 1 V 0) w x * k x y = (∑' z, W (fun z => rho (sig V) fun i => z i) z)⁻¹ * P (ix x) := fun x => by
    rw [wide, e, wP_apply h0 h1, mul_right_comm, mul_comm, ← t0]
    refine congrArg _ ?_
    simp only [P, W, ac, Equiv.symm_apply_apply]
    split_ifs
    · rw [ENNReal.ofReal_mul (p := rho _ _) (exp_pos _).le, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    · exact zero_mul _
  have b : (onCoset A (wide 1 V 0) w).bind k y = (∑' z, P z) * (∑' z, W (fun z => rho (sig V) fun i => z i) z)⁻¹ := by
    rw [PMF.bind_apply, tsum_congr pw, ENNReal.tsum_mul_left, ix.tsum_eq, mul_comm]
  refine ⟨b, fun hP => ?_⟩
  have n : (onCoset A (wide 1 V 0) w).bind k y ≠ 0 := by
    rw [b]; exact mul_ne_zero hP (ENNReal.inv_ne_zero.2 (by rw [← t0]; exact h1))
  obtain ⟨u, u0, u1⟩ := eq_wP (f := fun x => P (ix x)) fun x => (after_apply n x).trans (by rw [pw, ← mul_assoc])
  rw [ix.tsum_eq] at u0 u1
  refine ⟨n, fun a => ?_⟩
  rw [← moment_map_equiv a ix, u, wide, e', wP_comp ix u0 u1]
  exact congrArg _ (wP_comp ix (t1 ▸ h0') (t1 ▸ h1'))

theorem under_real {c : Challenge} {N : Pair} {k : Pair → ℝ≥0∞} (h : s.Ok D d0) (u : Under s D d0 c N k) (z : Ix 6 5 → ℤ) :
    let t := aT (sig s.V) (shiftOf D c N) s.M z
    0 ≤ (k (ix.symm z)).toReal ∧ min 1 t - d0 ≤ (k (ix.symm z)).toReal ∧ (k (ix.symm z)).toReal ≤ min 1 t := by
  obtain ⟨x, rfl⟩ := ix.surjective z
  intro t
  obtain ⟨l, r⟩ := u x
  simp only [t, aT_eq h, Equiv.symm_apply_apply]
  exact ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top r)).1 l,
    ENNReal.toReal_le_of_le_ofReal (le_min zero_le_one (exp_pos _).le) r⟩

theorem split : Split := by
  intro A s D d0 a c N k w hA h ha hb u one
  have L := laws A h.V0 D c N k true w
  have pt := splitPt (sig s.V) (shiftOf D c N) s.M a d0 (fun z => (k (ix.symm z) true).toReal) (sig_pos h.V0) h.M1
    ha h.d fun z => ⟨(under_real h u z).1, (under_real h u z).2.1, (under_real h u z).2.2, fun g => by
      obtain ⟨x, rfl⟩ := ix.surjective z
      rw [aT_eq h, one_le_exp_iff, le_div_iff₀ h.Z0, zero_mul, neg_nonneg] at g
      rw [Equiv.symm_apply_apply, one x (by exact_mod_cast g), ENNReal.toReal_one]⟩
  have C := fun b (b0 : 0 < b) (l : s.b (energy c N) ≤ b) (r : b ≤ s.bmax) => splitCore (θ := 0) (abar A) (sig s.V)
    (shiftOf D c N) _ (vq w) (Ring.Abar_surjective _) (sig_pos h.V0) h.omega.1 h.omega.2 eps_nonneg eps_le_third h.M1 ha h.d b0
    ((h.norm c N).trans_le l) le_rfl (good_omega hA s h.V0) (h.dbar b b0 r) le_rfl fun x => by simpa using pt x
  obtain ⟨⟨r1, r2⟩, n, -⟩ := C _ h.bmax0 hb le_rfl
  rw [← L.1] at r1 r2
  have M0 : 0 < s.M := by linarith [h.M1]
  have top := PMF.apply_ne_top ((onCoset A (wide 1 s.V 0) w).bind k) true
  refine ⟨splitFlag (ENNReal.ofReal_toReal top).symm ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one ((PMF.coe_le_one _ _).trans_eq ENNReal.ofReal_one.symm)) h.M1 ha r1, (L.2 n).1,
    ?_, fun b b0 l r => ?_⟩
  · rw [← ENNReal.ofReal_toReal top]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ M0, mul_comm]; exact r2)
  · rw [(L.2 n).2]
    refine (C b b0 l r).2.2.trans_eq (congrArg (1 + ENNReal.ofReal ·) ?_)
    unfold GaussianHints.fR; ring

theorem split' : Split' := by
  intro A s d0 a c N β k y w hA h ha hb u
  have L := laws A h.V0 1 c N k y w
  have d := h.d
  have C := fun b (b0 : 0 < b) (l : s.b (energy c N) ≤ b) (r : b ≤ s.bmax) => splitCore (θ := a ^ 2 * d0) (abar A) (sig s.V)
    (shiftOf 1 c N) _ (vq w) (Ring.Abar_surjective _) (sig_pos h.V0) h.omega.1 h.omega.2 eps_nonneg eps_le_third h.M1 ha h.d b0
    ((h.norm c N).trans_le l) r (good_omega hA s h.V0) (h.dbar _ h.bmax0 le_rfl) (by positivity)
    (point (sig s.V) (shiftOf 1 c N) s.M a d0 _ (sig_pos h.V0) h.M1 ha h.d (under_real h u))
  obtain ⟨⟨r1, -⟩, n, -⟩ := C _ h.bmax0 hb le_rfl
  rw [← L.1] at r1
  refine ⟨r1, fun b b0 l r => ?_⟩
  rw [(L.2 n).2]
  refine (C b b0 l r).2.2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have M0 : 0 < s.M := by linarith [h.M1]
  have e1 : 1 ≤ ec := Renyi.Resp.one_le_e1 eps_nonneg (eps_le_third.trans_lt (by norm_num))
  rw [mul_assoc (exp _), mul_assoc (exp _), ← ec_is_e1]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have e : ec * s.M * (gP s.ω a s.M b + a ^ 2 * d0 * (mP s.ω s.M s.bmax + d0 * (s.M * exp (s.bmax ^ 2) / 2 + 1 / s.M))) =
      ec * s.M * gP s.ω a s.M b + a ^ 2 * d0 * (ec * s.M * mP s.ω s.M s.bmax) + a ^ 2 * d0 * d0 * ec +
        a ^ 2 * d0 ^ 2 / 2 * (s.M ^ 2 * (exp (s.bmax ^ 2) * ec)) := by field_simp; ring
  have : a ^ 2 * d0 * d0 * 1 ≤ a ^ 2 * d0 * d0 * ec := mul_le_mul_of_nonneg_left e1 (by positivity)
  rw [e]; linarith
end Rime.Constants
