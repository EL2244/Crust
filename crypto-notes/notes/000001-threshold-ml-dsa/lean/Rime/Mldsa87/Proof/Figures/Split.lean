import Rime.Mldsa87.Proof.Figures.Bridge
import Rime.Proof.Figures.Split
open Common Rime.Constants Rime.Lemmas Rime.Lemmas.GaussianHints
noncomputable section
namespace Rime.Mldsa87.Constants
open Classical Finset Shared.Games Real
open scoped ENNReal
open Rime.Lemmas.Ring (Ix Vq Abar blk)
open Rime.Lemmas.GaussianHints (aT dBar yOf gP mP)
open Rime.Lemmas.Hybrids (wP DG nsq rho SR)
open Rime.Lemmas.Renyi.Resp (e1)
open Rime.Constants (wP_apply eq_wP after_apply moment_map_equiv wP_comp splitCore)
variable {V D Z L : ℕ} {d : ℝ}

def Under (Z D L : ℕ) (d : ℝ) (c : Challenge) (N : Pair) (k : Pair → ℝ≥0∞) : Prop := ∀ x,
  let e := min 1 (exp (-((2 * D * cross c N x + energy c N + L : ℤ) : ℝ) / Z)); .ofReal (e - d) ≤ k x ∧ k x ≤ .ofReal e
theorem sig_pos (h : 0 < V) (i) : 0 < sig V i := Ring.blk_pos (width_pos one_pos h).1 (width_pos one_pos h).2 i
theorem aT_eq (hD : 0 < D) (hV : 0 < V) (hZ : Z = 64 * D ^ 2 * V) (c : Challenge) (N x : Pair) :
    aT (sig V) (shiftOf D c N) (exp (L / Z)) (ix x) = exp (-((2 * D * cross c N x + energy c N + L : ℤ) : ℝ) / Z) := by
  have e : nsq (sig V) (fun i => ((ix x i : ℤ) : ℝ) + shiftOf D c N i) = nsq (sig V) (fun i => ((ix x i : ℤ) : ℝ)) +
      2 * ∑ i, ((ix x i : ℤ) : ℝ) * shiftOf D c N i / sig V i ^ 2 + nsq (sig V) (shiftOf D c N) := by
    simp only [nsq, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [aT, rho, rho, ← exp_add, ← exp_sub, e, inner_shift hD hV, nsq_shift hD hV, ← hZ]
  congr 1; push_cast; ring
theorem weight_zero (V : ℕ) (x : Pair) :
    weight √((1 : ℕ) * (32 * V) : ℝ) √((1 : ℕ) * V : ℝ) 0 x = rho (sig V) fun i => ((ix x i : ℤ) : ℝ) := by
  simp only [weight, ix_zero, Pi.zero_apply, sub_zero]
theorem weight_centre (V D : ℕ) (c : Challenge) (N x : Pair) : weight √((1 : ℕ) * (32 * V) : ℝ) √((1 : ℕ) * V : ℝ) (centre D c N) x =
    rho (sig V) fun i => ((ix x i : ℤ) : ℝ) + shiftOf D c N i := by simp only [weight, shiftOf, sub_eq_add_neg]
attribute [local instance 2000] Classical.propDecidable in
theorem laws {β : Type} (A : Mat) {V : ℕ} (hV : 0 < V) (D : ℕ) (c : Challenge) (N : Pair) (k : Pair → PMF β) (y : β) (w : Vec 8 Fq) :
    let W : ((Ix 8 7 → ℤ) → ℝ) → (Ix 8 7 → ℤ) → ℝ≥0∞ := fun f z => if abar A z = vq w then ENNReal.ofReal (f z) else 0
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

theorem under_real (hD : 0 < D) (hV : 0 < V) (hZ : Z = 64 * D ^ 2 * V) {c : Challenge} {N : Pair} {k : Pair → ℝ≥0∞}
    (u : Under Z D L d c N k) (z : Ix 8 7 → ℤ) : let t := aT (sig V) (shiftOf D c N) (exp (L / Z)) z
    0 ≤ (k (ix.symm z)).toReal ∧ min 1 t - d ≤ (k (ix.symm z)).toReal ∧ (k (ix.symm z)).toReal ≤ min 1 t := by
  obtain ⟨x, rfl⟩ := ix.surjective z
  intro t
  obtain ⟨l, r⟩ := u x
  simp only [t, aT_eq hD hV hZ, Equiv.symm_apply_apply]
  exact ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top r)).1 l,
    ENNReal.toReal_le_of_le_ofReal (le_min zero_le_one (exp_pos _).le) r⟩

theorem split {A : Mat} {a b : ℝ} {c : Challenge} {N : Pair} (k : Pair → PMF Bool) (w : Vec 8 Fq) (hA : Good A) (hD : 0 < D)
    (hV : 941 ^ 2 < V) (hZ : Z = 64 * D ^ 2 * V) (hL : 0 < L) (hd : 0 ≤ d) (ha : 2 ≤ a) (b0 : 0 < b)
    (hb : √(2 * (energy c N : ℝ) / Z) ≤ b) (hbar : dBar (2 ^ (-110 : ℤ)) (941 / √V) (exp (L / Z)) d b ≤ 1 / 2)
    (u : Under Z D L d c N (k · true)) (one : ∀ x, 2 * D * cross c N x + energy c N + L ≤ 0 → k x true = 1) :
    let x := onCoset A (wide 1 V 0) w; let ε : ℝ := 2 ^ (-110 : ℤ); let M := exp (L / Z)
    moment a (x.bind k) (coin (1 / M)) ≤ 1 + .ofReal (GaussianHints.fF ε (941 / √V) a M d b) ∧ x.bind k true ≠ 0 ∧
    x.bind k true ≤ .ofReal (e1 ε / M) ∧ moment a (after x k (· = true)) (onCoset A (wide 1 V (centre D c N)) w) ≤
      1 + .ofReal (GaussianHints.fR ε (941 / √V) a M d b) := by
  intro x ε M
  have V0 : 0 < V := lt_trans (by norm_num) hV
  have Z0 : (0 : ℝ) < Z := by rw [hZ]; positivity
  have M1 : 1 < M := one_lt_exp_iff.2 (div_pos (by exact_mod_cast hL) Z0)
  have r : 941 < √(V : ℝ) := lt_sqrt_of_sq_lt (by exact_mod_cast hV)
  have Lw := laws A V0 D c N k true w
  have pt := splitPt (sig V) (shiftOf D c N) M a d (fun z => (k (ix.symm z) true).toReal) (sig_pos V0) M1
    ha hd fun z => ⟨(under_real hD V0 hZ u z).1, (under_real hD V0 hZ u z).2.1, (under_real hD V0 hZ u z).2.2, fun g => by
      obtain ⟨x, rfl⟩ := ix.surjective z
      rw [aT_eq hD V0 hZ, one_le_exp_iff, le_div_iff₀ Z0, zero_mul, neg_nonneg] at g
      rw [Equiv.symm_apply_apply, one x (by exact_mod_cast g), ENNReal.toReal_one]⟩
  obtain ⟨⟨r1, r2⟩, n, r3⟩ := splitCore (θ := 0) (abar A) (sig V) (shiftOf D c N) _ (vq w) (Ring.Abar_surjective _)
    (sig_pos V0) (div_pos (by norm_num) (by linarith)) ((div_lt_one (by linarith)).2 r) eps_nonneg eps_le_third
    M1 ha hd b0 (by rwa [nsq_shift hD V0, ← hZ]) le_rfl (good_omega hA V0) hbar le_rfl fun x => by simpa using pt x
  rw [← Lw.1] at r1 r2
  have M0 : 0 < M := by linarith
  have top := PMF.apply_ne_top (x.bind k) true
  refine ⟨splitFlag (ENNReal.ofReal_toReal top).symm ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one ((PMF.coe_le_one _ _).trans_eq ENNReal.ofReal_one.symm)) M1 ha r1, (Lw.2 n).1,
    ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal top]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ M0, mul_comm]; exact r2)
  · rw [(Lw.2 n).2]
    refine r3.trans_eq (congrArg (1 + ENNReal.ofReal ·) ?_)
    rw [show eps = ε from rfl]; unfold GaussianHints.fR; ring
end Rime.Mldsa87.Constants
