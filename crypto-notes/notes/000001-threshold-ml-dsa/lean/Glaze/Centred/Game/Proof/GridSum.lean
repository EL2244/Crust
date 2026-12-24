import Glaze.Centred.Game.Proof.Keys
import Rime.Estimates.Proof.GridOne
-- A copy of `Glaze.Game.Proof.GridSum` for lists of rows, files and three widths.
/-! # Sums of Gaussian weights around a centre that is itself a sum of discrete Gaussians, in both directions -/
noncomputable section
namespace Glaze.Game.Grid
open Common hiding Vec
open Common.Gauss Classical Real Function
open Rime.Estimates.Grid (keep bell join keep_le_one rho_sqrt keep_theta_le keep_le_theta tsum_rho mean_tsum)
open Finset (univ)
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {k k' x y z : ℝ≥0∞}

/-- Each of `x` and `y` is at least `k` times the other. -/
def Near (k x y : ℝ≥0∞) : Prop := k * x ≤ y ∧ k * y ≤ x
theorem Near.trans (h : Near k x y) (h' : Near k' y z) : Near (k * k') x z :=
  ⟨by rw [mul_comm k, mul_assoc]; exact (mul_le_mul_right h.1 _).trans h'.1,
    by rw [mul_assoc]; exact (mul_le_mul_right h'.2 _).trans h.2⟩
theorem Near.mono (h : Near k x y) (l : k' ≤ k) : Near k' x y :=
  ⟨(mul_le_mul_left l _).trans h.1, (mul_le_mul_left l _).trans h.2⟩
theorem Near.mul (h : Near k x y) (c : ℝ≥0∞) : Near k (c * x) (c * y) :=
  ⟨by rw [mul_left_comm]; exact mul_le_mul_right h.1 _, by rw [mul_left_comm]; exact mul_le_mul_right h.2 _⟩
theorem Near.tsum {f g : α → ℝ≥0∞} (h : ∀ a, Near k (f a) (g a)) : Near k (∑' a, f a) (∑' a, g a) :=
  ⟨by rw [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_le_tsum fun a => (h a).1,
    by rw [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_le_tsum fun a => (h a).2⟩
theorem Near.mean (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a, Near k (f a) (g a)) : Near k (mean p f) (mean p g) :=
  .tsum fun a => (h a).mul _
theorem keep_mono {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : keep a ≤ keep b :=
  ENNReal.ofReal_le_ofReal (sub_le_sub_left (delta_antitone (sqrt_pos.2 ha) (sqrt_le_sqrt h)) _)

/-- The sum of the normal density of variance `v` over the integers, shifted by `u`. -/
def flat (v u : ℝ) : ℝ≥0∞ := .ofReal (theta √v u / (√v * √(2 * π)))
theorem flat_near {a v : ℝ} (ha : 0 < a) (h : a ≤ v) (u : ℝ) : Near (keep a) (flat v u) 1 := by
  have hv : 0 < √v * √(2 * π) := by have := ha.trans_le h; positivity
  have h0 := (ENNReal.ofReal_pos.2 hv).ne'
  rw [flat, ENNReal.ofReal_div_of_pos hv]
  refine ⟨?_, ?_⟩
  · rw [← mul_div_assoc]; exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact keep_theta_le ha h u)
  · rw [mul_one, ENNReal.le_div_iff_mul_le (.inl h0) (.inl ENNReal.ofReal_ne_top)]; exact keep_le_theta ha h u
theorem sum_bell {D : ℝ} (hD : 0 < D) (x : ℝ) : ∑' j : ℤ, bell D (j - x) = .ofReal √(2 * π) * flat D x := by
  have hs := sqrt_pos.2 hD
  simp only [bell, div_eq_mul_inv, ENNReal.ofReal_mul (rho_pos _ _).le, ENNReal.tsum_mul_right, tsum_rho hs.ne']
  rw [← ENNReal.ofReal_mul (theta_pos hs x).le, flat, ← ENNReal.ofReal_mul (sqrt_nonneg _)]
  congr 1; field_simp
theorem smooth {v D a b c : ℝ} (hD : 0 < D) (ha : 0 < a) (haw : 1 / v + c ^ 2 / D ≤ 1 / a) (hb : 0 < b) (hbv : b ≤ v) (x : ℝ) :
    Near (keep a * keep b) (mean (gauss √v) fun z => bell D (x - c * z)) (bell (D + c ^ 2 * v) x) := by
  have hv : 0 < v := hb.trans_le hbv
  have hE : 0 < D + c ^ 2 * v := by positivity
  have hW : 0 < v * D / (D + c ^ 2 * v) := by positivity
  have haW : a ≤ v * D / (D + c ^ 2 * v) := by
    rw [show 1 / v + c ^ 2 / D = 1 / (v * D / (D + c ^ 2 * v)) by field_simp] at haw
    exact (one_div_le_one_div hW ha).1 haw
  have hθ := theta_pos (sqrt_pos.2 hv) 0
  have hsv := sqrt_pos.2 hv
  have hsD := sqrt_pos.2 hD
  have hsE := sqrt_pos.2 hE
  have hR := rho_pos √(D + c ^ 2 * v) x
  have e (z : ℤ) : gauss √v 0 z * bell D (x - c * z) = .ofReal (rho √(D + c ^ 2 * v) x / (theta √v 0 * √D)) *
      .ofReal (rho √(v * D / (D + c ^ 2 * v)) (z - c * v * x / (D + c ^ 2 * v))) := by
    rw [gauss_apply hsv.ne', bell, ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) hθ).le,
      ← ENNReal.ofReal_mul (by positivity), sub_zero, div_mul_div_comm, join hv hD c x z]
    congr 1; ring
  have hm : flat v 0 * mean (gauss √v) (fun z => bell D (x - c * z)) =
      flat (v * D / (D + c ^ 2 * v)) (c * v * x / (D + c ^ 2 * v)) * bell (D + c ^ 2 * v) x := by
    have := theta_pos (sqrt_pos.2 hW) (c * v * x / (D + c ^ 2 * v))
    simp only [mean, e]
    rw [ENNReal.tsum_mul_left, tsum_rho (sqrt_pos.2 hW).ne', flat, flat, bell, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    generalize theta √(v * D / (D + c ^ 2 * v)) _ = t
    rw [sqrt_div' _ hE.le, sqrt_mul hv.le]
    field_simp
  have h1 := flat_near ha haW (c * v * x / (D + c ^ 2 * v))
  have h2 := flat_near hb hbv 0
  simp only [Near, mul_one] at h1 h2
  refine ⟨?_, ?_⟩
  · calc _ ≤ keep a * (flat v 0 * _) := by rw [mul_assoc]; gcongr; exact h2.2
      _ ≤ _ := by rw [hm, ← mul_assoc]; exact mul_le_of_le_one_left' h1.1
  · calc _ ≤ keep b * (flat _ _ * _) := by rw [mul_comm (keep a), mul_assoc]; gcongr; exact h1.2
      _ ≤ _ := by rw [← hm, ← mul_assoc]; exact mul_le_of_le_one_left' h2.1

variable (V c : ι → ℝ)
theorem peel {T : Finset ι} {k : ι} (hk : k ∉ T) {D a : ℝ} (hD : 0 < D) (ha : 0 < a) (haw : 1 / V k + c k ^ 2 / D ≤ 1 / a)
    (hV : 2 ≤ V k) (x : ℝ) : Near (keep a * keep 2)
      (mean (indep fun k => gauss √(V k)) fun z => bell D (x - ∑ m ∈ insert k T, c m * z m))
      (mean (indep fun k => gauss √(V k)) fun z => bell (D + c k ^ 2 * V k) (x - ∑ m ∈ T, c m * z m)) := by
  conv => enter [2]; rw [indep_update _ k, mean_bind]
  refine .mean _ fun z => ?_
  rw [mean_map]
  convert smooth hD ha haw two_pos hV (x - ∑ m ∈ T, c m * z m) using 4 with w
  rw [Finset.sum_insert hk, update_self, Finset.sum_congr rfl fun m hm => by rw [update_of_ne (ne_of_mem_of_not_mem hm hk)]]
  ring
theorem chain (hV : ∀ k, 4 ≤ V k) (x : ℝ) (T : Finset ι) : ∀ D : ℝ, 0 < D → (∀ k ∈ T, c k ^ 2 * V k ≤ D) →
    Near (keep 2 ^ (2 * T.card)) (mean (indep fun k => gauss √(V k)) fun z => bell D (x - ∑ m ∈ T, c m * z m))
      (bell (D + ∑ m ∈ T, c m ^ 2 * V m) x) := by
  induction T using Finset.induction_on with
  | empty => intro D _ _; simp [Near]
  | insert k T hk ih =>
    intro D hD h
    have hk0 : 0 < V k := by linarith [hV k]
    have h1 : c k ^ 2 / D ≤ 1 / V k := by rw [div_le_div_iff₀ hD hk0, one_mul]; exact h k (Finset.mem_insert_self _ _)
    have h2 : 1 / V k ≤ 1 / 4 := one_div_le_one_div_of_le four_pos (hV k)
    have h3 : 0 ≤ c k ^ 2 * V k := by positivity
    rw [Finset.card_insert_of_notMem hk, Finset.sum_insert hk (f := fun m => c m ^ 2 * V m), ← add_assoc, mul_add, pow_add,
      mul_one, sq (keep 2), mul_comm (_ ^ _)]
    exact (peel V c hk hD two_pos (by linarith) (by linarith [hV k]) x).trans
      (ih _ (by linarith) fun m hm => (h m (Finset.mem_insert_of_mem hm)).trans (by linarith))
/-- All noises are summed out, the narrowest first. -/
theorem noises {g t a : ℝ} (hV : ∀ k, 4 ≤ V k) (hg : 0 < g) (ha : 0 < a) (hc : ∀ k, 1 / V k + (t / V k) ^ 2 / g ≤ 1 / a) (x : ℝ) :
    Near (keep a * keep 2 ^ (2 * Fintype.card ι)) (mean (indep fun k => gauss √(V k)) fun z => bell g (x - ∑ m, t / V m * z m))
      (bell (g + ∑ m, t ^ 2 / V m) x) := by
  have hV0 (k) : 0 < V k := by linarith [hV k]
  have e (m) : (t / V m) ^ 2 * V m = t ^ 2 / V m := by have := hV0 m; field_simp
  rcases isEmpty_or_nonempty ι with h | h
  · simpa [Near] using mul_le_of_le_one_left' (keep_le_one _)
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image univ V Finset.univ_nonempty
  have hn : 2 * Fintype.card ι = 2 * (univ.erase k).card + 1 + 1 := by
    have := Fintype.card_pos (α := ι)
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]; omega
  have one := peel V (fun m => t / V m) (Finset.notMem_erase k univ) hg ha (hc k) (by linarith [hV k]) x
  have h0 : 0 ≤ (t / V k) ^ 2 * V k := by have := hV0 k; positivity
  have rest := chain V (fun m => t / V m) hV x (univ.erase k) (g + (t / V k) ^ 2 * V k) (by linarith) fun m _ => by
    have := div_le_div_of_nonneg_left (sq_nonneg t) (hV0 k) (hk m (Finset.mem_univ m))
    rw [e, e]; linarith
  rw [Finset.insert_erase (Finset.mem_univ k)] at one
  rw [add_assoc, Finset.add_sum_erase univ (fun m => (t / V m) ^ 2 * V m) (Finset.mem_univ k)] at rest
  have all := one.trans rest
  simp only [e] at all
  refine all.mono ?_
  rw [hn, pow_succ, pow_succ, ← mul_assoc]
  exact (mul_le_of_le_one_right' (keep_le_one 2)).trans_eq (by ring)

end Glaze.Game.Grid
