import Common.Tools.Mean
import Rime.Estimates.Proof.GridBase
open Common Common.Gauss
noncomputable section
namespace Rime.Estimates.Grid
open Classical Real
open Finset (univ)
open scoped ENNReal
variable {n i vp : ℕ} {U : Fin n → ℕ}

theorem keep_le_one (x : ℝ) : keep x ≤ 1 := ENNReal.ofReal_le_one.2 (sub_le_self _ (delta_nonneg _))
theorem mean_tsum {α β : Type} (p : PMF α) (F : α → β → ℝ≥0∞) :
    mean p (fun a => ∑' j, F a j) = ∑' j, mean p fun a => F a j := by
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm
theorem peel (V c : Fin n → ℝ) {T : Finset (Fin n)} {k : Fin n} (hk : k ∉ T) {D a b : ℝ} (hD : 0 < D) (ha : 0 < a)
    (haw : 1 / V k + c k ^ 2 / D ≤ 1 / a) (hb : 0 < b) (hbv : b ≤ V k) (x : ℝ) :
    keep a * keep b * mean (each n fun k => gauss √(V k)) (fun z => bell D (x - ∑ m ∈ insert k T, c m * z m)) ≤
      mean (each n fun k => gauss √(V k)) fun z => bell (D + c k ^ 2 * V k) (x - ∑ m ∈ T, c m * z m) := by
  rw [mean_each_update _ k, mean_comm, ← mean_mul]
  refine mean_mono _ fun z _ => le_trans (le_of_eq ?_) (smooth hD ha haw hb hbv (x - ∑ m ∈ T, c m * z m))
  congr 2
  funext w
  rw [Finset.sum_insert hk, Function.update_self,
    Finset.sum_congr rfl fun m hm => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hm hk)]]
  congr 1
  ring
theorem chain (V c : Fin n → ℝ) {a : ℝ} (ha : 0 < a) (hV : ∀ k, 2 * a ≤ V k) (x : ℝ) (T : Finset (Fin n)) :
    ∀ D : ℝ, 0 < D → (∀ k ∈ T, c k ^ 2 * V k ≤ D) →
      keep a ^ (2 * T.card) * mean (each n fun k => gauss √(V k)) (fun z => bell D (x - ∑ m ∈ T, c m * z m)) ≤
        bell (D + ∑ m ∈ T, c m ^ 2 * V m) x := by
  induction T using Finset.induction_on with
  | empty => intro D _ _; simp
  | insert k T hk ih =>
    intro D hD h
    have hk0 : 0 < V k := by linarith [hV k]
    have h1 : c k ^ 2 / D ≤ 1 / V k := by
      rw [div_le_div_iff₀ hD hk0, one_mul]; exact h k (Finset.mem_insert_self _ _)
    have h2 : 2 / V k ≤ 1 / a := by rw [div_le_div_iff₀ hk0 ha, one_mul]; exact hV k
    have h3 : 0 ≤ c k ^ 2 * V k := by positivity
    have one := peel V c hk hD ha (a := a) (b := a) (by rw [show 2 / V k = 1 / V k + 1 / V k by ring] at h2; linarith) ha
      (by linarith [hV k]) x
    rw [Finset.card_insert_of_notMem hk, Finset.sum_insert hk (f := fun m => c m ^ 2 * V m), ← add_assoc, mul_add, pow_add,
      mul_one, sq (keep a), mul_assoc]
    exact (mul_le_mul_right one _).trans
      (ih _ (by linarith) fun m hm => (h m (Finset.mem_insert_of_mem hm)).trans (by linarith))
theorem noises (V : Fin n → ℝ) {lo g t : ℝ} (hlo : 0 < lo) (hV : ∀ k, lo ≤ V k) (hg : 0 < g) (hc : ∀ k, (t / V k) ^ 2 ≤ g)
    (x : ℝ) : keep (lo / (lo + 1)) * keep (lo / 2) ^ (2 * n) *
      mean (each n fun k => gauss √(V k)) (fun z => bell g (x - ∑ m, t / V m * z m)) ≤ bell (g + ∑ m, t ^ 2 / V m) x := by
  have hV0 : ∀ k, 0 < V k := fun k => hlo.trans_le (hV k)
  have e : ∀ m, (t / V m) ^ 2 * V m = t ^ 2 / V m := fun m => by have := hV0 m; field_simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using mul_le_of_le_one_left' (keep_le_one _)
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image univ V ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hT := Finset.insert_erase (Finset.mem_univ k)
  have hn' : 2 * n = 2 * (univ.erase k).card + 1 + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]; omega
  have h1 : 1 / V k + (t / V k) ^ 2 / g ≤ 1 / (lo / (lo + 1)) := by
    rw [one_div_div, add_div, div_self hlo.ne', add_comm 1]
    exact add_le_add (one_div_le_one_div_of_le hlo (hV k)) ((div_le_one hg).2 (hc k))
  have one := peel V (fun m => t / V m) (Finset.notMem_erase k univ) hg (by positivity) h1 (half_pos hlo)
    (by linarith [hV k]) x
  have h0 : 0 ≤ (t / V k) ^ 2 * V k := by have := hV0 k; positivity
  have rest := chain V (fun m => t / V m) (half_pos hlo) (fun m => by linarith [hV m]) x (univ.erase k)
    (g + (t / V k) ^ 2 * V k) (by linarith) fun m _ => by
      have := div_le_div_of_nonneg_left (sq_nonneg t) (hV0 k) (hk m (Finset.mem_univ m))
      rw [e, e]; linarith
  rw [hT] at one
  rw [add_assoc, Finset.add_sum_erase univ (fun m => (t / V m) ^ 2 * V m) (Finset.mem_univ k)] at rest
  simp only [e] at rest
  refine le_trans ?_ (((mul_le_mul_right one _)).trans (by simpa only [e] using rest))
  rw [hn', pow_succ, pow_succ]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left' (keep_le_one (lo / 2)))
  ring
theorem tsum_weight (r : ZMod 64) : tsum (weight i vp U r) = mean ((joint i vp U).map (·.1)) fun y =>
    ∑' j : ℤ, .ofReal (rho √(gap i vp U) (j - r.val / 64 - centre i vp U y)) := by
  unfold mean weight
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left]
theorem step_apply (h : Facts i vp U) (r : ZMod 64) (x : (Fin n → ℤ) × ℤ) :
    step i vp U r x = weight i vp U r x * (tsum (weight i vp U r))⁻¹ := by
  have hs := Real.sqrt_pos.2 h.gap_pos
  have hc : tsum (weight i vp U r) ≠ 0 ∧ tsum (weight i vp U r) ≠ ⊤ := by
    rw [tsum_weight]
    simp only [sub_sub, tsum_rho hs.ne']
    refine ⟨fun h0 => ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (mean_le _ fun y _ => ENNReal.ofReal_le_ofReal (theta_mem hs le_rfl _).2)⟩
    obtain ⟨y, hy⟩ := ((joint i vp U).map (·.1)).support_nonempty
    exact mul_ne_zero hy (ENNReal.ofReal_pos.2 (theta_pos hs _)).ne' (ENNReal.tsum_eq_zero.1 h0 y)
  have e : step i vp U r = PMF.normalize (weight i vp U r) hc.1 hc.2 := dif_pos hc
  rw [e, PMF.normalize_apply]
theorem sum_weight (h : Facts i vp U) (r : ZMod 64) : let v : ℝ := post i vp U; let g : ℝ := gap i vp U; let lo : ℝ := least U
    keep v ^ 2 * keep (g + vp / 256 - v) * keep (lo / (lo + 1)) * keep (lo / 2) ^ (2 * n) * tsum (weight i vp U r) ≤
      .ofReal (√g * √(2 * π)) := by
  intro v g lo
  have hv : 0 < v := h.post_pos
  have hg : 0 < g := h.gap_pos
  have hlo : 0 < lo := zero_lt_one.trans_le h.one_le
  have hP : (0 : ℝ) < vp / 256 := div_pos h.vp_pos (by norm_num)
  have hi : 1 / v = 1 / (vp / 256) + ∑ k, (i ^ 2 / U k : ℝ) := by rw [one_div_div]; exact h.post_inv
  have hS : 0 ≤ ∑ k, (i ^ 2 / U k : ℝ) := Finset.sum_nonneg fun k _ => by positivity
  have e1 : ∑ k, ((i * v) ^ 2 / U k : ℝ) = v ^ 2 * ∑ k, (i ^ 2 / U k : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have e2 (s : ℤ) (z : Fin n → ℤ) : centre i vp U (fun k => z k + i * s) =
      (v * ∑ k, (i ^ 2 / U k : ℝ)) * s + ∑ k, (i * v / U k : ℝ) * z k := by
    rw [centre, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  have e3 : tsum (weight i vp U r) = .ofReal √g * ∑' j : ℤ, mean (gauss √(vp / 256)) fun s =>
      mean (each n fun k => gauss √(U k)) fun z =>
        bell g (j - r.val / 64 - (v * ∑ k, (i ^ 2 / U k : ℝ)) * s - ∑ k, (i * v / U k : ℝ) * z k) := by
    rw [tsum_weight, mean_map, joint, mean_bind', ← mean_tsum, ← mean_mul]
    refine congrArg _ (funext fun s => ?_)
    rw [mean_bind', ← mean_tsum, ← mean_mul]
    refine congrArg _ (funext fun z => ?_)
    rw [mean_pure', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [bell, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_div_cancel₀ _ (Real.sqrt_pos.2 hg).ne', e2, sub_sub _ _ (∑ k, _)]
  have hints := noises (fun k => (U k : ℝ)) hlo h.least_le hg h.le_gap
  rw [e1] at hints
  generalize ∑ k, (i ^ 2 / U k : ℝ) = S at *
  have e4 : v * S * (vp / 256) = vp / 256 - v := by
    have : S = 1 / v - 1 / (vp / 256) := by linarith
    have := h.vp_pos
    rw [‹S = _›]; field_simp
  have hvP : v ≤ vp / 256 := by linarith [mul_nonneg (mul_nonneg hv.le hS) hP.le]
  have hD : 0 < g + v ^ 2 * S := by positivity
  have piece := smooth (v := vp / 256) (c := v * S) hD hv (by
    rw [hi, add_le_add_iff_left, div_le_iff₀ hD]; nlinarith [mul_nonneg hS hg.le]) hv hvP
  have e5 : g + v ^ 2 * S + (v * S) ^ 2 * (vp / 256) = g + vp / 256 - v := by
    linear_combination (v * S + 1) * e4
  rw [e5] at piece
  have last := sum_bell (a := g + vp / 256 - v) (by linarith) le_rfl (r.val / 64)
  rw [e3, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (le_trans (mul_le_mul_right (ENNReal.tsum_le_tsum fun j =>
    le_trans (mul_le_mul_right (mean_mono _ fun s _ => hints _) _) (piece _)) _) last) _)
  simp only [mean_mul, ENNReal.tsum_mul_left]
  ring
end Rime.Estimates.Grid
