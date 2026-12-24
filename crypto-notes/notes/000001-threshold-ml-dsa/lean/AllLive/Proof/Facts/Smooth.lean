import AllLive.Proof.Plan.Facts
import Rime.Proof.Figures.Smooth
import Rime.Proof.Figures.Samp
/-! # Smoothing: most matrices are good, and a good one makes images nearly uniform

Rime's figures prove both at the same widths over another indexing of coefficients. The smoothing sum depends only on
the kernel of the map, so it does not change. -/
noncomputable section
namespace AllLive.Proof
open Classical Common Real
open scoped ENNReal

/-- Rime's order of coefficients. -/
def reorder : Rime.Lemmas.Ring.Ix 6 5 ≃ Ix := Equiv.sumCongr finProdFinEquiv finProdFinEquiv

theorem smoothing_eq {ι ι' G G' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι'] [AddCommGroup G] [AddCommGroup G']
    [Fintype G'] (e : ι' ≃ ι) (Ab : (ι → ℤ) →+ G) (Ab' : (ι' → ℤ) →+ G') (h : ∀ z, Ab' (z ∘ e) = 0 ↔ Ab z = 0)
    (s : ι → ℝ) : MomentMatching.smoothing Ab s = Rime.Lemmas.Hints.eps Ab' (s ∘ e) := by
  have mem : ∀ ξ : ι → ℝ, ξ ∈ MomentMatching.dualLat Ab ↔ ξ ∘ e ∈ Rime.Lemmas.Hints.dualLat Ab' := by
    intro ξ
    constructor
    · intro hξ x hx
      obtain ⟨n, hn⟩ := hξ (x ∘ e.symm) ((h _).1 (by simpa [Function.comp_def] using hx))
      refine ⟨n, ?_⟩
      rw [← hn]
      exact Fintype.sum_equiv e _ _ fun i => by simp
    · intro hξ z hz
      obtain ⟨n, hn⟩ := hξ (z ∘ e) ((h z).2 hz)
      refine ⟨n, ?_⟩
      rw [← hn]
      exact (Fintype.sum_equiv e _ _ fun i => by simp).symm
  let F : {ξ : ι → ℝ // ξ ∈ MomentMatching.dualLat Ab ∧ ξ ≠ 0} ≃
      {ξ : ι' → ℝ // ξ ∈ Rime.Lemmas.Hints.dualLat Ab' ∧ ξ ≠ 0} :=
    { toFun := fun ξ => ⟨ξ.1 ∘ e, (mem _).1 ξ.2.1, fun h0 => ξ.2.2 (funext fun i => by
        simpa using congrFun h0 (e.symm i))⟩
      invFun := fun ξ => ⟨ξ.1 ∘ e.symm, (mem _).2 (by simpa [Function.comp_def] using ξ.2.1), fun h0 => ξ.2.2 (funext fun i => by
        simpa using congrFun h0 (e i))⟩
      left_inv := fun ξ => Subtype.ext (funext fun i => by simp)
      right_inv := fun ξ => Subtype.ext (funext fun i => by simp) }
  unfold MomentMatching.smoothing Rime.Lemmas.Hints.eps
  rw [← F.symm.tsum_eq]
  refine tsum_congr fun ξ => ?_
  unfold Rime.Lemmas.Hints.ghat
  congr 3
  exact (Fintype.sum_equiv e _ _ fun i => by simp [F]).symm

theorem stacked_reorder (A : Mat) (z : Ix → ℤ) : Rime.Constants.abar A (z ∘ reorder) = Rime.Constants.vq (stacked A z) := by
  have : z ∘ reorder = Rime.Constants.ix ((fun j => z (.inl j), fun j => z (.inr j)) : Pair) := by
    funext i; cases i <;> rfl
  rw [this, ← Rime.Constants.vq_image]; rfl

theorem good_iff (A : Mat) : Good A ↔ Rime.Constants.Good A := by
  unfold Good Rime.Constants.Good MomentMatching.Good Rime.Lemmas.GaussianHints.Good
  rw [smoothing_eq reorder (stacked A) (Rime.Constants.abar A) (fun z => by rw [stacked_reorder]; exact AddEquiv.map_eq_zero_iff _)]
  have e1 : (Sum.elim (fun _ => √32 * 1183) fun _ => 1183 : Ix → ℝ) ∘ reorder = Rime.Lemmas.Ring.blk 6 5 (√32 * 1183) 1183 := by
    funext i; cases i <;> rfl
  have e2 : εs = (2 : ℝ) ^ (-110 : ℤ) := by unfold εs; norm_num
  rw [e1, e2]

theorem fewBad : FewBad := by
  have h := Rime.Constants.fewBad
  unfold Rime.Constants.FewBad Rime.Constants.chance Rime.Constants.deltaA at h
  unfold FewBad
  have e : {A : Mat | ¬ Good A} = {A | ¬ Rime.Constants.Good A} := by ext A; simp [good_iff]
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [zpow_neg, ENNReal.ofReal_inv_of_pos (by positivity), one_div]
  norm_num

theorem es_eq : es = Rime.Constants.ec := by
  unfold es MomentMatching.e1r εs Rime.Constants.ec Rime.Constants.eps; norm_num

theorem nonce_wide (r : Row) : nonceLaw r = Rime.Constants.wide 1 r.V 0 := (Rime.Constants.wide_one r.V).symm
theorem target_wide (r : Row) (g : ℕ) (c : Rime.Challenge) (o : Pair) : Inner.target r g c o =
    Rime.Constants.wide g r.V (fun j => -((shift c o).1 j : ℝ), fun j => -((shift c o).2 j : ℝ)) := rfl

theorem flatImages : Flat := by
  intro r A hV hA
  have hA' := (good_iff A).1 hA
  have hV' : 1183 ^ 2 ≤ r.V := by unfold V₀ at hV; omega
  have hes : ENNReal.ofReal es = ENNReal.ofReal Rime.Constants.ec := congrArg _ es_eq
  refine ⟨fun x => ?_, fun g c o hg => ⟨fun x => ?_, fun x => ?_⟩⟩
  · rw [nonce_wide, hes]; exact (Rime.Constants.flat A 1 r.V 0 hA' le_rfl hV' x).1
  · rw [target_wide, hes]; exact (Rime.Constants.flat A g r.V _ hA' hg hV' x).1
  · rw [target_wide, hes]; exact (Rime.Constants.flat A g r.V _ hA' hg hV' x).2
end AllLive.Proof
