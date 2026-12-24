import Sylvanite.Spec.Lemmas.Math.Privacy.Close
/-!
Rules for `Ex` over a PMF under bind, pure and swapping the order of two draws, and that redrawing one entry of a
uniformly random table leaves it uniform.
-/
open scoped ENNReal
namespace Sylvanite.Bets
open PMF Privacy

theorem Ex_bind {α β} (p : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    Ex (p.bind k) f = Ex p fun a => Ex (k a) f := by
  simp only [Ex, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem Ex_pure {α} (a : α) (f : α → ℝ≥0∞) : Ex (PMF.pure a) f = f a := by
  rw [Ex, tsum_eq_single a] <;> simp +contextual [PMF.pure_apply]

theorem Ex_comm {α β} (p : PMF α) (q : PMF β) (f : α → β → ℝ≥0∞) :
    Ex p (fun a => Ex q (f a)) = Ex q fun b => Ex p fun a => f a b := by
  simp only [Ex, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]

variable {I : Type} [Fintype I] [DecidableEq I] {M : I → Type} [∀ i, Fintype (M i)]
  [∀ i, Nonempty (M i)]

open Classical in
/-- Drawing one entry of a uniform table afresh leaves it uniform. -/
theorem uniform_update (i : I) : ((uniformOfFintype (M i)).bind fun v =>
    (uniformOfFintype (∀ i, M i)).map fun G => Function.update G i v)
      = uniformOfFintype (∀ i, M i) := by
  ext G
  have h : ∀ v : M i, ((uniformOfFintype (∀ i, M i)).map fun G => Function.update G i v) G
      = if v = G i then Fintype.card (M i) * (Fintype.card (∀ i, M i) : ℝ≥0∞)⁻¹ else 0 := by
    intro v
    rw [map_apply, tsum_fintype]
    split_ifs with hv
    · subst hv
      simp only [uniformOfFintype_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      symm
      refine Finset.card_bij' (s := Finset.univ) (fun u _ => Function.update G i u)
        (fun G' _ => G' i) (by simp) (by simp) (by simp) ?_
      intro G' hG'
      have := (Finset.mem_filter.1 hG').2
      rw [this]; simp
    · refine Finset.sum_eq_zero fun G' _ => if_neg fun e => hv ?_
      rw [e]; simp
  simp only [bind_apply, h, uniformOfFintype_apply, mul_ite, mul_zero, tsum_ite_eq]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

theorem Ex_uniform_update (i : I) (f : (∀ i, M i) → ℝ≥0∞) :
    Ex (uniformOfFintype (∀ i, M i)) f = Ex (uniformOfFintype (M i)) fun v =>
      Ex (uniformOfFintype (∀ i, M i)) fun G => f (Function.update G i v) := by
  conv_lhs => rw [← uniform_update i, Ex_bind]
  simp only [PMF.map, Ex_bind, Function.comp_def, Ex_pure]

end Sylvanite.Bets
