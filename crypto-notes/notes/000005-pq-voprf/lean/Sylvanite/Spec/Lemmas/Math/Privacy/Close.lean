import Sylvanite.Spec.Math.Privacy.Defs
import Sylvanite.Spec.Lemmas.Eqns.Spec.Oracle
/-!
Basic laws of event probability `Pr` under bind and map, closeness `Close` of distributions kept by map and bind, and
facts on independent products `piPMF`, including uniform ones.
-/
open scoped ENNReal BigOperators

namespace Sylvanite

namespace Privacy

variable {α β : Type*}
open Classical in
theorem Pr_eq_tsum (p : PMF α) (E : α → Prop) : Pr p E = ∑' a, if E a then p a else 0 := by
  rw [Pr, PMF.toOuterMeasure_apply]
  exact tsum_congr fun a => by simp [Set.indicator_apply]

theorem Pr_le_one (p : PMF α) (E : α → Prop) : Pr p E ≤ 1 := by
  rw [Pr_eq_tsum, ← p.tsum_coe]
  exact ENNReal.tsum_le_tsum fun a => by split_ifs <;> simp

theorem Pr_true (p : PMF α) : Pr p (fun _ => True) = 1 := by
  simp [Pr_eq_tsum, p.tsum_coe]

theorem Pr_false (p : PMF α) : Pr p (fun _ => False) = 0 := by
  simp [Pr_eq_tsum]

theorem Pr_mono (p : PMF α) {E F : α → Prop} (h : ∀ a ∈ p.support, E a → F a) :
    Pr p E ≤ Pr p F :=
  PMF.toOuterMeasure_mono p fun a ha => h a ha.2 ha.1

theorem Pr_bind (p : PMF α) (f : α → PMF β) (E : β → Prop) :
    Pr (p.bind f) E = ∑' a, p a * Pr (f a) E := PMF.toOuterMeasure_bind_apply ..

theorem Pr_map (p : PMF α) (f : α → β) (E : β → Prop) :
    Pr (p.map f) E = Pr p fun a => E (f a) := PMF.toOuterMeasure_map_apply ..

theorem Pr_or (p : PMF α) (E F : α → Prop) :
    Pr p (fun a => E a ∨ F a) ≤ Pr p E + Pr p F :=
  MeasureTheory.measure_union_le (μ := p.toOuterMeasure) {a | E a} {a | F a}

theorem Pr_add_not (p : PMF α) (E : α → Prop) : Pr p E + Pr p (fun a => ¬ E a) = 1 := by
  rw [Pr_eq_tsum, Pr_eq_tsum, ← ENNReal.tsum_add, ← p.tsum_coe]
  exact tsum_congr fun a => by by_cases h : E a <;> simp [h]

theorem Pr_bind_le (p : PMF α) (f : α → PMF β) (E : β → Prop) {δ : ℝ≥0∞}
    (h : ∀ a ∈ p.support, Pr (f a) E ≤ δ) : Pr (p.bind f) E ≤ δ := by
  rw [Pr_bind]
  calc ∑' a, p a * Pr (f a) E ≤ ∑' a, p a * δ := ENNReal.tsum_le_tsum fun a => by
        by_cases ha : p a = 0
        · simp [ha]
        · gcongr; exact h a ha
    _ = δ := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

end Privacy

namespace Close

open Privacy

variable {α β : Type*} {ε δ : ℝ≥0∞}
theorem mono {p q : PMF α} (h : Close ε p q) (hε : ε ≤ δ) : Close δ p q :=
  fun E => ⟨(h E).1.trans (by gcongr), (h E).2.trans (by gcongr)⟩

/-- One direction suffices, because both laws have total mass 1. -/
theorem of_le {p q : PMF α} (h : ∀ E, Pr p E ≤ Pr q E + ε) : Close ε p q := by
  refine fun E => ⟨h E, ?_⟩
  have hp : Pr q (fun a => ¬ E a) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (Pr_le_one _ _)
  rw [← ENNReal.add_le_add_iff_right hp, Pr_add_not, ← Pr_add_not p E]
  calc _ ≤ Pr p E + (Pr q (fun a => ¬ E a) + ε) := by gcongr; exact h _
    _ = _ := by ring

theorem map {p q : PMF α} (h : Close ε p q) (f : α → β) : Close ε (p.map f) (q.map f) :=
  fun E => by simpa only [Pr_map] using h fun a => E (f a)

/-- The averaged form: the distance is at most the mean of the conditional distances. -/
theorem bind_left_ex (p : PMF α) {f g : α → PMF β} (d : α → ℝ≥0∞)
    (h : ∀ a ∈ p.support, Close (d a) (f a) (g a)) : Close (Ex p d) (p.bind f) (p.bind g) :=
  of_le fun E => by
    rw [Pr_bind, Pr_bind, Ex, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun a => ?_
    by_cases ha : p a = 0
    · simp [ha]
    · rw [← mul_add]; gcongr; exact (h a ha E).1

theorem bind_left {p : PMF α} {f g : α → PMF β}
    (h : ∀ a ∈ p.support, Close δ (f a) (g a)) : Close δ (p.bind f) (p.bind g) :=
  (bind_left_ex p (fun _ => δ) h).mono
    (by rw [Ex, ENNReal.tsum_mul_right, p.tsum_coe, one_mul])

end Close

namespace Privacy

variable {α β γ : Type*}

theorem map_bind_map (p : PMF α) (q : α → PMF β) (f : α → β → γ) {δ : Type*} (g : γ → δ) :
    (p.bind fun a => (q a).map (f a)).map g = p.bind fun a => (q a).map fun b => g (f a b) := by
  rw [PMF.map_bind]; simp only [PMF.map_comp]; rfl

theorem map_injective_apply (p : PMF α) {f : α → β} (hf : Function.Injective f) (a : α) :
    p.map f (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb; simp [hf.eq_iff, hb.symm]

theorem map_equiv_apply (p : PMF α) (e : α ≃ β) (b : β) : p.map e b = p (e.symm b) := by
  rw [← map_injective_apply p e.injective, e.apply_symm_apply]

theorem bind_map_pair_apply (p : PMF α) (q : α → PMF β) (a : α) (b : β) :
    (p.bind fun a => (q a).map (Prod.mk a)) (a, b) = p a * q a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [map_injective_apply _ (Prod.mk_right_injective a)]
  · intro a' ha
    rw [PMF.map_apply]
    simp [ha.symm]

/-! ### Independent products -/

section Pi
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem piPMF_bind {α β : ι → Type*} (P : ∀ i, PMF (α i)) (f : ∀ i, α i → PMF (β i)) :
    (piPMF P).bind (fun x => piPMF fun i => f i (x i)) = piPMF fun i => (P i).bind (f i) := by
  ext y
  simp only [PMF.bind_apply, piPMF_apply, ← Finset.prod_mul_distrib]
  exact tsum_pi_prod fun i a => P i a * f i a (y i)

theorem piPMF_pure {α : ι → Type*} (x : ∀ i, α i) :
    (piPMF fun i => PMF.pure (x i)) = PMF.pure x := by
  classical
  ext y
  by_cases h : y = x
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [piPMF_apply, PMF.pure_apply_of_ne _ _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (PMF.pure_apply_of_ne _ _ hi)

theorem piPMF_map {α β : ι → Type*} (P : ∀ i, PMF (α i)) (f : ∀ i, α i → β i) :
    (piPMF P).map (fun x i => f i (x i)) = piPMF fun i => (P i).map (f i) := by
  have h := piPMF_bind P fun i a => PMF.pure (f i a)
  simp only [piPMF_pure] at h
  exact h

theorem piPMF_fin_succ {n : ℕ} {α : Fin (n + 1) → Type*} (P : ∀ i, PMF (α i)) :
    piPMF P = (P 0).bind fun a => (piPMF fun i : Fin n => P i.succ).map fun x => Fin.cons a x := by
  have h := map_bind_map (P 0) (fun _ => piPMF fun i : Fin n => P i.succ) Prod.mk
    (Fin.consEquiv α)
  refine Eq.trans ?_ h
  ext y
  rw [map_equiv_apply]
  exact (Fin.prod_univ_succ _).trans (bind_map_pair_apply (P 0)
    (fun _ => piPMF fun i : Fin n => P i.succ) (y 0) fun i => y i.succ).symm

theorem piPMF_prod (P : ι × κ → PMF α) :
    piPMF P = (piPMF fun i => piPMF fun j => P (i, j)).map Function.uncurry := by
  ext y
  have h := map_equiv_apply (piPMF fun i => piPMF fun j => P (i, j)) (Equiv.curry ι κ α).symm y
  refine Eq.trans ?_ h.symm
  simp [Fintype.prod_prod_type]

theorem piPMF_uniform [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] :
    (piPMF fun i => PMF.uniformOfFintype (α i)) = PMF.uniformOfFintype (∀ i, α i) := by
  ext y
  simp only [piPMF_apply, PMF.uniformOfFintype_apply, Fintype.card_pi, Nat.cast_prod]
  rw [ENNReal.prod_inv_distrib]
  intro i _ j _ _
  exact Or.inr (ENNReal.natCast_ne_top _)

end Pi

end Privacy

end Sylvanite
