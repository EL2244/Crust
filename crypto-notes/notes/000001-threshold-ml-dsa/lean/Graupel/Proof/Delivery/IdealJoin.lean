import Graupel.Proof.Delivery.IdealAccept
import Graupel.Proof.Delivery.Share
/-! # Graupel: the parts give the bound on the generator's ideal game -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live
open scoped ENNReal

theorem outer_ne_top {α : Type} (p : PMF α) (S : Set α) : p.toOuterMeasure S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]; exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x)
theorem chance_map {α β : Type} (p : PMF α) (f : α → β) (E : β → Prop) : chance (p.map f) E = chance p fun a => E (f a) := by
  unfold chance; rw [PMF.toOuterMeasure_map_apply]; rfl
theorem chance_nonneg {α : Type} (p : PMF α) (E : α → Prop) : 0 ≤ chance p E := ENNReal.toReal_nonneg
/-- If on the support each point of A lies in G or in one of three other sets, the chance of G is at least that of A
less those of the three. -/
theorem chance_sub_le {α : Type} (p : PMF α) (A B C D G : α → Prop) (h : ∀ a ∈ p.support, A a → G a ∨ B a ∨ C a ∨ D a) :
    chance p A - chance p B - chance p C - chance p D ≤ chance p G := by
  unfold chance
  have sub : {a | A a} ⊆ (({a | G a} ∪ {a | B a}) ∪ {a | C a}) ∪ ({a | D a} ∪ p.supportᶜ) := fun a ha => by
    by_cases hs : a ∈ p.support
    · rcases h a hs ha with g | b | c | d
      · exact Or.inl (Or.inl (Or.inl g))
      · exact Or.inl (Or.inl (Or.inr b))
      · exact Or.inl (Or.inr c)
      · exact Or.inr (Or.inl d)
    · exact Or.inr (Or.inr hs)
  have z : p.toOuterMeasure p.supportᶜ = 0 := (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 disjoint_compl_right
  have m : p.toOuterMeasure {a | A a} ≤ p.toOuterMeasure {a | G a} + p.toOuterMeasure {a | B a} +
      p.toOuterMeasure {a | C a} + p.toOuterMeasure {a | D a} := by
    refine (MeasureTheory.measure_mono sub).trans ((MeasureTheory.measure_union_le _ _).trans ?_)
    refine add_le_add ((MeasureTheory.measure_union_le _ _).trans (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl))
      ((MeasureTheory.measure_union_le _ _).trans (by rw [z, add_zero]))
  have t := ENNReal.toReal_mono (by simp only [ne_eq, ENNReal.add_eq_top, outer_ne_top, or_self, not_false_eq_true]) m
  rw [ENNReal.toReal_add (by simp only [ne_eq, ENNReal.add_eq_top, outer_ne_top, or_self, not_false_eq_true]) (outer_ne_top _ _),
    ENNReal.toReal_add (by simp only [ne_eq, ENNReal.add_eq_top, outer_ne_top, or_self, not_false_eq_true]) (outer_ne_top _ _),
    ENNReal.toReal_add (outer_ne_top _ _) (outer_ne_top _ _)] at t
  linarith
/-- A bound at each point of the support holds for the bind. -/
theorem bind_le {α β : Type} (p : PMF α) (f : α → PMF β) (S : Set β) (c : ℝ≥0∞)
    (h : ∀ a ∈ p.support, (f a).toOuterMeasure S ≤ c) : (p.bind f).toOuterMeasure S ≤ c := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' a, p a * c := ENNReal.tsum_le_tsum fun a => by
        by_cases ha : a ∈ p.support
        · gcongr; exact h a ha
        · rw [(PMF.apply_eq_zero_iff _ _).2 ha, zero_mul, zero_mul]
    _ = c := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-! ## The laws of the parts -/
def zLaw : PMF (Residues × (Party → Use.Coins .wideNoise)) :=
  (unif Residues).bind fun φ => (unif (Party → Use.Coins .wideNoise)).bind fun u => PMF.pure (φ, u)
def narrowLaw : PMF (Residues × Option (Fin 16 × Challenge) × (Party → Use.Coins .narrowNoise)) :=
  (unif Residues).bind fun φ => challengeDraw.bind fun c => (unif (Party → Use.Coins .narrowNoise)).bind fun u =>
    PMF.pure (φ, c, u)
theorem drawLaw_narrow : drawLaw.map (fun d => (d.s, d.A, d.φ, d.pick, d.u')) =
    testedKey.bind fun s => (unif Mat).bind fun A => narrowLaw.map fun x => (s, A, x) := by
  simp only [drawLaw_eq, narrowLaw, PMF.map_bind, PMF.pure_map, PMF.bind_const]
  rw [PMF.bind_comm (unif Residues) testedKey]
  refine congrArg _ (funext fun s => ?_)
  rw [PMF.bind_comm (unif Residues) (unif Mat)]
theorem drawLaw_mem {d : Draw} (h : d ∈ drawLaw.support) : d.s ∈ testedKey.support ∧ d.pick ∈ challengeDraw.support := by
  rw [drawLaw_eq] at h
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at h
  obtain ⟨φ, -, s, hs, Γ, -, A, -, pick, hp, u, -, u', -, P, -, rfl⟩ := h
  exact ⟨hs, hp⟩
theorem isSome_chance (g : ℝ) (h : (challengeDraw none).toReal ≤ (1 - g) ^ 16) :
    1 - (1 - g) ^ 16 ≤ chance challengeDraw (·.isSome) := by
  have c := outer_compl challengeDraw {c | c.isSome}
  have e : {c : Option (Fin 16 × Challenge) | c.isSome}ᶜ = {none} := by
    ext c; cases c <;> simp
  rw [e, PMF.toOuterMeasure_apply_singleton] at c
  have le := outer_le_one challengeDraw {c | c.isSome}
  have : (challengeDraw none).toReal = 1 - chance challengeDraw (·.isSome) := by
    rw [c, ENNReal.toReal_sub_of_le le ENNReal.one_ne_top, ENNReal.toReal_one]; rfl
  linarith

end Graupel.Luck.Ideal
