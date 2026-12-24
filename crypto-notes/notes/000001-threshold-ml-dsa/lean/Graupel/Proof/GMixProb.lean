import Graupel.Statement.Plain
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Common
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Function
variable {α β ι κ μ X : Type}

def prob (E : α → Prop) : ℝ := Nat.card {a // E a} / Nat.card α

theorem prob_congr {E F : α → Prop} (h : ∀ a, E a ↔ F a) : prob E = prob F := congrArg prob (funext fun a => propext (h a))
theorem prob_equiv (e : α ≃ β) (E : β → Prop) : prob (fun a => E (e a)) = prob E := by
  unfold prob
  rw [Nat.card_congr (e.subtypeEquiv (p := fun a => E (e a)) (q := E) fun _ => Iff.rfl), Nat.card_congr e]
theorem prob_prod (E : α → Prop) (F : β → Prop) : prob (fun x : α × β => E x.1 ∧ F x.2) = prob E * prob F := by
  unfold prob
  rw [Nat.card_congr Equiv.subtypeProdEquivProd, Nat.card_prod, Nat.card_prod, div_mul_div_comm]
  push_cast; rfl
theorem prob_pi [Fintype ι] (E : ι → X → Prop) : prob (fun f : ι → X => ∀ i, E i (f i)) = ∏ i, prob (E i) := by
  unfold prob
  rw [Nat.card_congr Equiv.subtypePiEquivPi, Nat.card_pi, Nat.card_pi, prod_div_distrib]
  push_cast; rfl
theorem prob_true [Finite α] [Nonempty α] : prob (fun _ : α => True) = 1 := by
  unfold prob
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)]
  exact div_self (Nat.cast_ne_zero.2 Nat.card_pos.ne')
theorem prob_point {f : α → β} (hf : Bijective f) (b : β) : prob (fun a => f a = b) = 1 / Nat.card β := by
  refine (prob_equiv (.ofBijective f hf) (· = b)).trans ?_
  unfold prob
  rw [Nat.card_unique, Nat.cast_one]
theorem prob_sum (E : (κ → X) → Prop) (F : (μ → X) → Prop) :
    prob (fun f : κ ⊕ μ → X => E (fun k => f (.inl k)) ∧ F fun l => f (.inr l)) = prob E * prob F :=
  (prob_equiv (Equiv.sumArrowEquivProdArrow κ μ X) fun x => E x.1 ∧ F x.2).trans (prob_prod E F)
theorem prob_rows [Fintype κ] (E : κ → (μ → X) → Prop) :
    prob (fun f : κ × μ → X => ∀ k, E k fun l => f (k, l)) = ∏ k, prob (E k) :=
  (prob_equiv (Equiv.curry κ μ X) fun g => ∀ k, E k (g k)).trans (prob_pi E)
theorem prob_read [Finite ι] [Finite X] [Nonempty X] {e : κ → ι} (he : Injective e) (E : (κ → X) → Prop) :
    prob (fun f : ι → X => E fun k => f (e k)) = prob E := by
  let d : κ ⊕ ↥(Set.range e)ᶜ ≃ ι := ((Equiv.ofInjective e he).sumCongr (.refl _)).trans (Equiv.Set.sumCompl _)
  have h := prob_sum (μ := ↥(Set.range e)ᶜ) E fun _ => True
  rw [prob_true, mul_one] at h
  rw [← h, ← prob_equiv (d.symm.arrowCongr (.refl X))]
  exact prob_congr fun f => (and_iff_left trivial).symm
theorem prob_eq [Fintype α] (E : α → Prop) [DecidablePred E] :
    prob E = (∑ a, if E a then (1 : ℝ) else 0) / Fintype.card α := by
  rw [prob, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, sum_boole]
theorem chance_unif [Fintype α] [Nonempty α] (E : α → Prop) : chance (unif α) E = ENNReal.ofReal (prob E) := by
  rw [chance, PMF.toOuterMeasure_uniformOfFintype_apply, prob, ENNReal.ofReal_div_of_pos
    (Nat.cast_pos.2 Nat.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]
  rfl
theorem prob_nonneg (E : α → Prop) : 0 ≤ prob E := by unfold prob; positivity
theorem unif_map [Fintype α] [Nonempty α] (f : α → β) (b : β) :
    (unif α).map f b = ENNReal.ofReal (prob fun a => f a = b) := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, ← chance_unif]; rfl
end Graupel.Proof.Plan
