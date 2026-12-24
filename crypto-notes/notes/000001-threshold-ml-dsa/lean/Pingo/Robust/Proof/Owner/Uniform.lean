import Common.Tools.Product
import Common.Tools.Given
import Pingo.Seeds.Proof.Redraw

/-! # Uniform draws on a set, and independent draws one index at a time -/
noncomputable section
namespace Pingo.Robust.Proof.Owner
open Finset Function Classical Common Common.Subgaussian
open scoped ENNReal
variable {α β I : Type}

lemma given_map (p : PMF α) (e : α ≃ β) (Q : β → Prop) : given (p.map e) Q = (given p fun a => Q (e a)).map e := by
  have m : (p.map e).toOuterMeasure {b | Q b} = p.toOuterMeasure {a | Q (e a)} := PMF.toOuterMeasure_map_apply ..
  by_cases z : p.toOuterMeasure {a | Q (e a)} = 0
  · rw [given_of_null z, given_of_null (m.trans z)]
  · ext b
    rw [map_equiv_apply, given_apply z, given_apply (m ▸ z), m, map_equiv_apply, e.apply_symm_apply]

/-- A bijection carries a uniform draw on a set to a uniform draw on its image. -/
lemma given_unif_map [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) {P : α → Prop} {Q : β → Prop}
    (h : ∀ a, P a ↔ Q (e a)) : (given (unif α) P).map e = given (unif β) Q := by
  rw [← unif_map_equiv e, given_map, show P = fun a => Q (e a) from funext fun a => propext (h a)]

lemma unif_event_ne_zero [Fintype α] [Nonempty α] {P : α → Prop} {a : α} (h : P a) :
    (unif α).toOuterMeasure {a | P a} ≠ 0 := event_ne_zero_iff.2 ⟨a, h, PMF.mem_support_uniformOfFintype a⟩

/-- A distribution on a set with one mass for all members is uniform on the set. -/
lemma eq_given [Fintype α] [Nonempty α] {p : PMF α} {P : α → Prop} (hs : ∀ x ∈ p.support, P x)
    (hm : ∀ x y, P x → P y → p x = p y) : p = given (unif α) P := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  have z := unif_event_ne_zero (hs a ha)
  have le {p q : PMF α} (h : ∀ x, p x ≤ q x) : p = q :=
    Seeds.Proof.eq_of_excess (by simp [excess, tsub_eq_zero_of_le (h _)])
  have e (x : α) : (P x ∧ p x = p a ∧ given (unif α) P x = given (unif α) P a) ∨ p x = 0 ∧ given (unif α) P x = 0 := by
    by_cases c : P x
    · exact .inl ⟨c, hm x a c (hs a ha), by simp [given_apply z, c, hs a ha]⟩
    · exact .inr ⟨by_contra fun n => c (hs x n), by simp [given_apply z, c]⟩
  rcases le_total (p a) (given (unif α) P a) with l | l
  · exact le fun x => (e x).elim (fun c => by rwa [c.2.1, c.2.2]) fun c => by rw [c.1, c.2]
  · exact (le fun x => (e x).elim (fun c => by rwa [c.2.1, c.2.2]) fun c => by rw [c.1, c.2]).symm

/-- The form for groups: the distribution is kept by each shift from one member to another. -/
lemma eq_given_of_shift [Fintype α] [AddCommGroup α] {p : PMF α} {P : α → Prop} (hs : ∀ x ∈ p.support, P x)
    (hm : ∀ x y, P x → P y → p.map (· + (y - x)) = p) : p = given (unif α) P := by
  refine eq_given hs fun x y hx hy => ?_
  conv_rhs => rw [← hm x y hx hy]
  exact ((map_equiv_apply p (Equiv.addRight (y - x)) y).trans (by simp)).symm

variable [Fintype I] [DecidableEq I]

lemma unif_eq_pi [Fintype α] [Nonempty α] : unif (I → α) = pi fun _ : I => unif α := by
  ext y
  simp [pi_apply, ENNReal.inv_pow]

omit [DecidableEq I] in
lemma mem_pi {l : I → PMF α} {y : I → α} (h : y ∈ (pi l).support) (i : I) : y i ∈ (l i).support :=
  fun z => h (prod_eq_zero (mem_univ i) z)

omit [DecidableEq I] in
/-- The draws in a set of indices may come first. -/
lemma pi_split (l : I → PMF α) (s : I → Prop) [DecidablePred s] :
    pi l = (pi l).bind fun k => pi fun i => if s i then .pure (k i) else l i := by
  rw [← pi_bind l fun i b => if s i then .pure b else l i]
  congr 1
  funext i
  split_ifs <;> simp

lemma pi_update (l : I → PMF α) (i : I) (ρ : PMF α) :
    pi (update l i ρ) = ρ.bind fun a => (pi l).map (update · i a) := by
  have one (y : I → α) : pi (fun k => if k = i then ρ else .pure (y k)) = ρ.map (update y i) := by
    ext z
    rw [pi_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i, if_pos rfl, PMF.map_apply, tsum_eq_single (z i)]
    · by_cases c : z = update y i (z i)
      · rw [if_pos c, prod_eq_one, mul_one]
        intro k _
        rw [if_neg k.2, PMF.pure_apply, if_pos (by rw [c, update_of_ne k.2])]
      · obtain ⟨k, hk⟩ := Function.ne_iff.1 c
        have : k ≠ i := by rintro rfl; simp at hk
        rw [if_neg c, prod_eq_zero (mem_univ ⟨k, this⟩), mul_zero]
        rw [if_neg this, PMF.pure_apply, if_neg (by rwa [update_of_ne this] at hk)]
    · intro a ha
      exact if_neg fun c => ha (by rw [c, update_self])
  calc pi (update l i ρ) = pi fun k => (l k).bind fun b => if k = i then ρ else .pure b := by
        congr 1
        funext k
        by_cases c : k = i <;> simp [c]
    _ = (pi l).bind fun y => ρ.map (update y i) := by rw [pi_bind]; simp only [one]
    _ = _ := PMF.bind_comm _ _ _

lemma pi_pin (l : I → PMF α) (i : I) (a : α) : pi (update l i (.pure a)) = (pi l).map (update · i a) := by
  rw [pi_update, PMF.pure_bind]

/-- One draw may come first. -/
lemma pi_first (l : I → PMF α) (i : I) : pi l = (l i).bind fun a => pi (update l i (.pure a)) := by
  simp only [pi_pin, ← pi_update, update_eq_self]

/-- One draw may come last. -/
lemma mean_pi_last (l : I → PMF α) (i : I) (g : (I → α) → ℝ≥0∞) :
    mean (pi l) g = mean (pi l) fun y => mean (l i) fun a => g (update y i a) := by
  conv_lhs => rw [← update_eq_self i l, pi_update, mean_bind]
  simp only [mean_map]
  exact mean_comm _ _ _

lemma excess_pi (l l' : I → PMF α) (s : Finset I) :
    excess (pi l) (pi (s.piecewise l' l)) ≤ ∑ i ∈ s, excess (l i) (l' i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, add_comm, piecewise_insert]
    refine (excess_triangle _ _ _).trans (add_le_add ih ?_)
    conv_lhs => rw [← update_eq_self i (s.piecewise l' l), update_idem, piecewise_eq_of_notMem _ _ _ hi, pi_update, pi_update]
    exact excess_bind_left _ _ _

end Pingo.Robust.Proof.Owner
