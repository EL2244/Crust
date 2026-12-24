import ExactSeeds.Prep.Witness.Full
/-! # Limit: the claims on size leave the wiring free

A claim that a program of some size exists says nothing of the work for its wiring. The two factors of each product may change places
as any predicate on the openings says. The program then computes the same forms, with the same nodes, products and rounds. -/
noncomputable section
namespace ExactSeeds.Prep.Witness.Free
open Classical Finset Batch Lines Design
open scoped BigOperators

/-- The two factors of a product, in the order that a predicate on the openings picks. -/
def swap {α : Type} (P : Opened → Prop) (t : Lin α × Lin α) : Lin α × Lin α :=
  (⟨fun o => if P o then t.1.coef o else t.2.coef o, fun o => if P o then t.1.const o else t.2.const o⟩,
   ⟨fun o => if P o then t.2.coef o else t.1.coef o, fun o => if P o then t.2.const o else t.1.const o⟩)
variable {N : ℕ} (D : Design N) (P : Opened → Prop)
/-- The design whose wiring reads the predicate at each product. -/
@[reducible] def swapped : Design N := { D with prods := fun r x => (D.prods r x).map (swap P) }
theorem swapped_before (r o ρ) : (swapped D P).before r o ρ = D.before r o ρ := rfl
theorem swapped_since (r y) : (swapped D P).since r y = D.since r y := by cases y <;> rfl
theorem swapped_eval (r o ρ v x) : (swapped D P).eval r o ρ v x = D.eval r o ρ v x := by
  unfold Design.eval
  simp only [swapped_before, swapped_since]
theorem swapped_opened (o y) : (swapped D P).opened o y = D.opened o y := by cases y <;> rfl
theorem swapped_entries (v) : (swapped D P).entries v = D.entries v := rfl
theorem swapped_value (z y) : (swapped D P).value z .bit y = D.value z .bit y := by cases y <;> rfl
theorem eval_swap (r o ρ v) (t : Lin _ × Lin _) :
    D.eval r o ρ v (swap P t).1 * D.eval r o ρ v (swap P t).2 = D.eval r o ρ v t.1 * D.eval r o ρ v t.2 := by
  by_cases h : P (D.before r o ρ)
  · simp only [Design.eval, swap, h, if_true]
  · simp only [Design.eval, swap, h, if_false]
    exact mul_comm ..
theorem through_swap (r o v ρ) : (swapped D P).through r o v ρ = D.through r o v ρ := by
  induction ρ with
  | zero => rfl
  | succ ρ ih =>
    rw [Design.through, Design.through, ih]
    simp only [swapped_eval, List.map_map, Function.comp_def, eval_swap]
theorem computes_swap (h : D.Computes) : (swapped D P).Computes := fun (s : Start D.batch) ξ v a b => by
  have := h s ξ v a b
  simp only [through_swap, swapped_eval, swapped_opened, swapped_entries, swapped_value]
  exact this

/-- **The wiring may read any predicate.** If a program computes the forms, so does the program whose factors change places by the
predicate, with the same nodes, rounds and numbers of products. -/
theorem any_predicate (h : D.Computes) : let W := swapped D P
    W.Computes ∧ W.Node = D.Node ∧ W.round = D.round ∧ (∀ r x, (W.prods r x).length = (D.prods r x).length) ∧
    ∀ r x, W.prods r x = (D.prods r x).map (swap P) :=
  ⟨computes_swap D P h, rfl, rfl, fun _ _ => List.length_map .., fun _ _ => rfl⟩
/-- **So it may at the printed sizes.** Among nine holders such a program meets the premises on a design, with at most 11,446,700 nodes
and 39,057,356 products in 141 rounds. -/
theorem at_size (κ : Key) (P : Opened → Prop) : let W := swapped (Full.design κ) P
    W.Ok ∧ Fintype.card W.Node ≤ 11446700 ∧ (∀ r, ∑ x, (W.prods r x).length ≤ 39057356) ∧ (∀ x, 1 ≤ W.round x ∧ W.round x ≤ 141) ∧
    ∀ r x, W.prods r x = ((Full.design κ).prods r x).map (swap P) :=
  let h := Full.design_ok κ
  ⟨⟨Full.setting_ok κ, h.rows, h.unit, h.most, h.cover, h.times, computes_swap (Full.design κ) P h.computes⟩,
    (Full.circuit κ).small.1, fun r => (sum_congr rfl fun _ _ => List.length_map ..).trans_le ((Full.circuit κ).small.2 r),
    (Full.circuit κ).rounds, fun _ _ => rfl⟩
end ExactSeeds.Prep.Witness.Free
