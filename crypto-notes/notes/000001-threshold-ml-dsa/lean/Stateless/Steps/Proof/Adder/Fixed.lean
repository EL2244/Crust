import Stateless.Steps.Proof.Adder.Wires
/-! # The relations of each proof fix the prover's messages -/
namespace Stateless.Steps
open Nunatak.Adder (Bit bit)

namespace Circuit
variable {C : Circuit}

/-- The dealt wires, each with its three sums. -/
def deals (C : Circuit) : List ((List ℕ × List ℕ × List ℕ) × ℕ) := C.gates.zipIdx.filterMap fun g => match g.1.2 with
  | .deal y z l => some ((y, z, l), g.2)
  | _ => none

theorem mem_deals {d : (List ℕ × List ℕ × List ℕ) × ℕ} :
    d ∈ C.deals ↔ ∃ n, C.gates[d.2]? = some (n, .deal d.1.1 d.1.2.1 d.1.2.2) := by
  simp only [deals, List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨n, g⟩, w⟩, hg, e⟩
    cases g <;> simp only [reduceCtorEq, Option.some.injEq] at e
    subst e
    exact ⟨n, List.mem_zipIdx_iff_getElem?.1 hg⟩
  · rintro ⟨n, e⟩
    exact ⟨((n, _), d.2), List.mem_zipIdx_iff_getElem?.2 e, rfl⟩

theorem dealerRel_eq (b : Bool) (h : List Bit) : C.dealerRel b h = C.deals.map fun d =>
    (if b then [sumAt h d.1.1, sumAt h d.1.2.1] else [sumAt h d.1.2.1, sumAt h d.1.1],
      sumAt h d.1.1 * sumAt h d.1.2.1 + sumAt h d.1.2.2 + h.getD d.2 0) := by
  rw [dealerRel, deals, List.map_filterMap]
  refine List.filterMap_congr fun g _ => ?_
  rcases g with ⟨⟨n, g⟩, w⟩
  cases g <;> rfl

/-- The dealer's relations hold exactly if each dealt half is the value on the halves before it. -/
theorem hold_dealer (h₁ h₂ : List Bit) : Hold (C.dealerRel true h₁) (C.dealerRel false h₂) ↔
    ∀ w n y z l, C.gates[w]? = some (n, .deal y z l) → h₂.getD w 0 =
      (sumAt h₁ y + sumAt h₂ y) * (sumAt h₁ z + sumAt h₂ z) + (sumAt h₁ l + sumAt h₂ l) + h₁.getD w 0 := by
  have key : ∀ y₁ z₁ l₁ x₁ y₂ z₂ l₂ x₂ : Bit, y₁ * z₂ + (z₁ * y₂ + 0) + (y₁ * z₁ + l₁ + x₁) + (y₂ * z₂ + l₂ + x₂) = 0 ↔
      x₂ = (y₁ + y₂) * (z₁ + z₂) + (l₁ + l₂) + x₁ := by decide
  simp only [Hold, dealerRel_eq, List.zip_map', List.forall_mem_map, mem_deals, if_true, Bool.false_eq_true, if_false,
    List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, key]
  exact ⟨fun H w n y z l e => H ((y, z, l), w) ⟨n, e⟩, fun H d ⟨n, e⟩ => H _ n _ _ _ e⟩

theorem Order.dealerFixed (hO : C.Order) (iB : ℕ) (h₁ : List Bit) (stB : ℕ → ℕ → Bit) (got : ℕ → Bit) :
    Hold (C.dealerRel true h₁) (C.dealerRel false (C.second iB stB got)) ↔ C.second iB stB got = C.dealt h₁ iB stB := by
  rw [hold_dealer]
  constructor
  · intro H
    refine ext_getD (by rw [length_second, length_dealt]) fun w => ?_
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      rcases e : C.gates[w]? with _ | ⟨m, g⟩
      · rw [getD_past (length_second ..) e, getD_past (length_dealt ..) e]
      rw [hO.dealt _ _ _ e]
      cases g with
      | deal y z l =>
        have a (ws : List ℕ) (hs : ∀ x ∈ ws, x ∈ y ++ z ++ l) :
            sumAt (C.second iB stB got) ws = sumAt (C.dealt h₁ iB stB) ws :=
          sumAt_congr fun x hx => ih x ((hO.deal e).2 x (hs x hx)).1
        dsimp only
        rw [H w m y z l e, a y (by simp +contextual), a z (by simp +contextual), a l (by simp +contextual)]
      | sum ws => rw [hO.second _ _ _ e]; exact sumAt_congr fun x hx => ih x (hO.sum e x hx).1
      | _ => rw [hO.second _ _ _ e]
  · intro H w n y z l e
    rw [H, hO.dealt _ _ _ e]

/-- An evaluator's relations hold exactly if each share that it sent is its share. This needs no order. -/
theorem hold_opener (one : Bit) (h : List Bit) (r : ℕ) (e sent : ℕ → Bit) :
    Hold (C.openerRel₁ h) (C.openerRel₂ one r e sent) ↔ ∀ j o, C.opens[j]? = some o → sent j = C.share one h r e o := by
  have e₁ : C.openerRel₁ h = C.opens.zipIdx.map fun o => (o.1.val.terms.map fun t => h.getD t.1 0, h.getD o.1.mask 0) := by
    rw [openerRel₁]; conv_lhs => rw [← List.zipIdx_map_fst 0 C.opens, List.map_map]
    rfl
  have key : ∀ s m x c : Bit, s + m + (x + c) = 0 ↔ x = c + s + m := by decide
  simp only [Hold, e₁, openerRel₂, List.zip_map', List.forall_mem_map, List.map_map, Function.comp_def, key, share]
  simp only [mul_comm (h.getD _ 0)]
  exact ⟨fun H j o k => H (o, j) (List.mem_zipIdx_iff_getElem?.2 k), fun H o k => H _ _ (List.mem_zipIdx_iff_getElem?.1 k)⟩
end Circuit

/-- **The dealer's relations fix its messages.** -/
theorem dealerFixed : DealerFixed := fun k plan _ iB _ stB got => (order k plan).dealerFixed iB _ stB got

/-- **An evaluator's relations fix its messages.** -/
theorem openerFixed : OpenerFixed := fun _ _ one h r e sent => Circuit.hold_opener one h r e sent
end Stateless.Steps
