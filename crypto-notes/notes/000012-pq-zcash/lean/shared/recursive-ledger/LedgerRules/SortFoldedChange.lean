import LedgerRules.SortRefusingCore
import LedgerRules.RefusingCoreOblivious
import LedgerRules.FoldedShapeShown
/-! The slot hGap, all orders: folded change on the sorting cores; OblAtO and AdmitAt for the refusing core and the node. -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.PassiveSlot
variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat) (em : Bool) (a : List Acct) (C : List Role)
include d
/-- the plain fold: either layout, against the request with its change folded -/
theorem fold (adm : List Ev → Bool) :
    let N B L := LawAt (designS P two R) .fresh B L a C ∧ LawAt (designV P two R em) .fresh (cook em B) L a C ∧
      LawAt (designN P two R em none) .fresh (chain C (cook em B)) L a C
    N (fun x => adm x && wide allowAll x && rigid C x.reverse) (shapeMX P) ∧ N (fun x => adm x && wide allowAll x && noAgg x && lone x) (Own.shapeX P) :=
  have x := own_K (fun x b => by simp only [Bool.and_eq_true] at b; exact ⟨b.1.2, b.2⟩) (fun _ _ => rfl) d.ok d.vt d.lag R
  have y := own_K (fun x b => by simp only [Bool.and_eq_true] at b; exact ⟨b.1.1.2, noAgg_rigid b.1.1.2 b.1.2 b.2⟩)
    (fun x b => by simp only [Bool.and_eq_true] at b; exact shapeX_eq b.1.2) d.ok d.vt d.lag R
  ⟨⟨law_at d R .fresh x, law_rej d R em .fresh x⟩, law_at d R .fresh y, law_rej d R em .fresh y⟩
/-- OblAtO and AdmitAt, all moves, no stolen disk; the node: C is shown no pool pack and offers none -/
theorem obl_node : let N D B := OblAtO D (fun _ => True) B a C ∧ AdmitAt D B a C
    N (designV P two R em) (cook em noDisk) ∧ N (designN P two R em none) (chain C (cook em noDisk)) := by
  have l := hGap_plaw (R := R) d.ok d.lag
  have s := PlanWorlds.WireOrder.RefusingCore.sim (em := em) d.ok d.vt l; have t := PlanWorlds.WireOrder.NodeModel.sim (em := em) d.ok d.vt l
  have x := PlanWorlds.WireOrder.RefusingCore.obl_S s (oblO_iff.1 (oblivious_H d.ok d.vt l) a C); have y := PlanWorlds.WireOrder.RefusingCore.admit_S (B := noDisk) s (admit_H d.vt l a C)
  have x' := PlanWorlds.WireOrder.NodeModel.obl_S t x; have y' := PlanWorlds.WireOrder.NodeModel.admit_S t y
  unfold designVH at x y; rw [nrm_hGap] at x y x' y'
  exact ⟨⟨x, y⟩, node_eq em C noDisk ▸ ⟨x', y'⟩⟩
end LedgerRules.Sort
#print axioms LedgerRules.Sort.fold
#print axioms LedgerRules.Sort.obl_node
