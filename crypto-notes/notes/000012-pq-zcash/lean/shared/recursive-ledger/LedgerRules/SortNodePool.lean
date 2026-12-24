import LedgerRules.SortRefusingCore
import DevicePrivacy.LedgerRules.RejectingCoreClauses
/-! The node with its pool view: node (order checks, parts of the tower profile), for coalitions that see pool packs with their parts and
    offer packs with parts of their own; any number of stamps a block. The proof is over a device with parts. -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges
def isBlk : Ev → Bool | .block .. => true | _ => false
/-- rigid, but a STRANGER reads only what was sent to C, offered, or made by a stranger: a pack that was only mined (its part was not shown)
    counts for miners alone. Newest event first. -/
def sentTo (C : List Role) : List Ev → Bool
  | [] => true | e :: r => (argsE e).all (fun v => r.any fun f => pubE C v f && (isBlk e || !isBlk f)) && sentTo C r
theorem sentTo_eq (C) : ∀ x, sentTo C x = DevicePrivacy.LedgerRules.Criterion.rigid C x
  | [] => rfl
  | e :: r => by
    have : ∀ v f, (pubE C v f && (isBlk e || !isBlk f)) = DevicePrivacy.LedgerRules.Criterion.pubMined C e v f := fun v f => by
      cases e <;> cases f <;> first | rfl | exact Bool.and_true _ | exact Bool.and_false _
    simp only [sentTo, sentTo_eq C r, this]; rfl
theorem shapeM_eq : shapeM = DevicePrivacy.LedgerRules.Criterion.shapeM := rfl
variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat) (em : Bool)
include d
theorem node_wide (ow : P.own = false) {B : List Ev → Bool} {L : Leak} {a C} (m : ∀ x, B x = true → wide allowAll x = true ∧ sentTo C x.reverse = true)
    (e : ∀ x, B x = true → L C x = shapeM C x) :
    LawAt (node P (hGap P two R) em none) .fresh (cook em B) L a C ∧ LawAt (PoolPartsShown.designPS P two R none) .fresh B L a C := by
  have h := DevicePrivacy.LedgerRules.Criterion.law_wide d.ok d.vt d.lag ow R (accts := a) (L := L) (fun x b => ⟨(m x b).1, sentTo_eq C _ ▸ (m x b).2⟩) fun x b => shapeM_eq ▸ e x b
  have s := DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.sim (R := R) (em := em) d.ok d.vt d.lag; have t := DevicePrivacy.LedgerRules.Criterion.UnseenMerges.sim_K (R := R) d.ok d.vt d.lag
  rw [DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.designU_eq, show PoolPartsShown.designPS P two R none = _ from DevicePrivacy.LedgerRules.Criterion.UnseenMerges.designT_eq P two R]
  exact ⟨⟨DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.priv_S s h.1, DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.count_S s h.2⟩, DevicePrivacy.LedgerRules.Criterion.UnseenMerges.priv_S t h.1, DevicePrivacy.LedgerRules.Criterion.UnseenMerges.count_S t h.2⟩
/-- the four notions (their union; adm cuts out each), hostile moves in: A, B, Count at shapeM -/
theorem four_node (ow : P.own = false) (adm : List Ev → Bool) (a C) :
    LawAt (node P (hGap P two R) em none) .fresh (cook em fun x => adm x && wide allowAll x && sentTo C x.reverse) shapeM a C :=
  (node_wide d R em ow (fun x h => by simp only [Bool.and_eq_true] at h; exact ⟨h.1.2, h.2⟩) fun _ _ => rfl).1
/-- without strangers, one stamp an honest block: the fixed shape, every coalition -/
theorem forks_node (ow : P.own = false) : let B := cook em fun x => wide allowAll x && (noAgg x && lone x)
    PrivOn (node P (hGap P two R) em none) .fresh B shape ∧ Count (node P (hGap P two R) em none) .fresh B shape :=
  have an := @Bool.and_eq_true_iff
  have h := fun a C => (node_wide d R em ow (a := a) (C := C) (L := shape) (B := fun x => wide allowAll x && (noAgg x && lone x)) (fun x b =>
    ⟨(an.1 b).1, sentTo_eq C _ ▸ DevicePrivacy.LedgerRules.Criterion.noAgg_rigid (an.1 b).1 (an.1 (an.1 b).2).1 (an.1 (an.1 b).2).2⟩) fun x b => shape_eq C x (an.1 (an.1 b).2).1).1
  ⟨fun a C => (h a C).1, fun a C => (h a C).2⟩
/-- Oblivious and Admit at em = false (order check only), all moves, no stolen disk, parts shown; em = true, the byte node: open_cut -/
theorem open_node : Oblivious (node P (hGap P two R) false none) ∧ Admit (node P (hGap P two R) false none) := by
  have s := DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.sim (R := R) (em := false) d.ok d.vt d.lag
  rw [DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.designU_eq]
  refine ⟨DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.obl_V s (DevicePrivacy.LedgerRules.Criterion.oblivious_K d.ok d.vt d.lag R), fun a C p q n n' => ?_⟩
  obtain ⟨u, x⟩ := (s a C).1 p (DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.un _); obtain ⟨v, y⟩ := (s a C).1 q (DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.un _)
  exact DevicePrivacy.LedgerRules.Criterion.UnseenMerges.RefuseUnsorted.b_tr x y (DevicePrivacy.LedgerRules.Criterion.admit_K d.vt a C u v (x.ev.1 ▸ n) (y.ev.1 ▸ n'))
end LedgerRules.Sort
#print axioms LedgerRules.Sort.four_node
#print axioms LedgerRules.Sort.forks_node
#print axioms LedgerRules.Sort.open_node
