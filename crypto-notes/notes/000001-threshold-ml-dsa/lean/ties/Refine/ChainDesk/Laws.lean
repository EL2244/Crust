import Refine.ChainDesk.Proof.ChangesPieces
import Refine.ChainLinks.Main
/-! # Premises of the claims, proved of the translated code -/
noncomputable section
namespace Refine.ChainDesk.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP chain_prepared Refine.ChainStreams Refine.ChainStreams.Spec
open Refine.ChainLinks (ByBytes IsLevel ofKey ofName)
open chain_links.identity

/-- The closure that Shelf::forget passes to the streams returns, and says whether the map holds the name. -/
theorem forget_test {P : Type} (c : core.clone.Clone P) (o : core.cmp.Ord P) (pieces) (h : Rises (read toName toPiece pieces)) (n) :
    (desk.shelf.Shelf.forget.closure.Insts.CoreOpsFunctionFnTuplePairU8ArrayU848Bool c o).call pieces n =
      .ok (look (read toName toPiece pieces) (toName n)).isSome :=
  ChainStreams.contains_eq core.core.clone.CloneGlobal nameOrd reads_name h n

/-- Clone, cmp, eq and ne return, and are those of the bytes that read shows. -/
structure OnBytes {T : Type} (read : T → Common.Bytes) (c : core.clone.Clone T) (o : core.cmp.Ord T) : Prop where
  clone : ∀ a, c.clone a = .ok a
  cmp : ∀ a b, o.cmp a b = .ok (compare (read a) (read b))
  eq : ∀ a b, o.eqInst.partialEqInst.eq a b = .ok (decide (read a = read b))
  ne : ∀ a b, o.eqInst.partialEqInst.ne a b = .ok (decide (read a ≠ read b))

theorem on_bytes {T : Type} {read : T → Common.Bytes} {d c o} (h : ByBytes read d c o) : OnBytes read c o := by
  have eq (a b) : o.eqInst.partialEqInst.eq a b = .ok (decide (read a = read b)) := by
    obtain ⟨r, e, hr⟩ := spec_imp_exists (h.eq a b)
    rw [e, show r = decide (read a = read b) by simp [← hr]]
  refine ⟨fun a => ?_, fun a b => ?_, eq, fun a b => ?_⟩
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists (h.clone a); exact e
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists (h.cmp a b); exact e
  · rw [h.rest.2]; simp [eq]

/-- At each level, keys and names of chain-links are cloned and compared as their bytes, whatever the cell of a key holds. -/
theorem keys_on_bytes {L : Type} {lv : Level L} {set} (h : IsLevel lv set) :
    OnBytes ofKey (PublicKey.Insts.CoreCloneClone lv) (PublicKey.Insts.CoreCmpOrd lv) ∧
    OnBytes ofName (Name.Insts.CoreCloneClone lv) (Name.Insts.CoreCmpOrd lv) :=
  have ⟨_, _, _, _, k, _, n, _⟩ := (ChainLinks.refines.2 L lv set h).1
  ⟨on_bytes k, on_bytes n⟩

/-- The two comparisons of lists in the libraries agree. -/
theorem compare_eq : ∀ a b : Common.Bytes, List.instOrd.compare a b = (inferInstance : LinearOrder Common.Bytes).compare a b
  | [], [] => (compare_eq_iff_eq.2 rfl).symm
  | [], _ :: _ => (compare_lt_iff_lt.2 (by simp)).symm
  | _ :: _, [] => (compare_gt_iff_gt.2 (by simp)).symm
  | x :: a, y :: b => by
    rw [List.compare_cons_cons, compare_eq a b, eq_comm]
    rcases lt_trichotomy x y with h | rfl | h
    · simp [compare_lt_iff_lt.2 h, compare_lt_iff_lt, List.cons_lt_cons_iff, h]
    · rcases lt_trichotomy a b with h | rfl | h
      · simp [compare_lt_iff_lt.2 h, compare_lt_iff_lt, h]
      · simp
      · simp [compare_gt_iff_gt.2 h, compare_gt_iff_gt, h]
    · simp [compare_gt_iff_gt.2 h, compare_gt_iff_gt, List.cons_lt_cons_iff, h]

/-- Where the bytes fix the value, as for names, this is the premise Peers under the order of the bytes. -/
theorem peers {T : Type} {read : T → Common.Bytes} {c o} (h : OnBytes read c o) (i : Function.Injective read) :
    letI := LinearOrder.lift' read i; Peers c o :=
  letI := LinearOrder.lift' read i
  { clone := h.clone, cmp := fun a b => (h.cmp a b).trans (congrArg _ (compare_eq _ _)), eq := fun a b => by simp [h.eq, i.eq_iff], ne := fun a b => by simp [h.ne, i.eq_iff] }

theorem name_injective {L : Type} : Function.Injective (ofName (L := L)) := fun ⟨_, _⟩ ⟨_, _⟩ e =>
  Prod.ext (Aeneas.Std.Array.ext _ _ (Rust.bytes_injective e)) rfl

/-- Names of chain-links meet Peers, and so Lawful. -/
theorem names_are_peers {L : Type} {lv : Level L} {set} (h : IsLevel lv set) :
    letI := LinearOrder.lift' (ofName (L := L)) name_injective; Peers (Name.Insts.CoreCloneClone lv) (Name.Insts.CoreCmpOrd lv) :=
  peers (keys_on_bytes h).2 name_injective
end Refine.ChainDesk.Laws
