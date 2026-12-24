import Refine.ChainDesk.Statement
import Refine.ChainStreams.Proof.Read
import Refine.ChainLinks.Main
/-! # The identities of chain-links as peers

A linear order makes two peers equal if cmp finds them equal. Names are their bytes, so they meet the premise on peers.
A whole key holds the cell of its expansion beside its bytes, and cmp skips the cell. So keys meet the premise once the
bytes fix the cell, and the type of all keys does not meet it. -/
noncomputable section
namespace Refine.ChainDesk.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical chain_links chain_links.identity
open Refine.ChainStreams (Lawful ord ord_lt ord_self ord_gt ord_cons)
open Refine.ChainLinks (IsLevel ByBytes ofKey ofName)
open Common (Bytes)

theorem compare_eq_ord : ∀ a b : Bytes, compare a b = ord a b
  | [], [] => by rw [ord_self]; rfl
  | [], _ :: _ => by rw [ord_lt (by simp)]; rfl
  | _ :: _, [] => by rw [ord_gt (by simp)]; rfl
  | x :: a, y :: b => by
    rw [List.compare_cons_cons, compare_eq_ord a b, ord_cons, show compare x y = ord x.val y.val from rfl]
    cases ord x.val y.val <;> rfl

/-- A type that is compared by its bytes, and whose bytes fix its values, meets the premise in the order of the bytes. -/
theorem peers_of_bytes {T : Type} {read : T → Bytes} {c : core.clone.Clone T} {o : core.cmp.Ord T}
    (inj : Function.Injective read) (clone : ∀ a, c.clone a ⦃ b => b = a ⦄)
    (eq : ∀ a b, o.eqInst.partialEqInst.eq a b ⦃ r => r = true ↔ read a = read b ⦄)
    (ne : ∀ a b, o.eqInst.partialEqInst.ne a b = (o.eqInst.partialEqInst.eq a b >>= fun r => ok (not r)))
    (cmp : ∀ a b, o.cmp a b ⦃ r => r = compare (read a) (read b) ⦄) :
    @Peers T (.lift' read inj) c o := by
  have same (a b : T) : o.eqInst.partialEqInst.eq a b = ok (decide (read a = read b)) := by
    obtain ⟨r, e, h⟩ := spec_imp_exists (eq a b)
    rw [e, Bool.eq_iff_iff.2 (h.trans decide_eq_true_iff.symm)]
  letI : LinearOrder T := .lift' read inj
  refine ⟨⟨fun a => ?_, fun a b => ?_⟩, fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists (clone a)
    exact e
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists (cmp a b)
    exact e.trans (congrArg ok (compare_eq_ord _ _))
  · rw [same]
    simp [inj.eq_iff]
  · rw [ne, same]
    simp [inj.eq_iff]

variable {L : Type} (lv : Level L)

/-- The keys whose cell holds what cell gives on their bytes. -/
abbrev KeyWith (L : Type) (cell : Bytes → Option (Option mldsa.verify.PublicKey)) :=
  {k : PublicKey L // k.1.val.expanded.held = cell (ofKey k)}
/-- The crate's clone on such keys. It fails if the copy has another cell. -/
def KeyWith.clone (cell) : core.clone.Clone (KeyWith L cell) where
  clone k := (PublicKey.Insts.CoreCloneClone lv).clone k.1 >>= fun k' =>
    if h : k'.1.val.expanded.held = cell (ofKey k') then ok ⟨k', h⟩ else fail .panic
/-- The crate's comparisons on such keys. -/
def KeyWith.ord (cell) : core.cmp.Ord (KeyWith L cell) :=
  let o := PublicKey.Insts.CoreCmpOrd lv
  let e : core.cmp.PartialEq (KeyWith L cell) (KeyWith L cell) := { eq a b := o.eqInst.partialEqInst.eq a.1 b.1 }
  { eqInst := { partialEqInst := e }, cmp a b := o.cmp a.1 b.1
    partialOrdInst := { partialEqInst := e, partial_cmp a b := o.partialOrdInst.partial_cmp a.1 b.1 } }

/-- At each level, names under the crate's clone and comparisons meet the premise on peers, and so do whole keys whose
cell is any one function of their bytes, such as the empty cell that PublicKey::new leaves. -/
theorem links {set} (h : IsLevel lv set) :
    (∃ _ : LinearOrder (Name L), Peers (Name.Insts.CoreCloneClone lv) (Name.Insts.CoreCmpOrd lv)) ∧
    ∀ cell, (∃ _ : LinearOrder (KeyWith L cell), Peers (KeyWith.clone lv cell) (KeyWith.ord lv cell)) ∧
      ∀ v : alloc.vec.Vec U8, ∃ k : KeyWith L cell, ofKey k.1 = Rust.bytes v.val := by
  obtain ⟨-, -, -, -, keys, -, names, -⟩ := (ChainLinks.refines.2 L lv set h).1
  refine ⟨⟨_, peers_of_bytes (read := ofName) ?_ names.clone names.eq (fun _ _ => rfl) names.cmp⟩, fun cell =>
    ⟨⟨_, peers_of_bytes (read := fun k : KeyWith L cell => ofKey k.1) ?_ (fun a => ?_) (fun a b => keys.eq a.1 b.1) (fun _ _ => rfl)
      fun a b => keys.cmp a.1 b.1⟩, fun v => ⟨⟨(⟨⟨v, ⟨cell (Rust.bytes v.val)⟩⟩⟩, ()), rfl⟩, rfl⟩⟩⟩
  · rintro ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩ e
    obtain rfl : a = b := Aeneas.Std.Array.ext _ _ (Rust.bytes_injective e)
    rfl
  · rintro ⟨⟨⟨⟨a, ⟨x⟩⟩⟩, ⟨⟩⟩, ha⟩ ⟨⟨⟨⟨b, ⟨y⟩⟩⟩, ⟨⟩⟩, hb⟩ e
    obtain rfl : a = b := alloc.vec.Vec.ext _ _ (Rust.bytes_injective e)
    obtain rfl : x = y := ha.trans hb.symm
    rfl
  · refine spec_bind (keys.clone a.1) ?_
    rintro _ rfl
    rw [dif_pos a.2]
    exact (spec_ok _).2 rfl

/-- A control: two keys with the same bytes and unlike cells compare as equal, so no order on all whole keys meets the
premise on peers. -/
theorem cells {set} (h : IsLevel lv set) : ¬ ∃ _ : LinearOrder (PublicKey L),
    Lawful (PublicKey.Insts.CoreCloneClone lv) (PublicKey.Insts.CoreCmpOrd lv) := by
  obtain ⟨-, -, -, -, keys, -⟩ := (ChainLinks.refines.2 L lv set h).1
  rintro ⟨_, law⟩
  let a : PublicKey L := (⟨⟨alloc.vec.Vec.new U8, ⟨none⟩⟩⟩, ())
  let b : PublicKey L := (⟨⟨alloc.vec.Vec.new U8, ⟨some none⟩⟩⟩, ())
  have e := keys.cmp a b
  rw [law.cmp, spec_ok, show ofKey b = ofKey a from rfl, compare_eq_ord, ord_self, compare_eq_iff_eq] at e
  cases congrArg (·.1.val.expanded.held) e

end Refine.ChainDesk.Witness
