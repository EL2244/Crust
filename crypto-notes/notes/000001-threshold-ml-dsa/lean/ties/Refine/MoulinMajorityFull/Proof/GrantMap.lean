import Refine.MoulinMajorityFull.Proof.GrantForm
import Refine.MoulinMajorityFull.Proof.GrantOrder
import Refine.MoulinMajorityFull.Proof.KeyShareCommittee
import Refine.MoulinMajorityFull.Proof.PartyMap
import Rust.MoulinMajorityFull.Funs.ResharingApproval
/-! # A map of approvals of resharing, as a function on pairs of digests -/
open Common Rust
open moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull.Grant
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code Shared.Games alloc.collections.btree.map Classical

/-- The key of an approval: the name of the stored share and the hash of the new committee. -/
abbrev Key := Array U8 64#usize × Array U8 64#usize
/-- The dictionary order of such keys. -/
@[reducible] def order : LinearOrder Key := Order.pairs (Order.bytes _) (Order.bytes _)
abbrev ord : core.cmp.Ord Key :=
  Pair.Insts.CoreCmpOrd (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8) (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)
theorem ord_cmp : @Map.Cmp _ order ord := fun a b => by
  show Pair.Insts.CoreCmpOrd.cmp _ _ a b = ok (order.compare a b)
  rw [Order.pairs_compare, Pair.Insts.CoreCmpOrd.cmp]
  show (Array.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 a.1 b.1 >>= fun c => if c = .eq then
    Array.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 a.2 b.2 else ok c) = _
  rw [Order.bytes_cmp, Order.bytes_cmp, bind_tc_ok]
  split <;> rfl
/-- A key as two digests of the game. -/
def digs (k : Key) : Dig × Dig := (_root_.Rust.fixed 64 k.1.val, _root_.Rust.fixed 64 k.2.val)
theorem digs_inj {k k' : Key} : digs k = digs k' ↔ k = k' :=
  ⟨fun e => Prod.ext (Aeneas.Std.Array.ext _ _ ((fixed_inj k.1.property k'.1.property).1 (congrArg (·.1) e)))
    (Aeneas.Std.Array.ext _ _ ((fixed_inj k.2.property k'.2.property).1 (congrArg (·.2) e))), congrArg _⟩

variable {T β : Type} {R : T → β → Prop} {m : BTreeMap Key (T × U64) Global} {f : Dig × Dig → Option (β × ℕ)}
/-- An entry holds a value that R relates to the plain one, and the same count of runs. -/
def EntryIs (R : T → β → Prop) (x : T × U64) (y : β × ℕ) : Prop := R x.1 y.1 ∧ x.2.val = y.2
/-- The keys of m rise, and at each key m and f are both empty or hold entries that EntryIs relates. -/
structure MapIs (R : T → β → Prop) (m : BTreeMap Key (T × U64) Global) (f : Dig × Dig → Option (β × ℕ)) : Prop where
  rises : @Map.Rises _ _ order m.items
  holds : ∀ k, Option.Rel (EntryIs R) (@Map.look _ _ order m.items k) (f (digs k))

theorem MapIs.empty : MapIs R ⟨[]⟩ fun _ => none := ⟨List.Pairwise.nil, fun _ => .none⟩
theorem get_spec (h : MapIs R m f) (k : Key) : BTreeMap.get core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Key) ord ord m k
    ⦃ o => Option.Rel (EntryIs R) o (f (digs k)) ⦄ := by
  rw [@Map.get_eq _ _ _ order _ _ (fun _ => rfl) _ _ ord_cmp _ h.rises]
  exact (spec_ok _).2 (h.holds k)
theorem runs_of_spec (h : MapIs R m f) (k : Key) : approval.runs_of m k ⦃ n => n.val = runsAt f (digs k) ⦄ := by
  unfold approval.runs_of runsAt
  refine spec_bind (get_spec h k) fun o ho => ?_
  generalize f (digs k) = y at ho ⊢
  cases ho with
  | none => exact (spec_ok _).2 rfl
  | @some x y e => exact (spec_ok _).2 e.2
theorem MapIs.update (h : MapIs R m f) {m' : BTreeMap Key (T × U64) Global} (r : @Map.Rises _ _ order m'.items) (k : Key)
    {y : Option (β × ℕ)} (here : Option.Rel (EntryIs R) (@Map.look _ _ order m'.items k) y)
    (other : ∀ j, j ≠ k → @Map.look _ _ order m'.items j = @Map.look _ _ order m.items j) :
    MapIs R m' (Function.update f (digs k) y) := ⟨r, fun j => by
  by_cases c : j = k
  · rw [c, Function.update_self]; exact here
  · rw [Function.update_of_ne (mt digs_inj.1 c), other j c]; exact h.holds j⟩
theorem add_spec (h : MapIs R m f) (k : Key) {v : T} {w : β} (hv : R v w) (runs : U64) :
    approval.add m k v runs ⦃ m' => MapIs R m' (added f (digs k) w runs.val) ⦄ := by
  unfold approval.add
  refine spec_bind (runs_of_spec h k) fun n hn => ?_
  obtain ⟨m', e, r, l⟩ := @Map.insert_eq _ _ _ order core.core.clone.CloneGlobal ord ord_cmp m h.rises k
    (v, core.num.U64.saturating_add n runs)
  simp only [Std.lift, bind_tc_ok]
  rw [e, bind_tc_ok]
  refine (spec_ok m').2 (h.update r k ?_ fun j c => (l j).trans (if_neg c))
  rw [l, if_pos rfl]
  refine .some ⟨hv, ?_⟩
  rw [← hn]
  show (BitVec.ofNat 64 (min (UScalar.max .U64) (n.val + runs.val))).toNat = min (2 ^ 64 - 1) (n.val + runs.val)
  rw [BitVec.toNat_ofNat, show UScalar.max .U64 = 2 ^ 64 - 1 by simp [U64.max_eq]]
  omega
theorem spend_spec (h : MapIs R m f) (k : Key) : approval.spend m k ⦃ m' =>
    MapIs R m' (Function.update f (digs k) ((f (digs k)).map fun e => (e.1, e.2 - 1))) ⦄ := by
  unfold approval.spend
  obtain ⟨back, e, l⟩ := @Map.get_mut_eq _ _ _ order core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Key) (fun _ => rfl)
    ord ord ord_cmp m h.rises k
  rw [e, bind_tc_ok]
  have ho := h.holds k
  generalize f (digs k) = y at ho ⊢
  generalize ex : @Map.look _ _ order m.items k = o at ho l ⊢
  cases ho with
  | none => exact (spec_ok _).2 (h.update (l _).1 k (by rw [(l _).2, if_neg (by simp), ex]; exact .none)
      fun j _ => ((l _).2 j).trans (if_neg (by simp)))
  | @some x y r =>
    obtain ⟨t, i⟩ := x
    simp only [Std.lift, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 (h.update (l _).1 k ?_ fun j c => ((l _).2 j).trans (if_neg fun d => c d.1))
    rw [(l _).2, if_pos ⟨rfl, rfl, rfl⟩]
    refine .some ⟨r.1, ?_⟩
    show (BitVec.ofNat 64 (max 0 (i.val - 1))).toNat = y.2 - 1
    rw [← show i.val = y.2 from r.2]
    have : i.val < 2 ^ 64 := i.hBounds
    rw [BitVec.toNat_ofNat]
    omega
end Refine.MoulinMajorityFull.Grant
