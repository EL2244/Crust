import Refine.Pingo.Proof.Steps.Facts
import Refine.PingoHelped.Proof.Steps.Read
import Refine.PingoHelped.Proof.Own
/-! # Facts on seats, sizes and the key -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
variable {Γ : Family} {α β γ δ : Type}

/-! ## Facts on seats and sizes -/


variable [glaze_helped.Ext] {key : glaze_helped.key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

theorem Ctx.row : OnRow key.group.val.d Γ.row := c.isKey.group.row.1
theorem Ctx.facts : Γ.row.f + 1 ≤ Γ.row.active ∧ Γ.row.active ≤ Γ.row.T ∧ 5 ≤ Γ.row.T ∧ Γ.row.T ≤ 17 ∧ Γ.row.N ≤ 25 := row_facts c.row
theorem Ctx.group : IsGroup key.group.val K := c.isKey.group
theorem Ctx.turns : 0 < K.turns ∧ K.turns ≤ 17 := ⟨c.group.turns.1, c.group.turns.2.1⟩
theorem Ctx.set : key.order.val.length = Γ.row.T ∧ ∀ (p : Place Γ) (hp : p.val < key.order.val.length), key.order.val[p.val].val = K.party p :=
  get_of_map c.isKey.set.2.2.1
theorem Ctx.pairs : key.pairs.val.length = Γ.row.T ∧ ∀ (p : Place Γ) (hp : p.val < key.pairs.val.length),
    bytes key.pairs.val[p.val].val = K.pair p := get_of_map c.isKey.pairs.1
theorem Ctx.set_length : key.set.val.length = Γ.row.T := by
  rw [← c.group.signers_length.1, ← c.isKey.set.1, nats_length]
theorem Ctx.turn_lt (b : ℕ) : K.turn b < K.turns := c.group.turn_lt b
omit c in
theorem parts_eq (key : glaze_helped.key.Key) : glaze_helped.session.parts key = ok (partsOf key) := by
  simp only [glaze_helped.session.parts, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, partsOf]
theorem Ctx.party_lt (p : Place Γ) : K.party p < 25 := (K.S p).2.trans_le c.facts.2.2.2.2
theorem Ctx.set_spec (p : Place Γ) (x : Usize) (h : x.val = p) :
    key.order.index_usize x ⦃ y => y.val = K.party p ⦄ := by
  have := c.set.1; have := p.2
  step as ⟨y, hy⟩
  rw [hy, ← c.set.2 p (by omega)]; simp [h]
theorem Ctx.pairs_spec (p : Place Γ) (x : Usize) (h : x.val = p) :
    key.pairs.index_usize x ⦃ y => bytes y.val = K.pair p ⦄ := by
  have := c.pairs.1; have := p.2
  step as ⟨y, hy⟩
  rw [hy, ← c.pairs.2 p (by omega)]; simp [h]
theorem Ctx.turns_spec : glaze_helped.rows.Plan.turns key.group.val.plan ⦃ n => n.val = K.turns ⦄ := plan_turns_spec c.group
theorem Ctx.party_spec : glaze_helped.key.Key.party key ⦃ y => y.val = K.party K.j ⦄ := PingoHelped.party_spec c.isKey
theorem Ctx.seat_inj (b : ℕ) : Function.Injective (K.seat b) := c.group.seat_inj b
theorem Ctx.slot_iff (b : ℕ) (a : Slot Γ) : K.slot b = some a ↔ K.seat b a = K.j := c.group.slot_iff b a
theorem Ctx.slot_some (b : ℕ) : (K.slot b).isSome ↔ K.Active b K.j := c.group.slot_some b
theorem Ctx.actives_spec (b : Usize) : glaze_helped.key.Group.actives key.group.val b ⦃ v => nats v.val = List.ofFn fun a => (K.seat b.val a).val ⦄ :=
  group_actives_spec c.group b
/-- The slot of the signer itself, as the code finds it. -/
theorem Ctx.own_slot (b : Usize) : glaze_helped.key.Group.slot key.group.val b key.place ⦃ o => o.map (·.val) = (K.slot b.val).map (·.val) ⦄ :=
  own_slot_spec c.group b _ c.isKey.set.2.2.2

end Refine.PingoHelped
