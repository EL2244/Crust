import Refine.ChainLocked.Proof.Notes
import Refine.ChainLocked.Proof.Pieces.Head
import Refine.Freshet.Proof.Members
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Maps prepare
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (numbers)
open alloc.collections.btree.set (BTreeSet)
/-! # What the running try has taken and asked for -/
namespace Routes


@[step] theorem key_spec (i : Usize) (a b : U8) (h : i.val < 2 ^ 32) :
    rules.key i a b ⦃ r => r.val = 65536 * i.val + 256 * a.val + b.val ⦄ := by
  unfold rules.key
  have := usize_cast_u64 i
  have ha : (core.convert.num.FromU64U8.from a).val = a.val := by simp
  have hb : (core.convert.num.FromU64U8.from b).val = b.val := by simp
  simp only [lift, bind_tc_ok]
  step*
theorem mem_triples {l : List U64} {k : U64} {i : ℕ} {a b : U8} (h : k.val = 65536 * i + 256 * a.val + b.val) :
    (i, a.val, b.val) ∈ triples l ↔ has l (key k) = true := by
  have ha : a.val < 256 := by scalar_tac
  have hb : b.val < 256 := by scalar_tac
  simp [triples, ha, hb, has, nats, h]
theorem triples_add {l : List U64} {k : U64} {i : ℕ} {a b : U8} (h : k.val = 65536 * i + 256 * a.val + b.val) :
    triples (add l k) = insert (i, a.val, b.val) (triples l) := by
  have ha : a.val < 256 := by scalar_tac
  have hb : b.val < 256 := by scalar_tac
  ext ⟨x, y, z⟩
  simp only [triples, nats, List.mem_map, mem_add, Set.mem_ofPred_eq, Set.mem_insert_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, w, rfl | hw, e⟩
    · left; omega
    · exact .inr ⟨h1, h2, w, hw, e⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨h1, h2, w, hw, e⟩)
    · exact ⟨ha, hb, k, .inl rfl, h⟩
    · exact ⟨h1, h2, w, .inr hw, e⟩

theorem new_spec (h c) : rules.Gate.new h c ⦃ x => gateOf x = ⟨headOf h, c.val, ∅, ∅⟩ ∧ GateGood x ⦄ := by
  unfold rules.Gate.new
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  simp [gateOf, GateGood, ha, hb, triples, nats]
theorem see_spec (x : rules.Gate) (hx : GateGood x) (i : Usize) (h) (hi : i.val < 2 ^ 32) :
    x.see i h ⦃ y => gateOf y = (gateOf x).see i.val (headOf h) ∧ GateGood y ⦄ := by
  unfold rules.Gate.see
  have := hx.1
  step as ⟨k, hk⟩
  step as ⟨_, s, _, hs⟩
  exact ⟨by simp only [gateOf, Gate.see, hs, triples_add hk, headOf], hs ▸ hx.1.add _, hx.2⟩

/-- The gate with more messages asked for. -/
def More (x y : rules.Gate) (A : Set (ℕ × ℕ × ℕ)) : Prop :=
  gateOf y = { gateOf x with asked := (gateOf x).asked ∪ A } ∧ GateGood y
theorem More.step {x y : rules.Gate} {A} (h : More x y A) {k : U64} {i : ℕ} {a b : U8} (hk : k.val = 65536 * i + 256 * a.val + b.val)
    {s : BTreeSet U64 Global} (hs : s.items = add y.asked.items k) : More x { y with asked := s } (insert (i, a.val, b.val) A) := by
  obtain ⟨e, g⟩ := h
  simp only [gateOf, Gate.mk.injEq] at e
  exact ⟨by simp only [gateOf, hs, triples_add hk, e, Set.union_insert], g.1, hs ▸ g.2.add _⟩
theorem each_member_spec (x : rules.Gate) (hx : GateGood x) (l : Slice Usize) (kind : U8) (hl : ∀ i ∈ l.val, i.val < 2 ^ 32) :
    x.each_member l kind ⦃ y => More x y {z | ∃ i ∈ nats l.val, z = (i, kind.val, 0)} ⦄ := by
  unfold rules.Gate.each_member rules.Gate.each_member_loop
  refine index_loop _ (fun k y => More x y {z | ∃ i ∈ nats (l.val.take k), z = (i, kind.val, 0)}) _ _ _ _ (by simp)
    ⟨by simp [nats], hx⟩ ?_ ?_
  · intro k it it' y hk e hI
    have hk' : k.val < l.val.length := by simpa using hk
    have := hI.2.2
    simp only [rules.Gate.each_member_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i, hi⟩
    rw [getElem!_pos l.val k.val hk'] at hi
    step with key_spec i kind 0#u8 (hl i (hi ▸ List.getElem_mem _)) as ⟨c, hc⟩
    step as ⟨_, s, _, hs⟩
    refine ⟨_, rfl, ?_⟩
    convert hI.step (b := 0#u8) hc hs using 1
    ext z
    rw [List.take_succ_eq_append_getElem hk', ← hi]
    simp [nats, or_comm, or_and_right, exists_or]
  · intro it it' y e hI
    simp only [rules.Gate.each_member_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩
theorem each_parcel_spec (x : rules.Gate) (hx : GateGood x) (i : Usize) (kind : U8) (b : Slice U8) (hi : i.val < 2 ^ 32) :
    x.each_parcel i kind b ⦃ y => More x y {z | ∃ l ∈ numbers (bytesOf b), z = (i.val, kind.val, l)} ⦄ := by
  unfold rules.Gate.each_parcel rules.Gate.each_parcel_loop
  refine index_loop _ (fun k y => More x y {z | ∃ l ∈ nats (b.val.take k), z = (i.val, kind.val, l)}) _ _ _ _ (by simp)
    ⟨by simp [nats], hx⟩ ?_ ?_
  · intro k it it' y hk e hI
    have hk' : k.val < b.val.length := by simpa using hk
    have := hI.2.2
    simp only [rules.Gate.each_parcel_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨l, hl⟩
    rw [getElem!_pos b.val k.val hk'] at hl
    step with key_spec i kind l hi as ⟨c, hc⟩
    step as ⟨_, s, _, hs⟩
    refine ⟨_, rfl, ?_⟩
    convert hI.step hc hs using 1
    ext z
    rw [List.take_succ_eq_append_getElem hk', ← hl]
    simp [nats, or_comm, or_and_right, exists_or]
  · intro it it' y e hI
    simp only [rules.Gate.each_parcel_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [numbers, bytes, nats] using hI⟩

theorem kinds : wire.FETCH.val = 11 ∧ wire.RELAY.val = 12 ∧ wire.REPLY.val = 16 ∧ wire.LIST.val = 3 ∧ wire.PARCEL.val = 32 ∧
    wire.COLUMN.val = 33 ∧ wire.CARD.val = 34 ∧ wire.RETIRE.val = 35 ∧ wire.INVITE.val = 0 := by
  simp [wire.FETCH, wire.RELAY, wire.REPLY, wire.LIST, wire.PARCEL, wire.COLUMN, wire.CARD, wire.RETIRE, wire.INVITE]
theorem ask_spec (x : rules.Gate) (hx : GateGood x) (l : Slice Usize) (kind : U8) (body : Slice U8)
    (hl : ∀ i ∈ l.val, i.val < 2 ^ 32) (hn : kind.val = 11 ∨ kind.val = 19 → l.val ≠ []) :
    x.ask l kind body ⦃ y => gateOf y = (gateOf x).ask (nats l.val) kind.val (bytesOf body) ∧ GateGood y ⦄ := by
  obtain ⟨k1, k2, k3, k4, -⟩ := kinds
  have first (h : l.val ≠ []) : Slice.index_usize l 0#usize ⦃ i => i.val < 2 ^ 32 ∧ i.val = (nats l.val)[0]! ⦄ := by
    have := List.length_pos_of_ne_nil h
    step as ⟨i, hi⟩
    rw [getElem!_pos l.val 0 this] at hi
    exact ⟨hl i (hi ▸ List.getElem_mem _), by simp [nats, hi, this]⟩
  unfold rules.Gate.ask Gate.ask wire.SUPPLY
  split
  · have e : kind.val = 11 := by scalar_tac
    step with first (hn (.inl e)) as ⟨i, h1, h2⟩
    step as ⟨c, hc⟩
    refine spec_mono (each_parcel_spec x hx i c body h1) fun y hy => ?_
    rw [if_pos e, ← h2, show 27 = c.val by omega]; exact hy
  · have e : kind.val ≠ 11 := by scalar_tac
    rw [if_neg e]
    split
    · have e' : kind.val < 11 := by scalar_tac
      step as ⟨c, hc⟩
      refine spec_mono (each_member_spec x hx l c hl) fun y hy => ?_
      rw [if_pos e', show 16 + kind.val = c.val by omega]; exact hy
    · rw [if_neg (by scalar_tac)]
      step as ⟨c, hc⟩
      split
      · have e' : kind.val = 19 := by scalar_tac
        step with first (hn (.inr e')) as ⟨i, h1, h2⟩
        refine spec_mono (each_parcel_spec x hx i _ body h1) fun y hy => ?_
        rw [if_pos e', ← h2, ← k2]; exact hy
      · rw [if_neg (by scalar_tac)]
        simpa using hx
theorem wants_spec (x : rules.Gate) (hx : GateGood x) (i : Usize) (h : wire.Head) (hi : i.val < 2 ^ 32) :
    x.wants i h ⦃ b => b = true ↔ (gateOf x).Wants i.val (headOf h) ⦄ := by
  obtain ⟨-, k2, k3, -, k5, k6, -⟩ := kinds
  have h1 := hx.1
  have h2 := hx.2
  unfold rules.Gate.wants Gate.Wants
  step as ⟨k, hk⟩
  step as ⟨b, hb⟩
  simp only [gateOf, headOf, mem_triples hk, ← hb]
  have asked := set_contains_spec core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket U64) core.cmp.OrdU64 core.cmp.OrdU64
    x.asked k h2
  split
  · simp [‹b = true›]
  · simp only [nums, k2, k3, k5, k6]
    split_ifs <;> first
      | (refine spec_mono asked fun r hr => ?_; simp_all)
      | omega
      | simp_all

end Routes
end Refine.ChainLocked
