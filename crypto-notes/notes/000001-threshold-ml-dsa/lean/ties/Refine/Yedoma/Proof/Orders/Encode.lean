import Refine.Yedoma.Proof.Orders.Base
import Refine.Yedoma.Proof.Profile
/-! # The bytes of an order -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open Refine.SeedEngine (Matches Words64 orOrder)
open Refine.SeedEngine.Proof (Naming.le_mod_pow Naming.extend_known Naming.le_four_of)
open Common (Bytes)

theorem le_one_cast (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq]; exact Naming.le_mod_pow 1 _
theorem flatMap_len {α β : Type} {c : ℕ} {f : α → List β} (l : List α) (h : ∀ x, (f x).length = c) : (l.flatMap f).length = c * l.length := by
  simp [List.length_flatMap, h, Nat.mul_comm]
/-- A loop that appends f of each entry of a list, with c bytes each. -/
theorem append_loop {α : Type} (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (l : List α) (f : α → Bytes) (c : ℕ) (hc : ∀ x, (f x).length = c) (n : Usize) (hn : n.val = l.length) (out : alloc.vec.Vec U8)
    (h : out.val.length + c * l.length ≤ Usize.max)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec U8) a, nextOf it = ok (some i, it') → l[i.val]? = some a → x.val.length + c ≤ Usize.max →
      body (it, x) ⦃ r => ∃ y, r = .cont (it', y) ∧ bytes y.val = bytes x.val ++ f a ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, out) ⦃ r => bytes r.val = bytes out.val ++ l.flatMap f ⦄ := by
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => bytes x.val = bytes out.val ++ (l.take k).flatMap f) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hl := congrArg List.length hx
    rw [List.length_append, bytes_length, bytes_length, flatMap_len _ hc, List.length_take, min_eq_left (by omega)] at hl
    have : c * (i.val + 1) ≤ c * l.length := Nat.mul_le_mul_left _ (by omega)
    refine spec_mono (hs i it it' x l[i.val] e (List.getElem?_eq_getElem (by omega)) (by rw [Nat.mul_succ] at this; omega)) ?_
    rintro _ ⟨y, rfl, hy⟩
    refine ⟨y, rfl, ?_⟩
    rw [hy, hx, List.take_add_one, List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  · intro it it' x e hx
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, by rw [hx, hn, List.take_length]⟩
theorem tag_length (a : Tag) : (bytes a.val).length = 64 := by simp
theorem put_digests_spec (out : alloc.vec.Vec U8) (l : Slice Tag) (h : out.val.length + 64 * l.val.length ≤ Usize.max) :
    items.put_digests out l ⦃ r => bytes r.val = bytes out.val ++ l.val.flatMap (bytes ·.val) ⦄ := by
  unfold items.put_digests items.put_digests_loop
  refine append_loop _ l.val _ 64 tag_length _ (by simp) out h ?_ ?_
  · intro i it it' x a e ha hx
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    simp only [items.put_digests_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨s, es⟩
    step with Naming.extend_known x s rfl (b := bytes a.val) (by simp [es]) (by simp; omega) as ⟨y, ey⟩
    exact ⟨y, rfl, by rw [ey, ea]⟩
  · intro it it' x e
    simp [items.put_digests_loop.body, e]
/-- The two bytes of a new part. -/
def New.bytes (x : New) : Bytes := le 1 x.turn ++ le 1 x.slot
theorem put_new_spec (out : alloc.vec.Vec U8) (l : Slice items.New) (h : out.val.length + 2 * l.val.length ≤ Usize.max) :
    items.put_new out l ⦃ r => bytes r.val = bytes out.val ++ (l.val.map New.of).flatMap New.bytes ⦄ := by
  unfold items.put_new items.put_new_loop
  refine append_loop _ (l.val.map New.of) _ 2 (by simp [New.bytes]) _ (by simp) out (by simpa using h) ?_ ?_
  · intro i it it' x a e ha hx
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    have hi : i.val < l.val.length := by simpa using hi
    simp only [items.put_new_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    refine spec_bind (Naming.extend_known x _ rfl (b := (New.of a).bytes)
      (by simp [New.bytes, New.of, ← le_one_cast, eb, ea]) (by simp [New.bytes]; omega)) fun y ey => ?_
    exact (spec_ok _).2 ⟨y, rfl, by rw [ey, ea, List.getElem_map]⟩
  · intro it it' x e
    simp [items.put_new_loop.body, e]
theorem le_two_bytes (x y : Usize) (h : y.val = x.val / 2 ^ 8) : [byte (UScalar.cast .U8 x), byte (UScalar.cast .U8 y)] = le 2 x.val := by
  rw [byte_cast, byte_cast, h]; simp [le, List.range_succ]
theorem entry_length (o : Order) (x : Named) : (o.entry x).length = 3 := by cases x <;> simp [Order.entry]
theorem order_entry_spec (o : Order) (n : items.Named) (b : Slice Tag) (hb : b.val = o.batches) (hl : b.val.length < Usize.max) :
    items.entry n b ⦃ r => bytes r.val = o.entry (Named.of n) ⦄ := by
  have h8 : 8 < System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  unfold items.entry
  cases n with
  | New x =>
    simp only [bind_tc_ok, lift]
    step as ⟨y, ey, _⟩
    simp [Order.entry, Named.of, ← le_two_bytes x y (by rw [ey, Nat.shiftRight_eq_div_pow]), show le 1 0 = _ from (le_one_cast 0#usize).symm]
  | Carried c =>
    have := List.idxOf_le_length (l := b.val) (a := c.batch)
    step as ⟨i, ei⟩
    step as ⟨j, ej⟩
    simp only [bind_tc_ok, lift]
    step as ⟨y, ey, _⟩
    simp [Order.entry, Named.of, Name.of, ← le_two_bytes c.index y (by rw [ey, Nat.shiftRight_eq_div_pow]), ← hb, ← ei, ← ej, ← le_one_cast]
theorem Order.bytes_eq (o : Order) : o.bytes = le 4 o.online.val ++
    [o.kept.length, o.fresh.length, o.attempts.length, o.gates, o.batches.length].map (.ofNat 256) ++ o.batches.flatMap (Rust.bytes ·.val) ++
      o.kept.flatMap New.bytes ++ o.fresh.flatMap New.bytes ++ o.named.flatMap (o.entry ·.1) := by
  simp only [Order.bytes, List.flatMap_append, List.append_assoc]; rfl
@[step] theorem order_encode_spec (x : items.Order) (h : (Order.of x).Small) :
    items.Order.encode x ⦃ r => bytes r.val = (Order.of x).bytes ⦄ := by
  have := small_lengths x h
  have := usize_big
  have hb := batches_length_le (Order.of x)
  have ha : (Order.of x).attempts.length = x.attempts.val.length := by simp [Order.of]
  unfold items.Order.encode items.Order.encode_loop
  step as ⟨b, eb⟩
  rw [← eb] at hb
  step as ⟨a, ea⟩
  step as ⟨s, es⟩
  step as ⟨o, eo⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (Naming.extend_known o _ (a := le 4 x.online.val) (by rw [eo, es, to_slice_val, Naming.le_four_of ea])
    (b := [x.kept.val.length, x.fresh.val.length, x.attempts.val.length, x.gates.val, b.val.length].map (.ofNat 256))
    (by simp [byte_cast]) (by simp; omega)) fun o1 e1 => ?_
  have l1 := congrArg List.length e1
  simp at l1
  step with put_digests_spec o1 b.deref (by simp; omega) as ⟨o2, e2⟩
  have l2 := congrArg List.length e2
  rw [List.length_append, flatMap_len _ tag_length, bytes_length, bytes_length, deref_val] at l2
  step with put_new_spec o2 x.kept.deref (by simp; omega) as ⟨o3, e3⟩
  have l3 := congrArg List.length e3
  rw [List.length_append, flatMap_len (c := 2) _ (by simp [New.bytes]), bytes_length, bytes_length, deref_val, List.length_map] at l3
  step with put_new_spec o3 x.fresh.deref (by simp; omega) as ⟨o4, e4⟩
  have l4 := congrArg List.length e4
  rw [List.length_append, flatMap_len (c := 2) _ (by simp [New.bytes]), bytes_length, bytes_length, deref_val, List.length_map] at l4
  step as ⟨n, en⟩
  refine spec_mono (append_loop _ (Order.of x).named ((Order.of x).entry ·.1) 3 (fun _ => entry_length _ _) n
    (by rw [Order.named_length, ha]; simpa using en) o4 (by rw [Order.named_length]; omega) ?_ ?_) fun r e => ?_
  · intro i it it' y c e hc hy
    have hi := (List.getElem?_eq_some_iff.1 hc).1
    rw [Order.named_length] at hi
    simp only [items.Order.encode_loop.body, e, bind_tc_ok]
    refine read_named x i (by omega) (fun _ n => _) _ fun _ n _ hn => ?_
    obtain rfl := Option.some.inj (hc.symm.trans hn)
    step with order_entry_spec (Order.of x) n b.deref (by simp [eb]) (by simp; omega) as ⟨t, et⟩
    step as ⟨u, eu⟩
    step with Naming.extend_known y u rfl (b := (Order.of x).entry (Named.of n)) (by simp [eu, et]) (by simp [entry_length]; omega) as ⟨z, ez⟩
    exact ⟨z, rfl, ez⟩
  · intro it it' y e
    simp [items.Order.encode_loop.body, e]
  · rw [e, e4, e3, e2, e1, Order.bytes_eq, ← eb]
    simp [Order.of]
@[step] theorem held_spec (x : items.Order) (l : Slice (items.Origin × items.New)) (h : l.val.length < lanes) :
    items.Order.held x l ⦃ r => bytes r.val = Order.held (l.val.map fun a => (.of a.1, .of a.2)) ⦄ := by
  have := usize_big
  simp only [lanes] at h
  unfold items.Order.held items.Order.held_loop
  step as ⟨n, en⟩
  refine spec_mono (append_loop _ (l.val.map fun a => (Origin.of a.1, New.of a.2))
    (fun x => Rust.bytes x.1.rid.val ++ le 1 x.2.turn ++ le 1 x.2.slot) 66 (by simp) _ (by simp) _ (by simp; omega) ?_ ?_)
    fun r e => by simpa [Order.held] using e
  · intro i it it' y c e hc hy
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc
    have hi : i.val < l.val.length := by simpa using hi
    simp only [items.Order.held_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, b, ea⟩
    refine spec_bind (Naming.extend_known y _ rfl (b := bytes a.rid.val) (by simp) (by simp; omega)) fun z ez => ?_
    step as ⟨a1, b1, e1⟩
    step as ⟨a2, b2, e2⟩
    refine spec_bind (Naming.extend_known z _ ez (b := le 1 b1.turn.val ++ le 1 b2.slot.val) (by simp [← le_one_cast]) (by simp; omega))
      fun w ew => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ea.trans e1.symm)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ea.trans e2.symm)
    exact (spec_ok _).2 ⟨w, rfl, by rw [ew, List.getElem_map, ← ea]; simp [Origin.of, New.of]⟩
  · intro it it' y e
    simp [items.Order.held_loop.body, e]

end Refine.Yedoma
