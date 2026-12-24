import Refine.MoulinCore.Proof.Encode.Decode
open MoulinMajority
/-! # spans_as finds parts of given lengths -/
namespace Refine.Moulin
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Refine.Moulin.Code ControlFlow
open Common (Bytes)
open Refine.Moulin.Turns (span_loop)

theorem Code.nats_getElem {ty} (l : List (UScalar ty)) (i : ℕ) (h : i < (nats l).length) :
    (nats l)[i] = (l[i]'(by simpa using h)).val := by simp [nats]
@[step] theorem Code.encoded_length_spec (l : Slice Usize) (hs : ∀ n ∈ nats l.val, n < 2 ^ 61) (h : total (nats l.val) ≤ Usize.max) :
    hash.encoded_length l ⦃ r => r.val = total (nats l.val) ⦄ := by
  unfold hash.encoded_length hash.encoded_length_loop
  refine span_loop _ (fun k (x : Usize) => x.val = total ((nats l.val).take k)) _ _ _ _ (Nat.zero_le _) rfl ?_ ?_
  · intro i it it' x hi e hx
    have hi' : i.val < (nats l.val).length := by simpa using hi
    have t1 := total_take_succ _ _ hi'
    have t2 := total_take_le (nats l.val) (i.val + 1)
    have t3 := hs _ (List.getElem_mem hi')
    rw [nats_getElem] at t1 t3
    simp only [hash.encoded_length_loop.body, e, bind_tc_ok]
    step as ⟨n, hn⟩
    subst hn
    step as ⟨v, ev⟩
    have lv := congrArg List.length ev
    rw [Rust.bytes_length, leftEncode_length] at lv
    step as ⟨n, hn⟩
    subst hn
    step as ⟨a, ha⟩
    step as ⟨s, es⟩
    exact ⟨_, rfl, by ((try simp only [nums] at *) <;> omega)⟩
  · intro it it' x e hx
    simp only [hash.encoded_length_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hx⟩
@[step] theorem Code.differs_spec (due b : Slice U8) (place : Usize) (h : place.val + due.val.length ≤ b.val.length) :
    hash.differs due b place ⦃ r => r.val = 0 ↔ between (Rust.bytes b.val) place.val (place.val + due.val.length) = Rust.bytes due.val ⦄ := by
  unfold hash.differs hash.differs_loop
  refine span_loop _ (fun k (x : U8) => x.val = 0 ↔ between (Rust.bytes b.val) place.val (place.val + k) = Rust.bytes (due.val.take k))
    _ _ _ _ (Nat.zero_le _) (by simp [between]) ?_ ?_
  · intro i it it' x hi e hx
    have hi' : i.val < due.val.length := hi
    simp only [hash.differs_loop.body, e, bind_tc_ok]
    step as ⟨c, hc⟩
    step as ⟨j, hj⟩
    step as ⟨d, hd⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    have e1 : between (Rust.bytes b.val) place.val (place.val + (i.val + 1)) = between (Rust.bytes b.val) place.val (place.val + i.val) ++ [byte d] := by
      simp only [between, Nat.add_sub_cancel_left]
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [Rust.bytes, hd, hj]
    rw [e1, List.take_succ_eq_append_getElem hi', Rust.bytes_append, ← hc, hz, UScalar.val_or, Nat.or_eq_zero_iff, hx, hy,
      UScalar.val_xor, Nat.xor_eq_zero_iff, Rust.bytes_cons, Rust.bytes_nil, List.append_singleton_inj]
    exact and_congr_right fun _ => ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
  · intro it it' x e hx
    simp only [hash.differs_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using hx⟩

def Code.Carved (y : Bytes) (ls : List ℕ) (k : ℕ) (x : alloc.vec.Vec hash.Span × Usize × U8) : Prop :=
  x.2.1.val = total (ls.take k) ∧ ∃ p, Parts y x.1.val p ∧ p.map List.length = ls.take k ∧
    (x.2.2.val = 0 ↔ y.take x.2.1.val = encode p) ∧ ∀ q, q.map List.length = ls → encode q = y → p = q.take k
/-- spans_as finds the parts of an encoding whose parts have these lengths. -/
@[step] theorem spans_as_spec (b : Slice U8) (l : Slice Usize) (hs : ∀ n ∈ nats l.val, n < 2 ^ 61)
    (h : Code.total (nats l.val) ≤ Usize.max) :
    hash.spans_as b l ⦃ r => Decodes (·.map List.length = nats l.val) (Rust.bytes b.val) r ⦄ := by
  unfold hash.spans_as
  step as ⟨n, hn⟩
  split
  · exact (spec_ok _).2 fun p _ hp e => by have := encode_length p; rw [e, hp] at this; ((try simp only [nums] at *) <;> omega)
  next eq =>
  have hb : b.val.length = Code.total (nats l.val) := by ((try simp only [nums] at *) <;> omega)
  have loop : hash.spans_as_loop ⟨0#usize, l.len⟩ b l (alloc.vec.Vec.new hash.Span) 0#usize 0#u8 ⦃ x =>
      Decodes (·.map List.length = nats l.val) (Rust.bytes b.val) (if x.2.val = 0 then some x.1 else none) ⦄ := by
    unfold hash.spans_as_loop
    refine span_loop _ (Carved (Rust.bytes b.val) (nats l.val)) _ _ _ _ (Nat.zero_le _)
      ⟨rfl, [], show Parts _ [] [] from .nil, rfl, by simp, fun _ _ _ => rfl⟩ ?_ ?_
    · rintro i it it' ⟨v, place, differ⟩ hi e ⟨h1, p, h2, h3, h4, h5⟩
      dsimp only at h1 h2 h4
      have hi' : i.val < (nats l.val).length := by simpa using hi
      have t1 := total_take_succ _ _ hi'
      have t2 := total_take_le (nats l.val) (i.val + 1)
      have t3 := hs _ (List.getElem_mem hi')
      have t4 : v.val.length = i.val := by rw [h2.length, ← List.length_map List.length, h3, List.length_take]; omega
      simp only [hash.spans_as_loop.body, e, bind_tc_ok]
      step as ⟨m, hm⟩
      have hn : m.val = (nats l.val)[i.val] := by rw [nats_getElem, hm]
      rw [← hn] at t1 t3
      step as ⟨due, ed⟩
      have ld := congrArg List.length ed
      rw [Rust.bytes_length, leftEncode_length] at ld
      refine spec_bind (differs_spec _ b place (by ((try simp only [nums] at *) <;> omega))) fun d hd => ?_
      step as ⟨z, hz⟩
      step as ⟨start, hst⟩
      step as ⟨m', hm'⟩
      obtain rfl : m' = m := hm'.trans hm.symm
      step as ⟨stop, hstop⟩
      step as ⟨v', ev⟩
      obtain ⟨c1, c2, c3, c4⟩ := carve hi' hn (by rwa [Rust.bytes_length]) h1 h3 h5 (start := start.val) (by ((try simp only [nums] at *) <;> omega)) hstop
      refine ⟨_, rfl, c1, _, ev ▸ h2.snoc ⟨by ((try simp only [nums] at *) <;> omega), by ((try simp only [nums] at *) <;> omega), rfl⟩, c2, ?_, c4⟩
      dsimp only
      rw [hz, UScalar.val_or, Nat.or_eq_zero_iff, h4, hd, ← c3, ← ed, deref_val,
        show place.val + due.val.length = start.val by ((try simp only [nums] at *) <;> omega)]
    · rintro it it' ⟨v, place, differ⟩ e ⟨h1, p, h2, h3, h4, h5⟩
      dsimp only at h1 h2 h4
      rw [List.take_of_length_le (by simp)] at h1 h3
      rw [List.take_of_length_le (by ((try simp only [nums] at *) <;> omega))] at h4
      simp only [hash.spans_as_loop.body, e, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      dsimp only
      split
      · next z => exact ⟨p, h2, fun s hs' => hs _ (h3 ▸ List.mem_map_of_mem hs'), h3, (h4.1 z).symm⟩
      · next z =>
        refine fun q _ hq eq => z (h4.2 ?_)
        rw [h5 q hq eq, List.take_of_length_le (by rw [← List.length_map List.length, hq]; simp), eq]
  refine spec_bind loop ?_
  rintro ⟨v, differ⟩ hv
  simp only [core.hint.black_box, bind_tc_ok, Std.uncurry_apply_pair]
  split
  · next z => rw [if_pos (by ((try simp only [nums] at *) <;> omega))] at hv; exact (spec_ok _).2 hv
  · next z => rw [if_neg (by ((try simp only [nums] at *) <;> omega))] at hv; exact (spec_ok _).2 hv
end Refine.Moulin
