import Refine.MoulinUnaided.Proof.Engine.Reply
/-! # Values of any width -/
noncomputable section
namespace Refine.GlazeLevers.Long
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_mpc
open MoulinUnaided.Wire (formOf pack)

theorem write_long {v : moulin_core.pack.Vector} (h : (formOf v).Fine) (out : alloc.vec.Vec U8) {x : Slice U128}
    (hn : x.val.length = v.count.val) (hx : ∀ a ∈ nats x.val, a < 2 ^ v.bits.val) (room : out.val.length + (formOf v).len ≤ Usize.max) :
    wire.write_long v out x ⦃ r => bytes r.val = bytes out.val ++ pack v.bits.val (nats x.val) ⦄ := by
  have := x.property
  unfold wire.write_long
  split
  · rename_i wide
    exact MoulinUnaided.Wire.write_wide h wide out hn hx room
  rename_i narrow
  have narrow : v.bits.val ≤ 64 := not_lt.1 narrow
  unfold wire.write_long_loop
  refine spec_bind (index_loop _ (fun j (s : alloc.vec.Vec U64 × U128) => nats s.1.val = (nats x.val).take j ∧ s.2 = 0#u128)
    (fun s => nats s.1.val = nats x.val ∧ s.2 = 0#u128) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_) ?_
  · rintro j it it' ⟨w, _⟩ lt e ⟨hw, rfl⟩
    replace lt : j.val < x.val.length := by simpa using lt
    have len : w.val.length = j.val := by have := congrArg List.length hw; simp [nats] at this; omega
    have fits : x.val[j.val].val < 2 ^ 64 := (hx _ (List.mem_map_of_mem (List.getElem_mem lt))).trans_le (Nat.pow_le_pow_right two_pos narrow)
    simp only [wire.write_long_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨a, ha⟩
    step as ⟨w', hw'⟩
    step as ⟨a', ha'⟩
    step as ⟨s, hs, _⟩
    refine ⟨_, rfl, ?_, UScalar.eq_of_val_eq ?_⟩
    · rw [hw', nats, List.map_append, ← nats, hw, nats, List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem lt, ha]
      simpa [UScalar.cast_val_eq] using fits
    · rw [UScalar.val_or, hs, ha', Nat.shiftRight_eq_div_pow]; simp; omega
  · rintro it it' ⟨w, _⟩ e ⟨hw, rfl⟩
    simp only [wire.write_long_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hw, List.take_of_length_le (by simp [nats])], rfl⟩
  rintro ⟨w, _⟩ ⟨hw, rfl⟩
  dsimp only at hw
  show (massert (0#u128 = 0#u128) >>= fun _ => v.write_words out w.deref) ⦃ _ ⦄
  simp only [massert, if_true, bind_tc_ok]
  refine spec_mono (MoulinUnaided.Wire.write_words h narrow out (x := w.deref) ?_ (by simpa [hw] using hx) room) fun r hr => ?_
  · have := congrArg List.length hw; simp [nats] at this; simp; omega
  · rw [hr, show nats w.deref.val = nats x.val by simpa using hw]
theorem read_long {v : moulin_core.pack.Vector} (h : (formOf v).Fine) {y : Slice U8} (hy : y.val.length = (formOf v).len) :
    wire.read_long v y ⦃ r => nats r.val = (formOf v).read (bytes y.val) ⦄ := by
  unfold wire.read_long
  split
  · rename_i wide
    exact MoulinUnaided.Wire.read_wide h wide hy
  rename_i narrow
  refine spec_bind (MoulinUnaided.Wire.read_words h (not_lt.1 narrow) hy) fun w hw => ?_
  unfold wire.read_long_loop
  refine index_loop _ (fun j (s : alloc.vec.Vec U128) => nats s.val = (nats w.val).take j) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro j it it' s lt e hs
    replace lt : j.val < w.val.length := by simpa using lt
    have len : s.val.length = j.val := by have := congrArg List.length hs; simp [nats] at this; omega
    have := w.property
    simp only [wire.read_long_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨a, ha⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', nats, List.map_append, ← nats, hs, nats, List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem lt, ha]
    simp
  · rintro it it' s e hs
    simp only [wire.read_long_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, List.take_of_length_le (by simp [nats]), hw]⟩


end Refine.GlazeLevers.Long
