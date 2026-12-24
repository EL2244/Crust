import Refine.LargeEngine.Proof.Laws.WordBytes
import Refine.LargeEngine.Proof.Laws.HugeSums
/-! # The ring modulo 2^128 meets the laws -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Refine.SeedEngine Refine.SeedEngine.Proof OnWords
open base.Huge.Insts.Large_engineBaseBaseU128
open Refine.Mldsa (read)

namespace OnHuge
theorem u128_to_le (x : U128) : bytes (core.num.U128.to_le_bytes x).val = le 16 x.val := by
  simpa [core.num.U128.to_le_bytes] using toLE_bytes 16 x.bv
theorem thirteen (n : ℕ) : (le 16 n).take 13 = le 13 (n % 2 ^ 104) := by
  rw [show 16 = 13 + 3 from rfl, Put.le_add, List.take_left' (le_length ..)]
  conv_lhs => rw [← Nat.mod_add_div n (256 ^ 13), Put.le_high]
  norm_num
theorem piece (b : Common.Bytes) (i : ℕ) : number ((b.drop (13 * i)).take 13) = number b / 2 ^ (104 * i) % 2 ^ 104 := by
  rw [Take.number_take, Take.number_drop, show 104 * i = 8 * (13 * i) by ring, pow_mul 2]; norm_num

variable (W : Words64)
include W
omit W in
theorem whole_spec (b : Slice U8) (out : Slice U128) (count bits : Usize) (ho : out.val.length = count.val) (hl : b.val.length = 13 * count.val) :
    decode b out count bits ⦃ r out' => r = .Ok () ∧ Plane .Huge count.val out'.val fun i =>
      (((List.range count.val).map fun i => number (((bytes b.val).drop (13 * i)).take 13)).getD i 0 : ℕ) ⦄ := by
  have := b.property
  unfold decode decode_loop
  step as ⟨n, hn⟩
  rw [if_neg (by scalar_tac)]
  apply spec_bind (huge.fill_loop _ out count (fun i => number (((bytes b.val).drop (13 * i)).take 13)) ho ?_ ?_)
  · exact fun r hr => (spec_ok _).2 ⟨rfl, hr⟩
  · intro i it it' o hi e ho
    simp only [decode_loop.body, e, bind_tc_ok, lift]
    step as ⟨s, back, h1, h2, h3⟩
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨c, hc⟩
    step as ⟨u, hu, hu'⟩
    have hn : u.val.length = 13 := hu'.trans (by omega)
    have : s.length = u.length := h2.trans hn.symm
    step as ⟨u1, hu1⟩
    step as ⟨o1, ho1⟩
    refine ⟨_, by rw [ho1], ?_⟩
    rw [u128_from_le, h3, hu1, List.setSlice!]
    simp only [List.take_zero, List.nil_append, Array.repeat_val, hn, List.length_replicate, List.drop_replicate, bytes_append]
    rw [List.take_of_length_le (by simp [hn]), bytes.eq_1 (List.replicate ..), List.map_replicate]
    refine (number_zeros _ _).trans ?_
    rw [hu, List.slice, bytes_take, bytes_drop, ha, show c.val - 13 * i.val = 13 by omega]
  · intro it it' o e
    simp [decode_loop.body, e]
theorem decode_spec (b : Slice U8) (out : Slice U128) (count bits : Usize) (hc : count.val < 2 ^ 52) (ho : out.val.length = count.val) :
    decode b out count bits ⦃ r out' => out'.val.length = out.val.length ∧
      Matches (fun _ v => Plane .Huge count.val out'.val fun i => (v.getD i 0 : ℕ)) r (orElse .Malformed (unpack 104 count.val (bytes b.val))) ⦄ := by
  by_cases hl : b.val.length = 13 * count.val
  · refine spec_mono (whole_spec b out count bits ho hl) ?_
    rintro ⟨_, o⟩ ⟨rfl, h⟩
    have := Take.number_lt' b.val
    rw [show 8 * b.val.length = 104 * count.val by omega] at this
    simp only [piece] at h
    exact ⟨h.length.trans ((huge.words _).trans ho.symm), Take.accept (if_pos ⟨by rw [bytes_length]; omega, this⟩) h⟩
  · have M := Take.usize_max W
    unfold decode
    step as ⟨n, hn⟩
    rw [if_pos (by scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, Take.refuse (if_neg fun c => by have := c.1; rw [bytes_length] at this; omega)⟩
theorem encode_spec (out : alloc.vec.Vec U8) (x : Slice U128) (count bits : Usize) (hc : count.val < 2 ^ 52) (ho : out.val.length < 2 ^ 60)
    (hx : count.val ≤ x.val.length) : encode out x count bits ⦃ r =>
      bytes r.val = bytes out.val ++ pack 104 ((List.range count.val).map fun i => num x.val i % 2 ^ 104) ⦄ := by
  have M := Take.usize_max W
  unfold encode encode_loop
  step as ⟨n, hn⟩
  step as ⟨o, ho'⟩
  subst ho'
  rw [pack_eq, show (104 * count.val + 7) / 8 = 13 * count.val by omega]
  refine index_loop _ (fun k r => bytes r.val = bytes o.val ++ le (13 * k) (packed 104 (num x.val) k)) _ _ _ _ (by simp) (by simp [le]) ?_ ?_
  · intro i it it' o1 hi e h
    have hl : o1.val.length = o.val.length + 13 * i.val := by simpa using congrArg List.length h
    simp only [encode_loop.body, e, bind_tc_ok, lift, core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.Slice.index]
    step as ⟨v, hv⟩
    step as ⟨s, hs, hs'⟩
    step as ⟨o2, h2⟩
    refine ⟨_, rfl, ?_⟩
    have p := packed_lt 104 (num x.val) i.val
    rw [show 104 * i.val = 8 * (13 * i.val) by ring, pow_mul, show 2 ^ 8 = 256 from rfl] at p
    rw [h2, bytes_append, h, hs, List.slice, List.drop_zero, bytes_take, to_slice_val, u128_to_le, List.append_assoc, mul_add_one, Put.le_add,
      packed_succ, show 104 * i.val = 8 * (13 * i.val) by ring, pow_mul, show 2 ^ 8 = 256 from rfl, Put.le_high,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt p, Nat.zero_add, ← thirteen, num_get hv]
  · intro it it' o1 e h
    simp only [encode_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem draw_spec (st s) (out : Slice U128) (count bits : Usize) (hs : From st s) (hc : count.val < 2 ^ 56) (ho : out.val.length = count.val) :
    draw st out count bits ⦃ st' r => From st' (s.1, s.2 + 13 * count.val) ∧ Plane .Huge count.val r.val fun i =>
      (((List.range count.val).map fun i => number (read s.1 (s.2 + 13 * i) 13) % 2 ^ 104).getD i 0 : ℕ) ⦄ := by
  have M := Take.usize_max W
  unfold draw
  step as ⟨n, hn⟩
  step as ⟨z, hz, hz'⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step with Refine.Mldsa.squeeze_spec st z.slice hs as ⟨st', y, h1, h2, h3⟩
  have hl : z.slice.val.length = 13 * count.val := hz'.trans hn
  rw [hl] at h1 h2 h3
  step with whole_spec (alloc.vec.Vec.deref ⟨y⟩) out count 104#usize ho (by simpa using h1) as ⟨r, o, h4, h5⟩
  step with wipe
  refine ⟨h3, ?_⟩
  convert h5 using 4
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  rw [deref_val, vec_mk_val, h2, read_part _ _ (by omega)]
  exact Nat.mod_eq_of_lt (by simpa [Mldsa.read] using number_lt (Mldsa.read s.1 (s.2 + 13 * i) 13))
end OnHuge

open OnHuge in
theorem held_huge (W : Words64) : HeldLaws onHuge .Huge where
  words64 := W
  kind := rfl
  ring := by simp [RING]
  block := (spec_ok _).2 (by simp [BLOCK, blockOf])
  zero := (spec_ok _).2 rfl
  clone _ := rfl
  words n := (spec_ok _).2 (huge.words n.val).symm
  add h := absurd rfl h
  neg h := absurd rfl h
  mul h := absurd rfl h
  unit h := absurd rfl h
  inverse h := absurd rfl h
  of _ _ := (spec_ok _).2 ⟨trivial, rfl⟩
  minus := spec_mono (core.num.U64.wrapping_neg_spec _) fun r hr => ⟨trivial, by simp [scalar, hr]⟩
  huge _ a _ := ⟨rfl, congrArg ok (Scalar.ueq (BitVec.zero_sub a.bv).symm), rfl⟩
  add_scaled out x a s h _ _ ha := add_scaled_spec out x a s h ha
  add_product out x y h h' _ _ _ := add_product_spec out x y h h'
  add_rows out x a b f g cols _ ho hx ha hb _ _ hf hg := add_rows_spec out x a b f g cols ho hx ha hb hf hg
  add_high out x a b cols _ ho hx ha hb _ := add_high_spec out x a b cols ho hx ha hb
  high x i h := high_spec x i (by simpa [per] using h)
  put_high x i v h _ := put_high_spec x i v (by simpa [per] using h)
  fill out count v s h hv := fill_spec out count v s (h.trans (huge.words _)) hv
  add_lanes out x a b len ha hb _ _ _ _ := add_lanes_spec out x a b len (by simpa [per] using ha) (by simpa [per] using hb)
  word h := nomatch h
  add_bits h := nomatch h
  get x i h := get_spec x i (by simpa [per] using h)
  put x i v h := spec_mono (put_spec x i v (by simpa [per] using h)) fun _ h => ⟨h.1, fun _ _ => h⟩
  draw st s out count bits _ _ hs hw hc ho e := by
    rw [show bits.val = 104 from hw] at e
    cases e; exact draw_spec W st s out count bits hs hc (ho.trans (huge.words _))
  encode out x count bits hw hc ho hx _ := by
    rw [show bits.val = 104 from hw]; exact encode_spec W out x count bits hc ho (by simpa [per] using hx)
  decode b out count bits hw hc ho := by
    rw [show bits.val = 104 from hw]; exact decode_spec W b out count bits hc (ho.trans (huge.words _))
  hold _ := (spec_ok _).2 ⟨rfl, fun _ => Iff.rfl⟩
  view d := by
    cases d <;> refine (spec_ok _).2 ?_
    case Huge x =>
      refine ⟨rfl, fun v => ⟨fun h => ?_, fun ⟨g, e, h⟩ => e ▸ h⟩⟩
      rcases v with _ | ⟨_ | _ | _ | _ | _, g⟩ <;> first | exact h.elim | exact ⟨g, rfl, h⟩
    all_goals exact fun _ h => h

end Refine.LargeEngine.Proof
