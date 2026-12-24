import Refine.Graupel.Proof.Arith
import Refine.Graupel.Proof.Pack
/-! # Vectors as bytes -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

@[step] theorem width_spec (m : U64) (hm : 1 ≤ m.val) : hash.width m ⦃ r => r.val = (m.val - 1).size ⦄ := by
  unfold hash.width
  step as ⟨i, hi⟩
  step as ⟨z, hz⟩
  have hb : i.val < 2 ^ 64 := by scalar_tac
  have ez : z.val = 64 - i.val.size := by
    have : BitVec.leadingZeros i.bv = 64 - i.val.size := by
      unfold BitVec.leadingZeros
      split_ifs with c
      · rw [show i.val = 0 from congrArg BitVec.toNat c]; rfl
      · have c' : i.val ≠ 0 := fun h => c (BitVec.eq_of_toNat_eq h)
        have h1 := Nat.lt_size.2 (Nat.pow_log_le_self 2 c')
        have h2 := Nat.size_le.2 (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) i.val)
        show 64 - Nat.log 2 i.val - 1 = _
        omega
    rw [hz, core.num.U64.leading_zeros, this]
    exact u32_mk_val _ (by omega)
  have := Nat.size_le.2 hb
  step as ⟨r, hr⟩
  rw [hr, ez, ← hi]; simp; omega

theorem size_bound {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 2 ^ 62) : 1 ≤ (m - 1).size ∧ (m - 1).size ≤ 62 :=
  ⟨Nat.lt_size.2 (by omega), Nat.size_le.2 (by omega)⟩

@[step] theorem length_spec (count : Usize) (m : U64) (hm : 2 ≤ m.val) (hc : count.val ≤ 2 ^ 24) :
    wire.length count m ⦃ r => r.val = (count.val * (m.val - 1).size + 7) / 8 ⦄ := by
  have hb : (m.val - 1).size ≤ 64 := Nat.size_le.2 (by scalar_tac)
  have := usize_big
  have := Nat.mul_le_mul hc hb
  unfold wire.length
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  have ec' : c.val = (m.val - 1).size := by rw [← eb]; scalar_tac
  step as ⟨d, ed⟩
  step as ⟨e, ee⟩
  step as ⟨f, ef⟩
  rw [ef, ee, ed, ec']

@[step] theorem piece_spec (x : Slice U8) (size i : Usize) (h : size.val * (i.val + 1) ≤ x.length) (hi : i.val < 2 ^ 24) :
    wire.piece x size i ⦃ r => r.val = (x.val.drop (size.val * i.val)).take size.val ⦄ := by
  have := usize_big
  have hx : x.length ≤ Usize.max := x.property
  have e := Nat.mul_succ size.val i.val
  unfold wire.piece
  step as ⟨a, ea⟩
  step as ⟨j, ej⟩
  step as ⟨b, eb⟩
  step as ⟨r, er⟩
  rw [er, List.slice, ea, eb, ej, e]; simp

@[step] theorem check_spec (due : Str 64#usize) (listed : Slice U8) :
    commit.check due listed ⦃ r => r = if due.val = listed.val then .Ok () else .Err .BadOpening ⦄ := by
  unfold commit.check
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok, slice_eq, to_slice_val]
  split_ifs <;> simp_all

@[step] theorem put_spec (out : alloc.vec.Vec U8) (word : U64) (count : U32) (hc : count.val ≤ 8)
    (ho : out.length + count.val ≤ Usize.max) :
    wire.put out word count ⦃ r => bytes r.val = bytes out.val ++ le count.val word.val ⦄ := by
  unfold wire.put
  step as ⟨a, ea⟩
  step as ⟨i, ei⟩
  have ei' : i.val = count.val := by scalar_tac
  step as ⟨s, es, ls⟩
  step as ⟨r, er⟩
  rw [er, bytes_append, es, List.slice, List.drop_zero, bytes_take, to_slice_val, ea, toLE_bytes 8 word.bv, ei', Nat.sub_zero, le_take _ hc]; rfl

/-- The writer has taken k values of v: whole words have left, and the rest is pending. -/
def Wrote (b : ℕ) (v : List ℕ) (out : Bytes) (k : ℕ) (s : alloc.vec.Vec U8 × U128 × U32) : Prop :=
  ∃ c, bytes s.1.val = out ++ le (8 * c) (Nat.ofDigits (2 ^ b) (v.take k)) ∧ 64 * c + s.2.2.val = k * b ∧ s.2.2.val < 64 ∧
    s.2.1.val = Nat.ofDigits (2 ^ b) (v.take k) / 2 ^ (64 * c)

theorem pow_64 (c : ℕ) : 256 ^ (8 * c) = 2 ^ (64 * c) := by
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]; congr 1; omega

@[step] theorem write_spec (out : alloc.vec.Vec U8) (values : Slice U64) (m : U64) (hm : 2 ≤ m.val ∧ m.val ≤ 2 ^ 62)
    (hv : ∀ x ∈ values.val, x.val < m.val) (ho : out.length + 8 * values.length ≤ Usize.max) :
    wire.write out values m ⦃ r => bytes r.val = bytes out.val ++ pack m.val (nats values.val) ⦄ := by
  obtain ⟨b1, b2⟩ := size_bound hm
  have hv' : ∀ x ∈ nats values.val, x < 2 ^ (m.val - 1).size := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact lt_size (hv y hy)
  unfold wire.write
  step as ⟨bits, eb⟩
  rw [← eb] at b1 b2 hv'
  have main : wire.write_loop ⟨0#usize, values.len⟩ out values bits 0#u128 0#u32 ⦃ s =>
      Wrote bits.val (nats values.val) (bytes out.val) values.length s ⦄ := by
    refine index_loop _ (Wrote bits.val (nats values.val) (bytes out.val)) _ _ _ _ (by simp) ⟨0, by simp [le]⟩ ?_ ?_
    · rintro i it it' ⟨o, pending, held⟩ hi e ⟨c, h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      have hi' : i.val < values.val.length := by simpa using hi
      have lt := ofDigits_lt fun x hx => hv' x (List.mem_of_mem_take (i := i.val) hx)
      rw [List.length_take_of_le (by simp; omega)] at lt
      set D := Nat.ofDigits (2 ^ bits.val) ((nats values.val).take i.val) with hD
      have ep : 2 ^ (i.val * bits.val) = 2 ^ (64 * c) * 2 ^ held.val := by rw [← pow_add, h2]
      have hp : pending.val < 2 ^ held.val := by rw [h4]; exact Nat.div_lt_of_lt_mul (ep ▸ lt)
      unfold wire.write_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨x, ex⟩
      have hx : x.val < 2 ^ bits.val := hv' _ (List.mem_map.2 ⟨x, ex ▸ List.getElem_mem _, rfl⟩)
      have eD : Nat.ofDigits (2 ^ bits.val) ((nats values.val).take (i.val + 1)) = D + 2 ^ (64 * c) * (x.val * 2 ^ held.val) := by
        rw [List.take_add_one, Nat.ofDigits_append, List.length_take_of_le (by simp; omega), ← pow_mul, Nat.mul_comm bits.val, ep]
        simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi', ← ex, Option.map_some, Option.toList_some,
          Nat.ofDigits_singleton]
        rw [hD]; simp only [nats]; ring
      have fit : x.val * 2 ^ held.val < 2 ^ 126 :=
        (Nat.mul_lt_mul_of_pos_right hx (by positivity)).trans_le (by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
      step as ⟨y, ey⟩
      have ey' : y.val = x.val := by scalar_tac
      step as ⟨z, ez⟩
      have ez' : z.val = x.val * 2 ^ held.val := by
        rw [ez, ey', Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (fit.trans (by simp [U128.size, U128.numBits]))
      step as ⟨p1, ep1⟩
      have ep1' : p1.val = (D + 2 ^ (64 * c) * (x.val * 2 ^ held.val)) / 2 ^ (64 * c) := by
        rw [Nat.add_mul_div_left _ _ (by positivity), ← h4, ← Rust.Scalar.or_high hp ez']; exact ep1
      have keep : le (8 * c) D = le (8 * c) (D + 2 ^ (64 * c) * (x.val * 2 ^ held.val)) :=
        le_congr (by rw [pow_64, Nat.add_mul_mod_self_left])
      step as ⟨h1', eh⟩
      have len : o.val.length = out.val.length + 8 * c := by simpa using congrArg List.length h1
      split
      · rename_i big
        have big' : 64 ≤ h1'.val := by scalar_tac
        have : 64 * (c + 1) ≤ values.val.length * 62 := by nlinarith
        step as ⟨w, ew⟩
        step as ⟨o1, eo⟩
        step as ⟨p2, ep2⟩
        step as ⟨h2', eh2⟩
        refine ⟨_, rfl, c + 1, ?_, ?_, ?_, ?_⟩ <;> dsimp only
        · rw [eo, h1, eD, Nat.mul_add, le_add, ← keep, pow_64, ← ep1', List.append_assoc]
          congr 2
          refine le_congr ?_
          rw [ew, UScalar.cast_val_eq]; simp [UScalarTy.numBits]
        · rw [Nat.add_mul]; omega
        · omega
        · rw [ep2, eD, ep1', Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add]
      · rename_i small
        have small' : h1'.val < 64 := by scalar_tac
        refine (spec_ok _).2 ⟨_, rfl, c, ?_, ?_, small', ?_⟩ <;> dsimp only
        · rw [h1, eD, keep]
        · rw [Nat.add_mul]; omega
        · rw [eD, ep1']
    · rintro it it' ⟨o, pending, held⟩ e h
      unfold wire.write_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  step with main as ⟨o, pending, held, hw⟩
  obtain ⟨c, h1, h2, h3, h4⟩ := hw
  dsimp only at h1 h2 h3 h4
  have len : o.val.length = out.val.length + 8 * c := by simpa using congrArg List.length h1
  have := Nat.mul_le_mul_left values.length b2
  step as ⟨w, ew⟩
  step as ⟨a, ea⟩
  step as ⟨k, ek⟩
  step as ⟨r, er⟩
  rw [List.take_of_length_le (by simp)] at h1 h4
  rw [er, h1, List.append_assoc, pack]
  rw [nats_length, ← eb, show (values.val.length * bits.val + 7) / 8 = 8 * c + k.val by
    have : 64 * c + held.val = values.val.length * bits.val := h2
    omega, le_add, pow_64, ← h4]
  congr 2
  rw [← le_take w.val (show k.val ≤ 8 by omega), ← le_take pending.val (show k.val ≤ 8 by omega)]
  congr 1
  refine le_congr ?_
  rw [ew, UScalar.cast_val_eq]; simp [UScalarTy.numBits]
end Refine.Graupel
