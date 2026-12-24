import Refine.ChainBoard.Proof.Sizes
import Refine.Seed.Proof.Log

/-! # Numbers and sets as bytes -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Refine.Seed Rust Finset

/-- A number in n bytes, low byte first. -/
def low (n k : ℕ) : List ℕ := (List.range n).map fun i => k / 256 ^ i % 256

theorem nats_bytes (l : List U8) : nats l = (bytes l).map Fin.val := by simp [nats, bytes]

theorem low_le (n k : ℕ) : (le n k).map Fin.val = low n k := by simp [le, low]

theorem be_low (n k : ℕ) : be n k = (low n k).reverse := by
  apply List.ext_getElem (by simp [be, low])
  intro i h1 h2
  simp [be, low, List.getElem_reverse]

theorem low_inj {n k k' : ℕ} (h : k < 256 ^ n) (h' : k' < 256 ^ n) (e : low n k = low n k') : k = k' := by
  have : le n k = le n k' := List.map_injective_iff.2 Fin.val_injective (by rw [low_le, low_le, e])
  have := congrArg number this
  rwa [number_le, number_le, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at this

theorem be_inj {n k k' : ℕ} (h : k < 256 ^ n) (h' : k' < 256 ^ n) (e : be n k = be n k') : k = k' :=
  low_inj h h' (List.reverse_injective (by rwa [be_low, be_low] at e))

@[simp] theorem be_length (n k : ℕ) : (be n k).length = n := by simp [be]
@[simp] theorem bitmap_length (S : Parties) : (bitmap S).length = 16 := by simp [bitmap]

theorem low_nats (n : ℕ) (x : BitVec (8 * n)) : nats (x.toLEBytes.map (@UScalar.mk .U8)) = low n x.toNat := by
  rw [nats_bytes, toLE_bytes, low_le]

theorem be_nats (n : ℕ) (x : BitVec (8 * n)) : nats (x.toBEBytes.map (@UScalar.mk .U8)) = be n x.toNat := by
  rw [be_low, ← low_nats, BitVec.toBEBytes]; simp [nats, List.map_reverse]

theorem be16 (x : U16) : nats (core.num.U16.to_be_bytes x).val = be 2 x.val := by
  simpa [core.num.U16.to_be_bytes] using be_nats 2 x.bv
theorem be32 (x : U32) : nats (core.num.U32.to_be_bytes x).val = be 4 x.val := by
  simpa [core.num.U32.to_be_bytes] using be_nats 4 x.bv
theorem low128 (x : U128) : nats (core.num.U128.to_le_bytes x).val = low 16 x.val := by
  simpa [core.num.U128.to_le_bytes] using low_nats 16 x.bv

theorem bits_sum : ∀ z < 256, ∑ b ∈ range 8, (if z.testBit b then 2 ^ b else 0) = z := by decide +kernel

theorem bitmap_parties (x : U128) : bitmap (parties x) = low 16 x.val := by
  unfold bitmap low
  refine List.map_congr_left fun i hi => ?_
  have hi : i < 16 := List.mem_range.1 hi
  rw [← bits_sum _ (Nat.mod_lt (x.val / 256 ^ i) (by norm_num))]
  refine sum_congr rfl fun b hb => ?_
  have hb : b < 8 := mem_range.1 hb
  have : (x.val / 256 ^ i % 256).testBit b = x.val.testBit (8 * i + b) := by
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow]
    simp [hb, Nat.add_comm]
  rw [this]
  simp only [mem_parties, Nat.add_sub_cancel]
  congr 1
  exact propext ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩

theorem bitmap_inj {x y : U128} (e : bitmap (parties x) = bitmap (parties y)) : x = y := by
  rw [bitmap_parties, bitmap_parties] at e
  exact UScalar.eq_of_val_eq (low_inj (lt_of_lt_of_eq x.hBounds (by norm_num [UScalarTy.numBits]))
    (lt_of_lt_of_eq y.hBounds (by norm_num [UScalarTy.numBits])) e)

theorem bytesOf_inj {a b : Spec.Dig} (e : Log.bytesOf a = Log.bytesOf b) : a = b := by
  have := List.ofFn_injective e
  exact funext fun i => Fin.ext (congrFun this i)

theorem key_inj {a b : Array U8 32#usize} (h : key a = key b) : a = b := by
  refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  have l : i < 32 := by simpa using h1
  have := congrFun h ⟨i, l⟩
  simp only [key, getElem!_pos a.val i h1, getElem!_pos b.val i h2] at this
  exact byte_injective this

theorem context_nats : nats board.CONTEXT.val = context := by
  unfold board.CONTEXT context
  decide

theorem extend_nats (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r =>
      nats r.val = nats v.val ++ nats s.val ∧ r.val.length = v.val.length + s.val.length ⦄ :=
  spec_mono (extend_spec v s h) fun _ e => by rw [e]; simp

theorem push_nats (v : alloc.vec.Vec U8) (x : U8) (h : v.val.length < Usize.max) :
    alloc.vec.Vec.push v x ⦃ r => nats r.val = nats v.val ++ [x.val] ∧ r.val.length = v.val.length + 1 ⦄ :=
  spec_mono (alloc.vec.Vec.push_spec v x h) fun _ e => by rw [e]; simp [nats]

end Refine.ChainBoard.Proof
