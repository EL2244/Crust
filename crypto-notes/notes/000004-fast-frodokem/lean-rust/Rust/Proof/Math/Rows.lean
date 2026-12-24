import Rust.Proof.Math.Sha3
import Rust.Proof.Math.Sponge
import Rust.Proof.Math.Sums
import Rust.Proof.Math.Division

/-! The lemmas of the Verus module frodo::math::rows. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_rows_apart (r k stride : Int)
    (h1 : 0 ≤ r)
    (h2 : 0 ≤ k)
    (h3 : 0 ≤ stride) :
    (r + k) * stride = r * stride + k * stride ∧
    0 ≤ r * stride ∧
    0 ≤ k * stride ∧
    (1 ≤ k → stride ≤ k * stride) := by
  have h4 : ((r + k) * stride = r * stride + k * stride ∧ 0 ≤ r * stride ∧ 0 ≤ k * stride ∧ (1 ≤ k → stride ≤ k * stride)) := by
    have h5 : 0 ≤ r := by assumption
    have h6 : 0 ≤ k := by assumption
    have h7 : 0 ≤ stride := by assumption
    exact ⟨by ring, by positivity, by positivity, fun h => by nlinarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega

theorem lemma_row_bytes (seed : Seq u8) (i : Int)
    (h1 : Seq.len seed = 16) :
    (
    let p : Seq u8 := pad (row_input seed i) 168 SHAKE_PAD
    Seq.len p = 168 ∧ Seq.index p 0 = asU 8 (i % 256) ∧ Seq.index p 1 = asU 8 (i / 256) ∧ (∀ (t : Int), 0 ≤ t ∧ t < 16 → Seq.index p (t + 2) = Seq.index seed t) ∧ Seq.index p 18 = 0x1f#8 ∧ Seq.index p 167 = 0x80#8 ∧ (∀ (t : Int), 18 < t ∧ t < 167 → Seq.index p t = 0#8)) := by
  let m : Seq u8 := row_input seed i
  have h2 : Seq.len m = 18 := by grind [vd]
  have h3 : (0x1f#8 ||| 0#8 = 0x1f#8 ∧ 0#8 ||| 0#8 = 0#8 ∧ 0#8 ||| 0x80#8 = 0x80#8) := by
    grind
  have e : pad m 168 SHAKE_PAD = Seq.add m (Seq.new 150 fun i : Int =>
      (if i = 0 then 0x1f#8 else 0#8) ||| (if i = 149 then 0x80#8 else 0#8)) := by
    simp only [pad, h2, mod_ne (show ((168 : Nat) : Int) ≠ 0 by decide)]; rfl
  intro p
  have ep : p = _ := e
  have em : m = Seq.add [asU 8 (i % 256), asU 8 (i / 256)] seed := rfl
  clear_value p m
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, fun t ht => ?_⟩
  rw [ep, Seq.index_add2 _ _ (by omega) (by rw [Seq.len_new]; omega), Seq.index_new _ _ (by omega) (by omega),
    if_neg (by omega), if_neg (by omega)]; rfl

theorem row_lane0 (b0 b1 b2 b3 b4 b5 b6 b7 : u8) (y : BitVec 16) :
    (b0.setWidth 64 ||| b1.setWidth 64 <<< 8 ||| b2.setWidth 64 <<< 16 ||| b3.setWidth 64 <<< 24 ||| b4.setWidth 64 <<< 32 |||
      b5.setWidth 64 <<< 40 ||| b6.setWidth 64 <<< 48 ||| b7.setWidth 64 <<< 56) <<< 16 ||| y.setWidth 64 =
    (y.setWidth 8).setWidth 64 ||| ((y >>> 8).setWidth 8).setWidth 64 <<< 8 ||| b0.setWidth 64 <<< 16 ||| b1.setWidth 64 <<< 24 |||
      b2.setWidth 64 <<< 32 ||| b3.setWidth 64 <<< 40 ||| b4.setWidth 64 <<< 48 ||| b5.setWidth 64 <<< 56 := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  interval_cases j <;> simp

theorem row_lane2 (b0 b1 b2 b3 b4 b5 b6 b7 : u8) :
    (b0.setWidth 64 ||| b1.setWidth 64 <<< 8 ||| b2.setWidth 64 <<< 16 ||| b3.setWidth 64 <<< 24 ||| b4.setWidth 64 <<< 32 |||
      b5.setWidth 64 <<< 40 ||| b6.setWidth 64 <<< 48 ||| b7.setWidth 64 <<< 56) >>> 48 ||| 0x1f#64 <<< 16 =
    b6.setWidth 64 ||| b7.setWidth 64 <<< 8 ||| (0x1f#8).setWidth 64 <<< 16 ||| (0#8).setWidth 64 <<< 24 |||
      (0#8).setWidth 64 <<< 32 ||| (0#8).setWidth 64 <<< 40 ||| (0#8).setWidth 64 <<< 48 ||| (0#8).setWidth 64 <<< 56 := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  interval_cases j <;> simp

theorem lemma_row_state (seed : Seq u8) (i : u64) (s : Seq u64)
    (h1 : Seq.len seed = 16)
    (h2 : i.toNat < 65536)
    (h3 : Seq.len s = 25)
    (h4 : Seq.index s 0 = le64_at seed 0 <<< 16 ||| i)
    (h5 : Seq.index s 1 = le64_at seed 6)
    (h6 : Seq.index s 2 = le64_at seed 8 >>> 48 ||| 0x1f#64 <<< 16)
    (h7 : Seq.index s 20 = 0x8000000000000000#64)
    (h8 : ∀ (l : Int), 3 ≤ l ∧ l < 25 ∧ l ≠ 20 → (Seq.index s l).toNat = 0) :
    s = row_state seed (i.toNat : Int) := by
  obtain ⟨y, rfl⟩ : ∃ y : BitVec 16, i = y.setWidth 64 := ⟨i.setWidth 16, by bv_omega⟩
  have ey : (y.setWidth 64).toNat = y.toNat := by bv_omega
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := lemma_row_bytes seed ((y.setWidth 64).toNat : Int) h1
  unfold row_state
  generalize pad (row_input seed ((y.setWidth 64).toNat : Int)) 168 SHAKE_PAD = p at *
  have lo : Seq.index p 0 = y.setWidth 8 := by
    have := asU8_toNat (((y.setWidth 64).toNat : Int) % 256) (by omega) (by omega)
    rw [← p2] at this; bv_omega
  have hi : Seq.index p 1 = (y >>> 8).setWidth 8 := by
    have := asU8_toNat (((y.setWidth 64).toNat : Int) / 256) (by omega) (by omega)
    rw [← p3] at this; bv_omega
  have q (t : Int) (h : 2 ≤ t ∧ t < 18) : Seq.index p t = Seq.index seed (t - 2) := by
    rw [← p4 (t - 2) (by omega)]; congr 1; omega
  have hL : LANES.toNat = 25 := rfl
  unfold xor_block zero_lanes
  refine Seq.ext (by rw [h3, Seq.len_new, hL]) fun l l0 l1 => ?_
  rw [Seq.index_new _ _ l0 (by omega), Seq.index_new _ _ l0 (by omega), BitVec.zero_xor]
  by_cases c0 : l = 0
  · subst c0
    rw [if_pos (by omega), h4]
    simp only [le64_at, asU64_u8, Int.reduceMul, Int.reduceAdd, lo, hi, q 2, q 3, q 4, q 5, q 6, q 7, Int.reduceLE,
      Int.reduceLT, and_self, Int.reduceSub]
    exact row_lane0 ..
  by_cases c1 : l = 1
  · subst c1
    rw [if_pos (by omega), h5]
    simp only [le64_at, Int.reduceMul, Int.reduceAdd, q 8, q 9, q 10, q 11, q 12, q 13, q 14, q 15, Int.reduceLE,
      Int.reduceLT, and_self, Int.reduceSub]
  by_cases c2 : l = 2
  · subst c2
    rw [if_pos (by omega), h6]
    simp only [le64_at, asU64_u8, Int.reduceMul, Int.reduceAdd, q 16, q 17, p5, p7 19, p7 20, p7 21, p7 22, p7 23,
      Int.reduceLE, Int.reduceLT, and_self, Int.reduceSub]
    exact row_lane2 ..
  by_cases c3 : l = 20
  · subst c3
    rw [if_pos (by omega), h7]
    simp only [le64_at, asU64_u8, Int.reduceMul, Int.reduceAdd, p6, p7 160, p7 161, p7 162, p7 163, p7 164, p7 165, p7 166,
      Int.reduceLT, and_self]
    decide
  have z : Seq.index s l = 0#64 := BitVec.eq_of_toNat_eq (h8 l (by omega))
  rw [z]
  split
  · simp only [le64_at, asU64_u8]
    rw [p7 _ (by omega), p7 (_ + 1) (by omega), p7 (_ + 2) (by omega), p7 (_ + 3) (by omega), p7 (_ + 4) (by omega),
      p7 (_ + 5) (by omega), p7 (_ + 6) (by omega), p7 (_ + 7) (by omega)]
    decide
  · rfl

theorem lemma_row_output (seed : Seq u8) (i : Int) (len : Nat)
    (h1 : Seq.len seed = 16) :
    squeezed (row_state seed i) 168 len = shake128 (row_input seed i) len := by
  let m : Seq u8 := row_input seed i
  have h2 := lemma_pad_len m 168 (by grind [vd])
  have h3 := lemma_absorb_one_block zero_lanes (pad m 168 SHAKE_PAD) 168 (by omega) (by omega)
  have h4 := lemma_squeezed (row_state seed i) 168 len (by omega)
  grind [vd]

theorem lemma_holds_in_part (m : Seq u8) (from_ : Int) (part : Seq u8) (at_ : Int) (len : Nat)
    (h1 : 0 ≤ from_)
    (h2 : 0 ≤ at_)
    (h3 : at_ + (len : Int) ≤ (Seq.len part : Int))
    (h4 : from_ + (Seq.len part : Int) ≤ (Seq.len m : Int))
    (h5 : ∀ (t : Int), 0 ≤ t ∧ t < (Seq.len part : Int) → Seq.index m (from_ + t) = Seq.index part t) :
    holds_at m (from_ + at_) len (Seq.subrange part at_ (at_ + (len : Int))) := by
  let x : Seq u8 := Seq.subrange m (from_ + at_) (from_ + at_ + (len : Int))
  let y : Seq u8 := Seq.subrange part at_ (at_ + (len : Int))
  have h7 : ∀ (t : Int), 0 ≤ t ∧ t < (len : Int) → Seq.index x t = Seq.index y t := by
    intro t h6
    have h8 : Seq.index m (from_ + (at_ + t)) = Seq.index part (at_ + t) := by grind [holds_at]
    grind [holds_at]
  have h9 : x = y := by (apply Seq.ext <;> grind [vd, holds_at])
  grind [holds_at]

theorem lemma_holds_kept (before after : Seq u8) (lo hi at_ : Int) (len : Nat) (want : Seq u8)
    (h1 : holds_at before at_ len want)
    (h2 : Seq.len after = Seq.len before)
    (h3 : at_ + (len : Int) ≤ lo ∨ hi ≤ at_)
    (h4 : ∀ (t : Int), 0 ≤ t ∧ t < (Seq.len before : Int) ∧ ¬(lo ≤ t ∧ t < hi) → Seq.index after t = Seq.index before t) :
    holds_at after at_ len want := by
  have h5 : Seq.subrange after at_ (at_ + (len : Int)) = Seq.subrange before at_ (at_ + (len : Int)) := by (apply Seq.ext <;> grind [vd, holds_at])
  grind [holds_at]

theorem lemma_stored_entry (rows : Seq u8) (at_ : Int) (seed : Seq u8) (i : Int) (len n : Nat) (j : Int)
    (h1 : holds_at rows at_ len (shake128 (row_input seed i) len))
    (h2 : 2 * n ≤ len)
    (h3 : 0 ≤ j ∧ j < (n : Int)) :
    ((Seq.index rows (at_ + 2 * j)).toNat : Int) + 256 * ((Seq.index rows (at_ + 2 * j + 1)).toNat : Int) = (shake_matrix seed n) i j ∧
    (0 ≤ at_ ∧ at_ + (len : Int) ≤ (Seq.len rows : Int)) := by
  let m : Seq u8 := row_input seed i
  have h4 := lemma_prefix m 168 (2 * n) len (by omega) (by assumption)
  let long : Seq u8 := shake128 m len
  let short : Seq u8 := shake128 m (2 * n)
  have h5 : Seq.take long (2 * (n : Int)) = short := by assumption
  have h6 : Seq.index short (2 * j) = Seq.index long (2 * j) ∧ Seq.index short (2 * j + 1) = Seq.index long (2 * j + 1) := by grind [holds_at, shake_entry]
  have h7 : Seq.index (Seq.subrange rows at_ (at_ + (len : Int))) (2 * j) = Seq.index rows (at_ + 2 * j) := by grind [holds_at, shake_entry]
  have h8 : Seq.index (Seq.subrange rows at_ (at_ + (len : Int))) (2 * j + 1) = Seq.index rows (at_ + 2 * j + 1) := by grind [holds_at, shake_entry]
  refine ⟨?_, ?_⟩
  · grind [vd, holds_at, shake_entry]
  · grind [holds_at, shake_entry]

theorem rows_lemma_dot_ext (n : Nat) (x y x2 y2 : Int → Int)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → x k = x2 k)
    (h2 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → y k = y2 k) :
    dot n x y = dot n x2 y2 := by
  by_cases h3 : n > 0
  · have h4 := rows_lemma_dot_ext (asNat ((n : Int) - 1)) x y x2 y2 (by grind) (by grind)
    have h5 : x ((n : Int) - 1) = x2 ((n : Int) - 1) ∧ y ((n : Int) - 1) = y2 ((n : Int) - 1) := by grind
    grind [vd, vr]
  · grind [vd, vr]
termination_by n
decreasing_by all_goals vdec

theorem lemma_dot_split (m c : Nat) (x y x2 y2 : Int → Int)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < (c : Int) → x2 k = x ((m : Int) + k))
    (h2 : ∀ (k : Int), 0 ≤ k ∧ k < (c : Int) → y2 k = y ((m : Int) + k)) :
    dot (m + c) x y = dot m x y + dot c x2 y2 := by
  by_cases h3 : c > 0
  · let d : Nat := asNat ((c : Int) - 1)
    have h4 := lemma_dot_split m d x y x2 y2 (by grind) (by grind)
    have h5 : x2 (d : Int) = x ((m + d : Nat) : Int) ∧ y2 (d : Int) = y ((m + d : Nat) : Int) := by grind
    have h6 : dot (m + c) x y = dot (m + d) x y + x ((m + d : Nat) : Int) * y ((m + d : Nat) : Int) := by grind [vd, vr]
    have h7 : dot c x2 y2 = dot d x2 y2 + x2 (d : Int) * y2 (d : Int) := by grind [vd, vr]
    grind
  · grind [vd, vr]
termination_by c
decreasing_by all_goals vdec

theorem lemma_as_start (n : Nat) (a : Int → Int → Int) (st out : Seq u8) :
    is_as n a 0 0 st out := by
  grind [is_as]

theorem lemma_as_step (n : Nat) (a rows : Int → Int → Int) (first count : Nat) (st before part after : Seq u8)
    (h1 : is_as n a 0 first st before)
    (h2 : is_as n rows 0 count st part)
    (h3 : agrees n rows a (first : Int) count)
    (h4 : ∀ (t : Int), 0 ≤ t ∧ t < ((16 * first : Nat) : Int) → Seq.index after t = Seq.index before t)
    (h5 : ∀ (t : Int), 0 ≤ t ∧ t < ((16 * count : Nat) : Int) → Seq.index after (((16 * first : Nat) : Int) + t) = Seq.index part t) :
    is_as n a 0 (first + count) st after := by
  have h7 : ∀ (r k : Int), 0 ≤ r ∧ r < ((first + count : Nat) : Int) ∧ 0 ≤ k ∧ k < 8 → word after (8 * r + k) = dot n (fun (j : Int) => a (0 + r) j) (fun (j : Int) => word st (k * (n : Int) + j)) % 65536 := by
    intro r k h6
    by_cases h8 : r < (first : Int)
    · have h9 : word after (8 * r + k) = word before (8 * r + k) := by
        unfold word; rw [h4 _ (by omega), h4 _ (by omega)]
      grind [is_as, agrees]
    · let q : Int := r - (first : Int)
      let e : Int := 8 * q + k
      have h10 : Seq.index after (((16 * first : Nat) : Int) + 2 * e) = Seq.index part (2 * e) ∧ Seq.index after (((16 * first : Nat) : Int) + (2 * e + 1)) = Seq.index part (2 * e + 1) := ⟨h5 _ (by omega), h5 _ (by omega)⟩
      have h11 : word after (8 * r + k) = word part (8 * q + k) := by grind [vd, is_as, agrees]
      let x : Int → Int := fun (j : Int) => rows (0 + q) j
      let x2 : Int → Int := fun (j : Int) => a (0 + r) j
      let y : Int → Int := fun (j : Int) => word st (k * (n : Int) + j)
      have h13 : ∀ (j : Int), 0 ≤ j ∧ j < (n : Int) → x j = x2 j := by
        intro j h12
        have h14 : rows q j = a ((first : Int) + q) j := by grind [is_as, agrees]
        grind [is_as, agrees]
      have h15 := rows_lemma_dot_ext n x y x2 y (by assumption) (by omega)
      rw [h11, h2 q k (by omega)]; exact congrArg (· % 65536) h15
  assumption

theorem lemma_sa_start (tiled : Bool) (n : Nat) (a : Int → Int → Int) (s out : Seq u8)
    (h1 : n % 8 = 0)
    (h2 : Seq.len out = 16 * n)
    (h3 : ∀ (t : Int), 0 ≤ t ∧ t < (Seq.len out : Int) → Seq.index out t = 0#8) :
    sa_upto tiled n a 0 s out := by
  have h5 : ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) → word out (place tiled n k j) = dot 0 (fun (i : Int) => word s (k * (n : Int) + i)) (fun (i : Int) => a i j) % 65536 := by
    intro k j h4
    have h6 : j = 8 * (j / 8) + j % 8 ∧ n = 8 * (n / 8) ∧ j / 8 < ((n / 8 : Nat) : Int) := by omega
    have h7 := sums_lemma_index k j 8 n (by omega) (by omega)
    let e : Int := place tiled n k j
    have h8 : 0 ≤ e ∧ e < ((8 * n : Nat) : Int) := by grind [vd, sa_upto]
    have h9 : (Seq.index out (2 * e)).toNat = 0 ∧ (Seq.index out (2 * e + 1)).toNat = 0 := by grind [sa_upto]
    grind [vd, vr, sa_upto]
  assumption

theorem lemma_sa_step (tiled : Bool) (n : Nat) (a rows : Int → Int → Int) (first count : Nat) (s before after : Seq u8)
    (h1 : sa_upto tiled n a first s before)
    (h2 : adds_rows tiled n rows (first : Int) count s before after)
    (h3 : agrees n rows a (first : Int) count) :
    sa_upto tiled n a (first + count) s after := by
  have h5 : ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) → word after (place tiled n k j) = dot (first + count) (fun (i : Int) => word s (k * (n : Int) + i)) (fun (i : Int) => a i j) % 65536 := by
    intro k j h4
    let x : Int → Int := fun (i : Int) => word s (k * (n : Int) + i)
    let y : Int → Int := fun (i : Int) => a i j
    let f : Int := (first : Int)
    let x2 : Int → Int := fun (r : Int) => word s (k * (n : Int) + f + r)
    let y2 : Int → Int := fun (r : Int) => rows r j
    have h7 : ∀ (r : Int), 0 ≤ r ∧ r < (count : Int) → y2 r = y ((first : Int) + r) := by
      intro r h6
      have h8 : rows r j = a ((first : Int) + r) j := by grind [sa_upto, adds_rows, agrees]
      assumption
    have h9 := lemma_dot_split first count x y x2 y2 (by grind [sa_upto, adds_rows, agrees]) (by assumption)
    let u : Int := dot first x y
    let v : Int := dot count x2 y2
    have h10 : word before (place tiled n k j) = u % 65536 := by grind [sa_upto, adds_rows, agrees]
    have h11 : word after (place tiled n k j) = (u % 65536 + v) % 65536 := by grind [sa_upto, adds_rows, agrees]
    have h12 := Div.add_mod_mod v u 65536 (by omega)
    grind [sa_upto, adds_rows, agrees]
  assumption

theorem lemma_sa_end (tiled : Bool) (n : Nat) (a : Int → Int → Int) (s out : Seq u8)
    (h1 : sa_upto tiled n a n s out) :
    is_sa tiled n a s out := by
  assumption

end FrodoAsm.Verus.Kem
