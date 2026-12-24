import Proof.Arm.FrodoLeaf

/-!
# Sums of products of bytes in the lanes of `SDOT`

FrodoKEM's products with `SDOT` add signed products of bytes in lanes of 32 bits, of which the low
16 bits count (`low`). The lemmas give those bits after each instruction, the bytes that the
routines cut from entries of the matrix, the bytes that a load from the table has, and a product of
entries from the sums over the two bytes.
-/

namespace FrodoAsm.Arm.Term

open FrodoAsm.Frodo

/-- A byte with its sign, as a word of 16 bits. -/
abbrev sx (b : BitVec 8) : BitVec 16 := b.signExtend 16

/-- The low 16 bits of lane `j` of 32 bits. -/
def low (x : BitVec 128) (j : Nat) : BitVec 16 := (laneS x j).setWidth 16

/-! ## The sums -/

/-- `SDOT` by element `k`. -/
theorem low_sdot (k : Nat) (a b c : V) (j : Nat) (hj : j < 4) :
    low (FQ.sdot.eval k a b c) j =
      low a.q j + bsum 4 fun e => sx (laneB b.q (4 * j + e)) * sx (laneB c.q (4 * k + e)) := by
  simp only [low, FQ.laneS_sdot k a b c j hj, dot4_lanes, ofInt_sdot4, lo_add, lo_mul,
    lo_signExtend, bsum_four]

/-- A vector of zeros. -/
theorem movi_zero (k : Nat) (b c : V) : FQ.movi.eval k ⟨0#64, 0#128⟩ b c = 0#128 := rfl

/-- The sums start at zero. -/
theorem low_zero (j : Nat) : low 0#128 j = 0#16 := by simp [low]

/-- A lane of zeros. -/
theorem lane8_zero (j : Nat) : lane8 0#128 j = 0#16 := by simp

/-- The sums over the high bytes, moved up by a byte. -/
theorem low_shl32 (a b c : V) (j : Nat) (hj : j < 4) :
    low (FQ.shl32.eval 8 a b c) j = 256#16 * low a.q j := by
  rw [low, FQ.laneS_shl32 8 a b c j hj, lo_shiftLeft, shiftLeft_eight, low]

/-- The sums of two vectors, one vector after the other. -/
theorem lane8_uzp1h_low (k : Nat) (a b c : V) (j : Nat) (hj : j < 8) :
    lane8 (FQ.uzp1h.eval k a b c) j = if j < 4 then low a.q j else low b.q (j - 4) := by
  rw [FQ.lane8_uzp1h k a b c j hj, lane8_even, lane8_even, low, low]

/-- The sums of two vectors in turn. -/
theorem lane8_trn1h_low (k : Nat) (a b c : V) (j : Nat) (hj : j < 8) :
    lane8 (FQ.trn1h.eval k a b c) j = if j % 2 = 0 then low a.q (j / 2) else low b.q (j / 2) := by
  rw [FQ.lane8_trn1h k a b c j hj, low, low, ← lane8_even, ← lane8_even]
  split
  · rw [show 2 * (j / 2) = j by omega]
  · rw [show 2 * (j / 2) = j - 1 by omega]

/-! ## The bytes of entries -/

/-- The low byte of a lane of 16 bits. -/
theorem laneB_even (x : BitVec 128) (j : Nat) : laneB x (2 * j) = lo8 (lane8 x j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show 8 * (2 * j) = 16 * j by omega, show i < 16 by omega]

/-- The high byte of a lane of 16 bits. -/
theorem laneB_odd (x : BitVec 128) (j : Nat) : laneB x (2 * j + 1) = hi8 (lane8 x j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show 8 * (2 * j + 1) + i = 16 * j + (8 + i) by omega, show 8 + i < 16 by omega]

/-- The low bytes of the sixteen entries of two vectors. -/
theorem laneB_uzp1b_lo (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.uzp1b.eval k a b c) j = lo8 (if j < 8 then lane8 a.q j else lane8 b.q (j - 8)) := by
  rw [FQ.laneB_uzp1b k a b c j hj, laneB_even, laneB_even]
  split <;> rfl

/-- The high bytes of the sixteen entries of two vectors. -/
theorem laneB_uzp2b_hi (k : Nat) (a b c : V) (j : Nat) (hj : j < 16) :
    laneB (FQ.uzp2b.eval k a b c) j = hi8 (if j < 8 then lane8 a.q j else lane8 b.q (j - 8)) := by
  rw [FQ.laneB_uzp2b k a b c j hj, laneB_odd, laneB_odd]
  split <;> rfl

/-- The low bytes of entry `t` of two vectors, side by side. -/
theorem laneB_trn1b_lo (k : Nat) (a b c : V) (t e : Nat) (ht : t < 8) (he : e < 2) :
    laneB (FQ.trn1b.eval k a b c) (2 * t + e) = lo8 (lane8 (if e = 0 then a.q else b.q) t) := by
  rw [FQ.laneB_trn1b k a b c _ (by omega), ← laneB_even]
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · rw [ite_eq_left (by omega), ite_eq_left rfl, Nat.add_zero]
  · rw [ite_eq_right (by omega), ite_eq_right (by decide), Nat.add_sub_cancel]

/-- The high bytes of entry `t` of two vectors, side by side. -/
theorem laneB_trn2b_hi (k : Nat) (a b c : V) (t e : Nat) (ht : t < 8) (he : e < 2) :
    laneB (FQ.trn2b.eval k a b c) (2 * t + e) = hi8 (lane8 (if e = 0 then a.q else b.q) t) := by
  rw [FQ.laneB_trn2b k a b c _ (by omega), ← laneB_odd]
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · rw [ite_eq_left (by omega), ite_eq_left rfl, Nat.add_zero]
  · rw [ite_eq_right (by omega), ite_eq_right (by decide)]

/-- The pairs of bytes at the even places of two vectors, side by side. -/
theorem laneB_trn1h_pairs (k : Nat) (a b c : V) (l e : Nat) (hl : l < 4) (he : e < 4) :
    laneB (FQ.trn1h.eval k a b c) (4 * l + e) =
      laneB (if e < 2 then a.q else b.q) (2 * (2 * l) + e % 2) := by
  rw [FQ.laneB_trn1h k a b c _ (by omega)]
  by_cases h : e < 2
  · rw [ite_eq_left (by omega), ite_eq_left h, show 2 * (2 * l) + e % 2 = 4 * l + e by omega]
  · rw [ite_eq_right (by omega), ite_eq_right h, show 2 * (2 * l) + e % 2 = 4 * l + e - 2 by omega]

/-- The pairs of bytes at the odd places of two vectors, side by side. -/
theorem laneB_trn2h_pairs (k : Nat) (a b c : V) (l e : Nat) (hl : l < 4) (he : e < 4) :
    laneB (FQ.trn2h.eval k a b c) (4 * l + e) =
      laneB (if e < 2 then a.q else b.q) (2 * (2 * l + 1) + e % 2) := by
  rw [FQ.laneB_trn2h k a b c _ (by omega)]
  by_cases h : e < 2
  · rw [ite_eq_left (by omega), ite_eq_left h, show 2 * (2 * l + 1) + e % 2 = 4 * l + e + 2 by omega]
  · rw [ite_eq_right (by omega), ite_eq_right h, show 2 * (2 * l + 1) + e % 2 = 4 * l + e by omega]

/-- The term that has, in lane `l` of 32 bits, the low bytes (or the high bytes) of entry
`2 * l + odd` of the four vectors `r 0` to `r 3`. -/
def column4 (high : Bool) (odd : Nat) (r : Nat → T) : T :=
  .opq (if odd = 0 then .trn1h else .trn2h) 0
    (.opq (if high then .trn2b else .trn1b) 0 (r 0) (r 1) (.c 0))
    (.opq (if high then .trn2b else .trn1b) 0 (r 2) (r 3) (.c 0)) (.c 0)

/-- The bytes of `column4`. -/
theorem laneB_column4 (e : Env) (high : Bool) (odd : Nat) (r : Nat → T) (l i : Nat) (ho : odd < 2)
    (hl : l < 4) (hi : i < 4) :
    laneB ((column4 high odd r).eval e).q (4 * l + i) =
      (if high then hi8 else lo8) (lane8 ((r i).eval e).q (2 * l + odd)) := by
  have h0 : 2 * l < 8 := by omega
  have h1 : 2 * l + 1 < 8 := by omega
  obtain rfl | rfl : odd = 0 ∨ odd = 1 := by omega
  all_goals obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals cases high
  all_goals
    simp (disch := first | assumption | decide) only [column4, T.eval, Nat.reduceEqDiff,
      Bool.false_eq_true, ↓reduceIte, laneB_trn1h_pairs, laneB_trn2h_pairs, Nat.reduceLT,
      Nat.reduceMod, laneB_trn1b_lo, laneB_trn2b_hi]
  all_goals rfl

/-! ## Loads -/

/-- A byte of a load of sixteen bytes from an array. -/
theorem laneB_load (a : BitVec 64) (m : Memory) {len off j : Nat} (hj : j < 16)
    (h : off + 16 ≤ len) :
    laneB (load128 (a + BitVec.ofNat 64 off) m) j =
      nth (off + j) (load_list a len m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have hb := getLsbD_load (n := 128) (k := 16) (a + BitVec.ofNat 64 off) m (z := 8 * j + z)
    (by omega) (by omega)
  rw [show (8 * j + z) / 8 = j by omega, show (8 * j + z) % 8 = z by omega,
    add_ofNat_add_ofNat] at hb
  rw [nth_load_list a m (by omega), ← hb]
  simp [hz, load128_def]

/-- A lane of a load of eight entries of an array. -/
theorem lane8_load_w16 (a : BitVec 64) (m : Memory) {len off i t : Nat} (ht : t < 8)
    (hoff : off = 2 * i) (h : off + 16 ≤ len) :
    lane8 (load128 (a + BitVec.ofNat 64 off) m) t =
      w16 (load_list a len m) (i + t) := by
  subst hoff
  rw [lane8, bits_at, BitVec.setWidth_eq]
  exact lane16_load (N := 128) (K := 16) a m rfl (by omega) (by omega)

/-- A lane of a load of eight entries of a stored row. -/
theorem lane8_load_stored (a : BitVec 64) (m : Memory) {len off stride r j t : Nat} (ht : t < 8)
    (hoff : off = r * stride + 2 * j) (h : off + 16 ≤ len) :
    lane8 (load128 (a + BitVec.ofNat 64 off) m) t =
      stored16 (load_list a len m) stride r (j + t) := by
  subst hoff
  rw [stored16_read a m (by omega), lane8, bits_at, BitVec.setWidth_eq,
    show 16 * t = 8 * (2 * t) by omega, load128_def,
    extract_load (N := 128) (K := 16) (k := 2) _ m (2 * t) rfl rfl (by omega), add_ofNat_add_ofNat,
    Nat.mul_add, Nat.add_assoc]
  rfl

/-- What the routines assume of the table at `a` and of the matrix `s` that it holds. -/
structure Operand (a : BitVec 64) (m : Memory) (s : List (BitVec 8)) (n : Nat) : Prop where
  len : s.length = 16 * n
  small : all_small s
  holds : holds_operand .Dot (load_list a (32 * n + 256) m) s n

/-- The sixteen bytes of the table for columns `4 * q` to `4 * q + 3` and rows `4 * c` to
`4 * c + 3` of the matrix are its entries. -/
theorem Operand.byte {a : BitVec 64} {m : Memory} {s : List (BitVec 8)} {n : Nat}
    (h : Operand a m s n) {off q c k e : Nat} (hoff : off = 128 * q + 64 + 16 * c)
    (hq : 4 * q + 4 ≤ n) (hc : c < 2) (hk : k < 4) (he : e < 4) :
    sx (laneB (load128 (a + BitVec.ofNat 64 off) m) (4 * k + e)) =
      w16 s ((4 * c + k) * n + (4 * q + e)) := by
  have hb := (holds_operand_dot.1 h.holds).1 (4 * c + k) (4 * q + e) (by omega) (by omega)
  have hle : (4 * c + k) * n ≤ 7 * n := Nat.mul_le_mul_right n (by omega)
  have hlen := h.len
  rw [laneB_load (len := 32 * n + 256) a m (by omega) (by omega),
    show off + (4 * k + e) = 128 * ((4 * q + e) / 4) + 64 + 4 * (4 * c + k) + (4 * q + e) % 4 by
      omega, hb]
  exact fits8_of_all_small h.small (by omega)

/-- The last sixteen bytes of the table have 128 times the sum of each row of the matrix. -/
theorem Operand.sums {a : BitVec 64} {m : Memory} {s : List (BitVec 8)} {n : Nat}
    (h : Operand a m s n) {k : Nat} (hk : k < 8) :
    lane8 (load128 (a + BitVec.ofNat 64 (32 * n + 240)) m) k =
      128#16 * bsum n fun i => w16 s (k * n + i) := by
  rw [lane8_load_w16 (len := 32 * n + 256) (i := 16 * n + 120) a m hk (by omega) (by omega)]
  exact (holds_operand_dot.1 h.holds).2 k hk

/-- An array that the call does not write is as it was at the entry. -/
theorem Apart.unwritten_list {ts : List Top} {pc : BitVec 64} {n : Nat} (ha : Apart ts pc n)
    {m0 m : Memory} (hm : agrees_outside (writable ts) m0 m) {i : Nat} (hi : i < ts.length)
    (hw : (top ts i).w = false) :
    load_list (top ts i).addr (top ts i).len m =
      load_list (top ts i).addr (top ts i).len m0 := by
  have h := ha.unwritten hm hi hw (off := 0) (len := (top ts i).len) (by omega)
  rw [BitVec.add_zero] at h
  rw [load_list_def, load_list_def, h]

/-- The low half of a vector that a load of eight bytes leaves. -/
theorem half_zx (x : BitVec 64) : (bits_at (zero_ext x : BitVec 128) 0 64 : BitVec 64) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < 128 by omega]

/-! ## A product from the sums over the two bytes -/

/-- The signed low byte of an entry, or the signed high byte of the sum of the entry and 128. -/
def piece (high : Bool) (a : BitVec 16) : BitVec 16 :=
  if high then sx (hi8 (a + 128#16)) else sx (lo8 a)

/-- A sum of products from the sums over the two pieces of the entries. -/
theorem bsum_pieces (n : Nat) (a s : Nat → BitVec 16) :
    bsum n (fun j => a j * s j) =
      bsum n (fun j => piece false (a j) * s j) +
        256#16 * bsum n fun j => piece true (a j) * s j := by
  rw [mul_bsum, ← bsum_add_distrib]
  refine bsum_congr fun j _ => ?_
  rw [← BitVec.mul_assoc, ← BitVec.add_mul]
  exact congrArg (· * s j) (split_round (a j))

/-- A sum of products with the factors in the other order. -/
theorem bsum_mul_comm (n : Nat) (a s : Nat → BitVec 16) :
    bsum n (fun j => a j * s j) = bsum n fun j => s j * a j :=
  bsum_congr fun _ _ => BitVec.mul_comm _ _

/-- The term of the four vectors of sums of a row joined: `l0` and `l1` over the low bytes, `h0`
and `h1` over the high bytes, and a vector `d` that is added. -/
def join4 (l0 l1 h0 h1 d : T) : T :=
  .opq .add16 0 (.opq .add16 0 (.opq .uzp1h 0 l0 l1 (.c 0)) d (.c 0))
    (.opq .shl16 8 (.opq .uzp1h 0 h0 h1 (.c 0)) (.c 0) (.c 0)) (.c 0)

/-- The lanes of `join4`. -/
theorem lane8_join4 (e : Env) (l h : Nat → T) (d : T) (k : Nat) (hk : k < 8) :
    lane8 ((join4 (l 0) (l 1) (h 0) (h 1) d).eval e).q k =
      low ((l (k / 4)).eval e).q (k % 4) + lane8 (d.eval e).q k +
        256#16 * low ((h (k / 4)).eval e).q (k % 4) := by
  simp only [join4, T.eval, FQ.lane8_add16 _ _ _ _ k hk, FQ.lane8_shl16 _ _ _ _ k hk,
    lane8_uzp1h_low _ _ _ _ k hk, shiftLeft_eight]
  by_cases h4 : k < 4
  · rw [ite_eq_left h4, ite_eq_left h4, show k / 4 = 0 by omega, show k % 4 = k by omega]
  · rw [ite_eq_right h4, ite_eq_right h4, show k / 4 = 1 by omega, show k % 4 = k - 4 by omega]

end FrodoAsm.Arm.Term
