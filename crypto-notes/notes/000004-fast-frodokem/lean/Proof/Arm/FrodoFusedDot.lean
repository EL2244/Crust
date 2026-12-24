import Proof.Arm.Regions
import Proof.Arm.FrodoDot
import Proof.Arm.FrodoFused

/-!
# The vector registers of the two fused routines with `SDOT`

What a body of `as_dot` and of `sa_dot` leaves in the vector registers, as a function of what it
finds and loads. Each function is written once, over terms and over words (`Alg`), and the lemmas
`_eval` are that the value of the term is the word. The lemmas `_value` give the lanes of the
output as the sums of the contracts.
-/

namespace FrodoAsm.Arm.Fused

open Term FrodoAsm.Frodo

/-- The operations of 128 bits on terms or on words, and the operand that is not used. -/
structure Alg (α : Type) where
  op : FQ → Nat → α → α → α → α
  z : α

/-- On terms. -/
def tA : Alg T := ⟨.opq, .c 0⟩

/-- On words. -/
def vA : Alg (BitVec 128) := ⟨fun f k a b c => f.eval k ⟨0#64, a⟩ ⟨0#64, b⟩ ⟨0#64, c⟩, 0#128⟩

/-- The operation reads no word of 64 bits. -/
def wideOnly : FQ → Bool
  | .zx | .dupxh | .dupxd | .insd | .movi => false
  | _ => true

private theorem eval_op (e : Env) (f : FQ) (k : Nat) (a b c : T) (h : wideOnly f = true) :
    ((tA.op f k a b c).eval e).q = vA.op f k (a.eval e).q (b.eval e).q (c.eval e).q := by
  cases f <;> first | exact absurd h (by decide) | simp only [tA, vA, T.eval, FQ.eval]

private theorem eval_z (e : Env) : (tA.z.eval e).q = vA.z := by rfl

private theorem eval_ite (e : Env) (p : Prop) [Decidable p] (a b : T) :
    ((if p then a else b).eval e).q = if p then (a.eval e).q else (b.eval e).q := by
  split <;> rfl

section
variable {α : Type} (A : Alg α)

/-- An operation of two operands. -/
def Alg.two (f : FQ) (a b : α) : α := A.op f 0 a b A.z

/-- `AESE` and `AESMC`. -/
def Alg.rnd (x k : α) : α := A.two .aesmc (A.two .aese x k) A.z

/-- Two rounds of AES on an input. -/
def Alg.pre (k : Nat → α) (x : α) : α := A.two .eor (A.rnd (A.rnd x (k 0)) (k 1)) (k 2)

/-- Rounds 3 to 10 on the sum of `f` and `g`, before the last key. -/
def Alg.aes (f g k3 k4 k5 k6 k7 k8 k9 : α) : α :=
  A.two .aese (A.rnd (A.rnd (A.rnd (A.rnd (A.rnd (A.rnd (A.rnd f g) k3) k4) k5) k6) k7) k8) k9

/-- Block `t` of the four that a body multiplies. -/
def Alg.blk (r : Nat → α) (t : Nat) : α := A.two .eor (r (16 + t)) (r 25)

/-- The low or the high bytes of the words of two blocks. -/
def Alg.uzp (h : Nat) (a b : α) : α := if h = 0 then A.two .uzp1b a b else A.two .uzp2b a b

/-- Byte `h` of the words of four blocks, of the even or of the odd columns. -/
def Alg.cols (r : Nat → α) (h p : Nat) : α :=
  let b := fun t => if h = 0 then A.two .trn1b (A.blk r t) (A.blk r (t + 1))
    else A.two .trn2b (A.blk r t) (A.blk r (t + 1))
  if p = 0 then A.two .trn1h (b 0) (b 2) else A.two .trn2h (b 0) (b 2)

/-- The cell at byte `80 + 16 * j` of the frame of `as_dot`. -/
def Alg.asFrame (k x : Nat → α) (c : α) (j : Nat) : α :=
  if j < 3 then k (7 + j) else if j = 3 then A.two .eor (k 10) c else A.pre k (x (j - 6))

/-- The registers of `as_dot` after the setup. -/
def Alg.asInit (k fr : Nat → α) (zero g : α) (i : Nat) : α :=
  if i < 16 then zero
  else if i < 20 then A.aes (fr (i - 10)) g (k 3) (k 4) (k 5) (k 6) (fr 0) (fr 1) (fr 2)
  else if i = 25 then fr 3 else k (i - 23)

/-- The registers after a body of `as_dot`. -/
def Alg.asStep (fr tb r : Nat → α) (i : Nat) : α :=
  if i < 16 then
    let p := A.uzp (i / 2 % 2) (A.blk r (i / 8 * 2)) (A.blk r (i / 8 * 2 + 1))
    A.op .sdot (2 * (i / 4 % 2) + 1) (A.op .sdot (2 * (i / 4 % 2)) (r i) (tb (64 + 16 * (i % 2))) p)
      (tb (192 + 16 * (i % 2))) p
  else if i < 20 then
    A.aes (fr (i - 10)) (tb 256) (r 26) (r 27) (r 28) (r 29) (fr 0) (fr 1) (fr 2)
  else if i = 25 then fr 3 else r i

/-- Row `t` of the output of `as_dot`. -/
def Alg.asOut (c : α) (r : Nat → α) (t : Nat) : α :=
  A.two .add16 (A.two .add16 (A.two .uzp1h (r (4 * t)) (r (4 * t + 1))) c)
    (A.op .shl16 8 (A.two .uzp1h (r (4 * t + 2)) (r (4 * t + 3))) A.z A.z)

/-- The cell at byte `80 + 16 * j` of the frame of `sa_dot`. -/
def Alg.saFrame (k : Nat → α) (c : α) (j : Nat) : α :=
  if j < 2 then k (3 + j) else A.two .eor (k 10) c

/-- The registers of `sa_dot` after the setup. -/
def Alg.saInit (k fr tb : Nat → α) (zero x : α) (i : Nat) : α :=
  if i < 16 then zero
  else if i < 20 then
    A.aes (tb (16 * (i - 16))) (A.pre k x) (fr 0) (fr 1) (k 5) (k 6) (k 7) (k 8) (k 9)
  else if i = 23 then A.pre k x else if i = 25 then fr 2 else k (i - 21)

/-- The registers after a body of `sa_dot`. -/
def Alg.saStep (fr tb r : Nat → α) (i : Nat) : α :=
  if i < 16 then A.op .sdot (i / 2 % 4) (r i) (A.cols r 1 (i % 2)) (tb (64 + 16 * (i / 8)))
  else if i < 20 then
    A.aes (tb (128 + 16 * (i - 16))) (r 23) (fr 0) (fr 1) (r 26) (r 27) (r 28) (r 29) (r 30)
  else if i = 25 then fr 2 else r i

/-- The sums after a pass of the loop of `sa_dot` over the low bytes. -/
def Alg.lowStep (tb r : Nat → α) (i : Nat) : α :=
  A.op .sdot (i / 2 % 4)
    (A.op .sdot (i / 2 % 4) (r i) (tb (96 + 16 * (i % 2))) (tb (64 + 16 * (i / 8))))
    (tb (224 + 16 * (i % 2))) (tb (192 + 16 * (i / 8)))

/-- Row `k` of the output of `sa_dot`. -/
def Alg.saOut (c : α) (r : Nat → α) (k : Nat) : α :=
  A.two .add16 (A.two .trn1h (r (2 * k)) (r (2 * k + 1))) (A.op .duph k c A.z A.z)

end

/-! ## The values of the terms -/

section
variable {e : Env} {k x fr tb r : Nat → T} {k' x' fr' tb' r' : Nat → BitVec 128} {c g z : T}
  {i : Nat}

/-- The proof that a function on terms has the value of the function on words. -/
local macro "values" h:ident* : tactic =>
  `(tactic| simp (disch := first | decide | omega) only [Alg.two, Alg.rnd, Alg.pre, Alg.aes,
    Alg.blk,
    Alg.uzp, Alg.cols, Alg.asFrame, Alg.asInit, Alg.asStep, Alg.asOut, Alg.saFrame, Alg.saInit,
    Alg.saStep, Alg.lowStep, Alg.saOut, eval_ite, eval_op, eval_z, $[$h:ident],*])

/-- The value of `asFrame`. -/
theorem asFrame_eval (hk : ∀ j, j ≤ 10 → ((k j).eval e).q = k' j)
    (hx : ∀ j, j < 4 → ((x j).eval e).q = x' j) (hi : i < 10) :
    ((tA.asFrame k x c i).eval e).q = vA.asFrame k' x' (c.eval e).q i := by
  values hk hx

/-- The value of `asInit`. -/
theorem asInit_eval (hk : ∀ j, j ≤ 10 → ((k j).eval e).q = k' j)
    (hf : ∀ j, j < 10 → ((fr j).eval e).q = fr' j) (hi : i < 20 ∨ 25 ≤ i ∧ i < 30) :
    ((tA.asInit k fr z g i).eval e).q = vA.asInit k' fr' (z.eval e).q (g.eval e).q i := by
  values hk hf

/-- The value of `asStep`. -/
theorem asStep_eval (hf : ∀ j, j < 4 ∨ 6 ≤ j ∧ j < 10 → ((fr j).eval e).q = fr' j)
    (ht : ∀ o, o ≤ 256 → ((tb o).eval e).q = tb' o)
    (hr : ∀ j, j < 20 ∨ 25 ≤ j ∧ j < 30 → ((r j).eval e).q = r' j)
    (hi : i < 20 ∨ 25 ≤ i ∧ i < 30) :
    ((tA.asStep fr tb r i).eval e).q = vA.asStep fr' tb' r' i := by
  values hf ht hr

/-- The value of `asOut`. -/
theorem asOut_eval (hr : ∀ j, j < 16 → ((r j).eval e).q = r' j) (hi : i < 4) :
    ((tA.asOut c r i).eval e).q = vA.asOut (c.eval e).q r' i := by
  values hr

/-- The value of `saFrame`. -/
theorem saFrame_eval (hk : ∀ j, j ≤ 10 → ((k j).eval e).q = k' j) :
    ((tA.saFrame k c i).eval e).q = vA.saFrame k' (c.eval e).q i := by
  values hk

/-- The value of `saInit`. -/
theorem saInit_eval (hk : ∀ j, j ≤ 10 → ((k j).eval e).q = k' j)
    (hf : ∀ j, j < 3 → ((fr j).eval e).q = fr' j)
    (ht : ∀ o, o ≤ 48 → ((tb o).eval e).q = tb' o)
    (hi : i < 20 ∨ i = 23 ∨ 25 ≤ i ∧ i < 31) :
    ((tA.saInit k fr tb z g i).eval e).q = vA.saInit k' fr' tb' (z.eval e).q (g.eval e).q i := by
  values hk hf ht

/-- The value of `cols`. -/
theorem cols_eval (hr : ∀ j, j < 20 ∨ j = 23 ∨ 25 ≤ j ∧ j < 31 → ((r j).eval e).q = r' j)
    (h p : Nat) : ((tA.cols r h p).eval e).q = vA.cols r' h p := by
  values hr

/-- The value of `saStep`. -/
theorem saStep_eval (hf : ∀ j, j < 3 → ((fr j).eval e).q = fr' j)
    (ht : ∀ o, 64 ≤ o ∧ o ≤ 80 ∨ 128 ≤ o ∧ o ≤ 176 → ((tb o).eval e).q = tb' o)
    (hr : ∀ j, j < 20 ∨ j = 23 ∨ 25 ≤ j ∧ j < 31 → ((r j).eval e).q = r' j)
    (hi : i < 20 ∨ i = 23 ∨ 25 ≤ i ∧ i < 31) :
    ((tA.saStep fr tb r i).eval e).q = vA.saStep fr' tb' r' i := by
  values hf ht hr

/-- The value of `lowStep`. -/
theorem lowStep_eval (ht : ∀ o, o % 16 = 0 → 64 ≤ o % 128 → o < 256 → ((tb o).eval e).q = tb' o)
    (hr : ∀ j, j < 16 → ((r j).eval e).q = r' j) (hi : i < 16) :
    ((tA.lowStep tb r i).eval e).q = vA.lowStep tb' r' i := by
  values ht hr

/-- The value of `saOut`. -/
theorem saOut_eval (hr : ∀ j, j < 16 → ((r j).eval e).q = r' j) (hi : i < 8) :
    ((tA.saOut c r i).eval e).q = vA.saOut (c.eval e).q r' i := by
  values hr

end

/-! ## Lanes -/

/-- The number 128 in each lane of 16 bits. -/
def c80 : BitVec 128 := replicate_to 128#16

/-- The term of `c80`. -/
def c80T : T := .opq .dupxh 0 (.c 128) (.c 0) (.c 0)

/-- The term of zero. -/
def zeroT : T := .opq .movi 0 (.c 0) (.c 0) (.c 0)

/-- The block whose low half is a word of 64 bits. -/
def inT (x : T) : T := .opq .insd 0 zeroT x (.c 0)

/-- The value of `c80T`. -/
theorem c80T_eval (e : Env) : (c80T.eval e).q = c80 := by
  show replicate_to (zero_ext (BitVec.ofNat 64 128) : BitVec 16) = c80
  decide +kernel

/-- The value of `zeroT`. -/
theorem zeroT_eval (e : Env) : (zeroT.eval e).q = 0#128 := by
  show glue 0#64 0#64 = 0#128
  decide

/-- The value of `inT`. -/
theorem inT_eval (e : Env) {x : T} {n : Nat} (hn : n < 2 ^ 64)
    (h : (x.eval e).x = BitVec.ofNat 64 n) : ((inT x).eval e).q = BitVec.ofNat 128 n := by
  refine laneD_ext fun j hj => ?_
  have := FQ.laneD_insd 0 (by decide) (zeroT.eval e) (x.eval e) ((T.c 0).eval e) j hj
  refine this.trans ?_
  rw [h, zeroT_eval]
  apply BitVec.eq_of_toNat_eq
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals
    simp [laneD, bits_at, Nat.shiftRight_eq_div_pow]
    try omega

/-- Byte `h` of a word as the routines multiply it. -/
def half (h : Nat) (a : BitVec 16) : BitVec 8 := if h = 0 then lo8 a ^^^ 0x80#8 else hi8 a

private theorem laneB_c80 (b : BitVec 128) {t h : Nat} (ht : t < 8) (hh : h < 2) :
    laneB (b ^^^ c80) (2 * t + h) = half h (b.extractLsb' (16 * t) 16) := by
  have hc : ∀ t, t < 8 → laneB c80 (2 * t + 0) = 0x80#8 ∧ laneB c80 (2 * t + 1) = 0#8 := by
    decide +kernel
  rw [laneB, show ∀ p, (bits_at (b ^^^ c80) p 8 : BitVec 8) = bits_at b p 8 ^^^ bits_at c80 p 8 from
    fun p => BitVec.eq_of_getLsbD_eq fun z hz => by simp [hz]]
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  · rw [show bits_at c80 _ _ = _ from (hc t ht).1, half, ite_eq_left rfl]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    simp [hz, show z < 16 by omega, show 8 * (2 * t) = 16 * t by omega]
  · rw [show bits_at c80 _ _ = _ from (hc t ht).2, half, ite_eq_right (by decide), BitVec.xor_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    simp [hz, show 8 + z < 16 by omega, show 8 * (2 * t + 1) + z = 16 * t + (8 + z) by omega]

private theorem laneS_sdot (k : Nat) (a b c : BitVec 128) {l : Nat} (hl : l < 4) :
    laneS (vA.op .sdot k a b c) l =
      laneS a l + bsum 4 fun e => mul_ss (laneB b (4 * l + e)) (laneB c (4 * k + e)) := by
  rw [bsum_four, ← ofInt_sdot4, ← dot4_lanes]
  exact FQ.laneS_sdot k _ _ _ l hl

private theorem v_add (a b : BitVec 128) {j : Nat} (hj : j < 8) :
    lane8 (vA.two .add16 a b) j = lane8 a j + lane8 b j :=
  FQ.lane8_add16 0 ⟨0#64, a⟩ ⟨0#64, b⟩ ⟨0#64, 0#128⟩ j hj

private theorem v_shl (a : BitVec 128) {j : Nat} (hj : j < 8) :
    lane8 (vA.op .shl16 8 a vA.z vA.z) j = lane8 a j <<< 8 :=
  FQ.lane8_shl16 8 ⟨0#64, a⟩ ⟨0#64, 0#128⟩ ⟨0#64, 0#128⟩ j hj

private theorem v_dup (a : BitVec 128) (k : Nat) {j : Nat} (hj : j < 8) :
    lane8 (vA.op .duph k a vA.z vA.z) j = lane8 a k :=
  FQ.lane8_duph k ⟨0#64, a⟩ ⟨0#64, 0#128⟩ ⟨0#64, 0#128⟩ j hj

private theorem v_uzp (a b : BitVec 128) {j : Nat} (hj : j < 8) :
    lane8 (vA.two .uzp1h a b) j = if j < 4 then lane8 a (2 * j) else lane8 b (2 * (j - 4)) :=
  FQ.lane8_uzp1h 0 ⟨0#64, a⟩ ⟨0#64, b⟩ ⟨0#64, 0#128⟩ j hj

private theorem v_trn (a b : BitVec 128) {j : Nat} (hj : j < 8) :
    lane8 (vA.two .trn1h a b) j = if j % 2 = 0 then lane8 a j else lane8 b (j - 1) :=
  FQ.lane8_trn1h 0 ⟨0#64, a⟩ ⟨0#64, b⟩ ⟨0#64, 0#128⟩ j hj

private theorem v_up (a : BitVec 128) {j : Nat} (hj : j < 4) :
    laneS (vA.op .shl32 8 a 0#128 0#128) j = laneS a j <<< 8 :=
  FQ.laneS_shl32 8 ⟨0#64, a⟩ ⟨0#64, 0#128⟩ ⟨0#64, 0#128⟩ j hj

private theorem laneB_uzp {h j : Nat} (hh : h < 2) (hj : j < 16) (a b : BitVec 128) :
    laneB (vA.uzp h a b) j = if j < 8 then laneB a (2 * j + h) else laneB b (2 * (j - 8) + h) := by
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  · exact FQ.laneB_uzp1b 0 ⟨0#64, a⟩ ⟨0#64, b⟩ ⟨0#64, 0#128⟩ j hj
  · exact FQ.laneB_uzp2b 0 ⟨0#64, a⟩ ⟨0#64, b⟩ ⟨0#64, 0#128⟩ j hj

private theorem laneB_cols (r : Nat → BitVec 128) {h p l e : Nat} (hh : h < 2) (hp : p < 2)
    (hl : l < 4) (he : e < 4) :
    laneB (vA.cols r h p) (4 * l + e) = laneB (vA.blk r e) (2 * (2 * l + p) + h) := by
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  all_goals obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  all_goals obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  all_goals
    unfold Alg.cols
    generalize vA.blk r = b
    simp (disch := decide) only [Alg.two, vA, FQ.laneB_trn1b, FQ.laneB_trn2b,
      FQ.laneB_trn1h, FQ.laneB_trn2h, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv,
      Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte]

private theorem aes_eq (k : Nat → BitVec 128) (f g c : BitVec 128) :
    vA.two .eor (vA.aes f g (k 3) (k 4) (k 5) (k 6) (k 7) (k 8) (k 9)) (vA.two .eor (k 10) c) =
      aes_tail k (f ^^^ g) ^^^ c := by
  simp only [aes_tail_aese, BitVec.xor_assoc, Alg.aes, Alg.rnd, Alg.two, vA, FQ.eval]

private theorem pre_eq (k : Nat → BitVec 128) (x : BitVec 128) : vA.pre k x = aes_pre k x ^^^ k 2 :=
  rfl

/-- The byte of the table that has entry `i` of row `k` of the small matrix. -/
abbrev operand_at (k i : Nat) : Nat := 128 * (i / 4) + 64 + 4 * k + i % 4

/-- What the value of a tile follows from: the keys `k`, the loads `q` of the table, and the small
matrix `s`. -/
structure Tile (rk : List (BitVec 8)) (col : Bool) (n : Nat) (k q : Nat → BitVec 128)
    (s : Nat → Nat → BitVec 16) : Prop where
  small : n ≤ 65536
  keys : ∀ r, r ≤ 10 → k r = rkey rk r
  terms : ∀ i, i < n → q (term_at .Dot i) = term128 k col i
  operand : ∀ j i o, j < 8 → i < n → o ≤ operand_at j i → operand_at j i < o + 16 →
    laneB (q o) (operand_at j i - o) = lo8 (s j i)
  fits : ∀ j i, j < 8 → i < n → fits8 (s j i)
  total : ∀ j, j < 8 → lane8 (q (32 * n + 240)) j = 128#16 * bsum n (s j)

variable {rk : List (BitVec 8)} {n : Nat} {k q : Nat → BitVec 128} {s : Nat → Nat → BitVec 16}

/-! ## `as_dot` -/

/-- The frame of `as_dot` for the rows from `first`. -/
def asF (k : Nat → BitVec 128) (first : Nat) : Nat → BitVec 128 :=
  vA.asFrame k (fun t => BitVec.ofNat 128 (first + t)) c80

/-- The registers of `as_dot` after `u` bodies. -/
def asV (k q : Nat → BitVec 128) (first : Nat) : Nat → Nat → BitVec 128
  | 0 => vA.asInit k (asF k first) 0#128 (q 0)
  | u + 1 => vA.asStep (asF k first) (fun o => q (256 * u + o)) (asV k q first u)

private theorem asV_keys (first u : Nat) {i : Nat} (h : 26 ≤ i) :
    asV k q first u i = k (i - 23) := by
  induction u with
  | zero => simp (disch := omega) only [asV, Alg.asInit, ite_eq_right]
  | succ u ih => simp (disch := omega) only [asV, Alg.asStep, ite_eq_right, ih]

private theorem asV_blk (first u : Nat) {t : Nat} (ht : t < 4) :
    vA.blk (asV k q first u) t =
      aes_tail k (vA.pre k (BitVec.ofNat 128 (first + t)) ^^^ q (256 * u)) ^^^ c80 := by
  rw [← aes_eq]
  cases u <;>
    simp (disch := omega) only [Alg.blk, asV, Alg.asInit, Alg.asStep, asF, Alg.asFrame, ite_eq_left,
      ite_eq_right, ite_true, asV_keys, show 16 + t - 10 - 6 = t by omega, Nat.mul_succ, Nat.mul_zero,
      Nat.reduceSub, Nat.reduceAdd]

private theorem asV_byte (T : Tile rk true n k q s) {first t j h : Nat} (ht : t < 4) (hj : j < n)
    (hh : h < 2) (hf : first + t < 65536) :
    laneB (vA.blk (asV k q first (j / 8)) t) (2 * (j % 8) + h) =
      half h (aes_entry16 rk (first + t) j) := by
  have hn := T.small
  have hq := T.terms (j - j % 8) (by omega)
  rw [term_at, show 128 * ((j - j % 8) / 4) + 16 * ((j - j % 8) % 4) = 256 * (j / 8) by omega] at hq
  rw [asV_blk _ _ ht, aes_tail_pre rk T.keys hf (j := j - j % 8) (by omega),
    laneB_c80 _ (by omega) hh, aes_entry16]
  rw [hq, pre_eq, term128, ite_eq_left rfl]
  ac_rfl

private theorem asV_sum (T : Tile rk true n k q s) {first t h j u : Nat} (ht : t < 4) (hh : h < 2)
    (hj : j < 8) (hf : first + t < 65536) (hu : 8 * u ≤ n) :
    laneS (asV k q first u (4 * t + 2 * h + j / 4)) (j % 4) =
      bsum (8 * u) fun i => mul_ss (half h (aes_entry16 rk (first + t) i)) (lo8 (s j i)) := by
  induction u with
  | zero =>
    rw [asV, Alg.asInit, ite_eq_left (by omega)]
    simp [bsum_zero]
  | succ u ih =>
    have e1 : (4 * t + 2 * h + j / 4) / 2 % 2 = h := by omega
    have e2 : (4 * t + 2 * h + j / 4) / 8 = t / 2 := by omega
    have e3 : (4 * t + 2 * h + j / 4) / 4 % 2 = t % 2 := by omega
    have e4 : (4 * t + 2 * h + j / 4) % 2 = j / 4 := by omega
    have key : ∀ a e, a < 2 → e < 4 →
        mul_ss (laneB (q (256 * u + (64 + 128 * a + 16 * (j / 4)))) (4 * (j % 4) + e))
          (laneB (vA.uzp h (vA.blk (asV k q first u) (t / 2 * 2))
            (vA.blk (asV k q first u) (t / 2 * 2 + 1))) (4 * (2 * (t % 2) + a) + e)) =
        mul_ss (half h (aes_entry16 rk (first + t) (8 * u + (4 * a + e))))
          (lo8 (s j (8 * u + (4 * a + e)))) := by
      intro a e ha he
      rw [← asV_byte T ht (by omega) hh hf,
        ← T.operand j _ (256 * u + (64 + 128 * a + 16 * (j / 4)))
        hj (by omega) (by unfold operand_at; omega) (by unfold operand_at; omega),
        laneB_uzp hh (by omega), show (8 * u + (4 * a + e)) / 8 = u by omega, mul_ss,
        BitVec.mul_comm]
      congr 2
      · split <;> congr 2 <;> omega
      · unfold operand_at
        congr 1
        omega
    rw [asV, Alg.asStep, ite_eq_left (by omega), e1, e2, e3, e4]
    rw [laneS_sdot _ _ _ _ (by omega), laneS_sdot _ _ _ _ (by omega), ih (by omega),
      bsum_block_succ', bsum_add 4 4, BitVec.add_assoc]
    congr 2
    · exact bsum_congr fun e he => by simpa using key 0 e (by decide) he
    · exact bsum_congr fun e he => key 1 e (by decide) he

/-- A word of the output of `as_dot`. -/
theorem as_value (T : Tile rk true n k q s) {first t j u : Nat} (ht : t < 4) (hj : j < 8)
    (hf : first + t < 65536) (hu : 8 * u = n) :
    lane8 (vA.asOut (q (32 * n + 240)) (asV k q first u) t) j =
      bsum n fun i => aes_entry16 rk (first + t) i * s j i := by
  have pick : ∀ h, h < 2 → lane8 (vA.two .uzp1h (asV k q first u (4 * t + 2 * h))
      (asV k q first u (4 * t + 2 * h + 1))) j = (bsum n fun i =>
        mul_ss (half h (aes_entry16 rk (first + t) i)) (lo8 (s j i))).setWidth 16 := by
    intro h hh
    rw [← hu, ← asV_sum T ht hh hj hf (by omega), ← lane8_even, v_uzp _ _ hj]
    split <;> congr 2 <;> omega
  rw [dot_split_ss n _ _ fun i hi => T.fits j i hj hi, ← T.total j hj, Alg.asOut, v_add _ _ hj,
    v_add _ _ hj, v_shl _ hj, shiftLeft_eight]
  have p0 := pick 0 (by decide)
  have p1 := pick 1 (by decide)
  rw [Nat.mul_zero, Nat.add_zero] at p0
  rw [p0, p1]
  simp only [half, ↓reduceIte, Nat.reduceEqDiff]
  ac_rfl

/-! ## `sa_dot` -/

/-- The registers of `sa_dot` after `u` bodies. -/
def saV (k q : Nat → BitVec 128) (first : Nat) : Nat → Nat → BitVec 128
  | 0 => vA.saInit k (vA.saFrame k c80) q 0#128 (BitVec.ofNat 128 (65536 * first))
  | u + 1 => vA.saStep (vA.saFrame k c80) (fun o => q (128 * u + o)) (saV k q first u)

/-- The table after the bodies: the low bytes are in the last 32 of each 128 bytes. -/
def lowQ (k q : Nat → BitVec 128) (first o : Nat) : BitVec 128 :=
  if o % 128 < 96 then q o else vA.cols (saV k q first (o / 128)) 0 (o % 128 / 16 - 6)

/-- The sums after `u` bodies and `v` passes over the low bytes. -/
def lowV (k q : Nat → BitVec 128) (first u : Nat) : Nat → Nat → BitVec 128
  | 0 => fun i => vA.op .shl32 8 (saV k q first u i) 0#128 0#128
  | v + 1 => vA.lowStep (fun o => lowQ k q first (256 * v + o)) (lowV k q first u v)

private theorem saV_keys (first u : Nat) {i : Nat} (h : 26 ≤ i) :
    saV k q first u i = k (i - 21) := by
  induction u with
  | zero => simp (disch := omega) only [saV, Alg.saInit, ite_eq_right]
  | succ u ih => simp (disch := omega) only [saV, Alg.saStep, ite_eq_right, ih]

private theorem saV_col (first u : Nat) :
    saV k q first u 23 = vA.pre k (BitVec.ofNat 128 (65536 * first)) := by
  induction u with
  | zero => rfl
  | succ u ih => exact ih

private theorem saV_blk (first u : Nat) {t : Nat} (ht : t < 4) :
    vA.blk (saV k q first u) t =
      aes_tail k (q (128 * u + 16 * t) ^^^ vA.pre k (BitVec.ofNat 128 (65536 * first))) ^^^
        c80 := by
  rw [← aes_eq]
  cases u <;>
    simp (disch := omega) only [Alg.blk, saV, Alg.saInit, Alg.saStep, Alg.saFrame, ite_eq_left,
      ite_eq_right, ite_true, saV_keys, saV_col,
      Nat.add_sub_cancel_left, Nat.mul_succ, Nat.mul_zero, Nat.zero_add,
      Nat.add_assoc, Nat.reduceSub, Nat.reduceAdd]

private theorem sa_term (T : Tile rk false n k q s) {b u h p l j e : Nat} (hh : h < 2) (hp : p < 2)
    (hl : l < 4) (hj : j < 8) (he : e < 4) (hu : 4 * u + 4 ≤ n) (hf : 8 * b < 65536) :
    mul_ss (laneB (vA.cols (saV k q (8 * b) u) h p) (4 * l + e))
        (laneB (q (128 * u + (64 + 16 * (j / 4)))) (4 * (j % 4) + e)) =
      mul_ss (half h (aes_entry16 rk (4 * u + e) (8 * b + (2 * l + p))))
        (lo8 (s j (4 * u + e))) := by
  have hn := T.small
  have hq := T.terms (4 * u + e) (by omega)
  rw [term_at, show 128 * ((4 * u + e) / 4) + 16 * ((4 * u + e) % 4) = 128 * u + 16 * e by omega]
    at hq
  rw [laneB_cols _ hh hp hl he, saV_blk _ _ he,
    aes_tail_pre rk T.keys (i := 4 * u + e) (j := 8 * b) (by omega) hf,
    laneB_c80 _ (by omega) hh, aes_entry16_block _ _ _ (by omega),
    ← T.operand j _ (128 * u + (64 + 16 * (j / 4))) hj (by omega) (by unfold operand_at; omega)
      (by unfold operand_at; omega),
    show operand_at j (4 * u + e) - (128 * u + (64 + 16 * (j / 4))) = 4 * (j % 4) + e by
      unfold operand_at; omega]
  rw [hq, pre_eq, term128, ite_eq_right Bool.false_ne_true]
  ac_rfl

private theorem saV_sum (T : Tile rk false n k q s) {b u p l j : Nat} (hp : p < 2) (hl : l < 4)
    (hj : j < 8) (hf : 8 * b < 65536) (hu : 4 * u ≤ n) :
    laneS (saV k q (8 * b) u (2 * j + p)) l = bsum (4 * u) fun i =>
      mul_ss (half 1 (aes_entry16 rk i (8 * b + (2 * l + p)))) (lo8 (s j i)) := by
  induction u with
  | zero =>
    rw [saV, Alg.saInit, ite_eq_left (by omega)]
    simp [bsum_zero]
  | succ u ih =>
    rw [saV, Alg.saStep, ite_eq_left (by omega), show (2 * j + p) / 2 % 4 = j % 4 by omega,
      show (2 * j + p) % 2 = p by omega, show (2 * j + p) / 8 = j / 4 by omega,
      laneS_sdot _ _ _ _ hl, ih (by omega), bsum_block_succ']
    exact congrArg _ (bsum_congr fun e he => sa_term T (by decide) hp hl hj he (by omega) hf)

private theorem lowV_sum (T : Tile rk false n k q s) {b u v p l j : Nat} (hp : p < 2) (hl : l < 4)
    (hj : j < 8) (hf : 8 * b < 65536) (hv : 8 * v ≤ n) :
    laneS (lowV k q (8 * b) u v (2 * j + p)) l = laneS (saV k q (8 * b) u (2 * j + p)) l <<< 8 +
      bsum (4 * (2 * v)) fun i =>
        mul_ss (half 0 (aes_entry16 rk i (8 * b + (2 * l + p)))) (lo8 (s j i)) := by
  induction v with
  | zero => exact (v_up _ hl).trans (BitVec.add_zero _).symm
  | succ v ih =>
    have lo : ∀ a, a < 2 → lowQ k q (8 * b) (256 * v + (96 + 128 * a + 16 * p)) =
        vA.cols (saV k q (8 * b) (2 * v + a)) 0 p := fun a ha => by
      rw [lowQ, ite_eq_right (by omega)]
      congr 2 <;> omega
    have op : ∀ a, a < 2 → lowQ k q (8 * b) (256 * v + (64 + 128 * a + 16 * (j / 4))) =
        q (128 * (2 * v + a) + (64 + 16 * (j / 4))) := fun a ha => by
      rw [lowQ, ite_eq_left (by omega)]
      congr 1
      omega
    rw [lowV, Alg.lowStep, show (2 * j + p) / 2 % 4 = j % 4 by omega,
      show (2 * j + p) % 2 = p by omega, show (2 * j + p) / 8 = j / 4 by omega,
      laneS_sdot _ _ _ _ hl, laneS_sdot _ _ _ _ hl, ih (by omega), lo 0 (by decide),
      lo 1 (by decide), op 0 (by decide), op 1 (by decide),
      show 2 * (v + 1) = 2 * v + 1 + 1 by omega, bsum_block_succ', bsum_block_succ',
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    congr 3
    · exact bsum_congr fun e he => sa_term T (by decide) hp hl hj he (by omega) hf
    · exact bsum_congr fun e he => sa_term T (by decide) hp hl hj he (by omega) hf

/-- A word of the output of `sa_dot`. -/
theorem sa_value (T : Tile rk false n k q s) {b t j v : Nat} (ht : t < 8) (hj : j < 8)
    (hf : 8 * b < 65536) (hv : 8 * v = n) :
    lane8 (vA.saOut (q (32 * n + 240)) (lowV k q (8 * b) (2 * v) v) j) t =
      bsum n fun i => s j i * aes_entry16 rk i (8 * b + t) := by
  have pick : lane8 (vA.two .trn1h (lowV k q (8 * b) (2 * v) v (2 * j))
      (lowV k q (8 * b) (2 * v) v (2 * j + 1))) t =
      (laneS (lowV k q (8 * b) (2 * v) v (2 * j + t % 2)) (t / 2)).setWidth 16 := by
    rw [← lane8_even, v_trn _ _ ht]
    split <;> congr 2 <;> omega
  rw [← bsum_mul_comm, dot_split_ss n _ _ fun i hi => T.fits j i hj hi, ← T.total j hj,
    Alg.saOut, v_add _ _ ht, pick, v_dup _ _ ht,
    lowV_sum T (by omega) (by omega) hj hf (by omega),
    saV_sum T (by omega) (by omega) hj hf (by omega), BitVec.add_comm (n := 32),
    lo_add_shiftLeft_eight, show 2 * (t / 2) + t % 2 = t by omega, show 4 * (2 * v) = n by omega]
  rfl

/-! ## The memory of a call -/

/-- The round keys in a memory. -/
def keyOf (a : Args) (m : Memory) : Nat → BitVec 128 := rkey (load_list a.rk 176 m)

/-- Sixteen bytes of the table. -/
def cellOf (a : Args) (m : Memory) (o : Nat) : BitVec 128 :=
  load128 (a.tab + BitVec.ofNat 64 o) m

/-- Cell `j` of the frame from byte 80. -/
abbrev heldAt (a : Args) (m : Memory) (j : Nat) : BitVec 128 :=
  load128 (a.fr + BitVec.ofNat 64 (56 + (24 + 16 * j))) m

/-- The environment of the setup. -/
abbrev setupE (a : Args) (s0 : St) : Env :=
  ⟨s0.regs, s0.simd, s0.mem, [a.fr + 0#64, a.rk + 0#64, a.tab + 0#64]⟩

/-- The loads and the stores of the setup. -/
theorem setup_places (a : Args) (s0 : St) :
    (∀ r, r ≤ 10 → ((T.ld true 1 (16 * r)).eval (setupE a s0)).q = keyOf a s0.mem r) ∧
      (∀ o, ((T.ld true 2 o).eval (setupE a s0)).q = cellOf a s0.mem o) ∧
      ∀ o, Term.place (setupE a s0).addrs 0 o = a.fr + BitVec.ofNat 64 o := by
  refine ⟨fun r hr => ?_, fun o => ?_, fun o => ?_⟩
  · rw [keyOf, rkey_read _ _ hr]
    simp [T.eval, loaded, Term.place]
  · simp [cellOf, T.eval, loaded, Term.place]
  · simp [Term.place]

/-- `Tile` from the hypotheses of the contracts. -/
theorem tile_of {a : Args} {m : Memory} {g : List (BitVec 8)} {col : Bool} (hn : valid_n a.n)
    (hop : Operand a.tab m g a.n)
    (hte : holds_terms .Dot (load_list a.tab (32 * a.n + 256) m)
      (load_list a.rk 176 m) col a.n) :
    Tile (load_list a.rk 176 m) col a.n (keyOf a m) (cellOf a m)
      fun j i => w16 g (j * a.n + i) := by
  have hs : a.n ≤ 65536 := by unfold valid_n at hn; omega
  refine ⟨hs, fun _ _ => rfl, (holds_terms_read _ _ _ _ hs).1 hte, fun j i o hj hi h1 h2 => ?_,
    fun j i hj hi => ?_, fun j hj => hop.sums hj⟩
  · rw [cellOf, laneB_load (len := 32 * a.n + 256) _ _ (by omega)
      (by unfold operand_at at h1; omega), Nat.add_sub_cancel' h1]
    exact (holds_operand_dot.1 hop.holds).1 j i hj hi
  · have hle : j * a.n ≤ 7 * a.n := Nat.mul_le_mul_right _ (by omega)
    have := hop.len
    exact fits8_of_all_small hop.small (by omega)

/-- The registers at the entry, from the procedure call standard. -/
theorem entry_of {a : Args} {s : ArmState} {sp : BitVec 64} (hfr : a.fr = sp - 464#64)
    (hsp : (s.registers 31#5) = sp) (h30 : (s.registers 30#5) = a.ra)
    (hargs : passes_args [a.out, a.tab, a.rk, BitVec.ofNat 64 a.n, BitVec.ofNat 64 a.idx, a.st,
      BitVec.ofNat 64 a.p, a.rc] s) :
    Entry a ⟨s.registers, s.vregs, s.z, s.memory⟩ := by
  simp only [arm_sim, passes_args] at hargs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hargs
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h30,
    hsp.trans (hfr ▸ (BitVec.sub_add_cancel sp 464#64).symm)⟩

end FrodoAsm.Arm.Fused
