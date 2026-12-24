import Proof.Standards.Keccak

/-!
# A check that two terms of a Keccak round are the same word

A symbolic run of a Keccak routine leaves a term in each register. `KT` is such a term of words of
64 bits, `roundT` the terms of a round of the specification (`eval_roundT`), and `KT.eqvAllAt` a
check, for the kernel of Lean to evaluate, that two lists of terms have the same words
(`KT.eqvAllAt_sound`).

In this file a sum is an exclusive or and a product is a bitwise and. The check brings a term to a
sum of rotated words, which is a number: bit `k * W + i` stands for word `i` rotated left by `k`. A
sum of terms is then the exclusive or of numbers and a rotation is a rotation of the number. A
product of two such sums is a new word, which a table names, up to the order of its factors, a
common rotation and the complement of a factor. Only soundness is proved: the check does not
multiply sums out, and it can refuse terms that are equal.
-/

namespace FrodoAsm.Frodo

open Keccak

/-- A word of 64 bits as a term of the operations that a Keccak routine applies. -/
inductive KT where
  | atom (n : Nat)
  | const (c : Nat)
  | xor (a b : KT)
  | bic (a b : KT)
  | rol (a : KT) (k : Nat)
  | and (a b : KT)
  | or (a b : KT)
  | not (a : KT)
  | shl (a : KT) (k : Nat)
  | shr (a : KT) (k : Nat)

namespace KT

/-- The word of a term, where atom `n` is the word `rho n`. -/
def eval (rho : Nat → BitVec 64) : KT → BitVec 64
  | atom n => rho n
  | const c => BitVec.ofNat 64 c
  | xor a b => eval rho a ^^^ eval rho b
  | bic a b => eval rho a &&& ~~~eval rho b
  | rol a k => BitVec.rotateLeft (eval rho a) k
  | and a b => eval rho a &&& eval rho b
  | or a b => eval rho a ||| eval rho b
  | not a => ~~~eval rho a
  | shl a k => eval rho a <<< k
  | shr a k => eval rho a >>> k

/-! ## Sums of rotated words as numbers -/

/-- The sum of the first `n` values of `f`. -/
def xsum (f : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => 0#64
  | n + 1 => xsum f n ^^^ f n

theorem xsum_congr {f g : Nat → BitVec 64} {n : Nat} (h : ∀ p, p < n → f p = g p) :
    xsum f n = xsum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xsum, xsum, ih fun p hp => h p (Nat.lt_succ_of_lt hp), h n (Nat.lt_succ_self n)]

theorem xsum_add (f : Nat → BitVec 64) (m n : Nat) :
    xsum f (m + n) = xsum f m ^^^ xsum (fun q => f (m + q)) n := by
  induction n with
  | zero => rw [Nat.add_zero, xsum, BitVec.xor_zero]
  | succ n ih => rw [← Nat.add_assoc, xsum, xsum, ih, BitVec.xor_assoc]

theorem xsum_xor (f g : Nat → BitVec 64) (n : Nat) :
    xsum (fun p => f p ^^^ g p) n = xsum f n ^^^ xsum g n := by
  induction n with
  | zero => simp only [xsum, BitVec.xor_zero]
  | succ n ih =>
    rw [xsum, xsum, xsum, ih]
    ac_rfl

theorem xsum_zero (n : Nat) : xsum (fun _ => 0#64) n = 0#64 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xsum, ih, BitVec.xor_zero]

theorem getLsbD_rol (v : BitVec 64) (k : Nat) {z : Nat} (hz : z < 64) :
    (BitVec.rotateLeft v k).getLsbD z = v.getLsbD ((z + (64 - k % 64)) % 64) := by
  rw [← getLsbD_op_rol v (Nat.mod_lt k (by decide)) hz,
    BitVec.rotateLeft_mod_eq_rotateLeft]

theorem rol_xor (a b : BitVec 64) (k : Nat) :
    BitVec.rotateLeft (a ^^^ b) k = BitVec.rotateLeft a k ^^^ BitVec.rotateLeft b k := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  simp only [BitVec.getLsbD_xor, getLsbD_rol _ _ hz]

theorem rol_and (a b : BitVec 64) (k : Nat) :
    BitVec.rotateLeft (a &&& b) k = BitVec.rotateLeft a k &&& BitVec.rotateLeft b k := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  simp only [BitVec.getLsbD_and, getLsbD_rol _ _ hz]

theorem rol_zero_word (k : Nat) : BitVec.rotateLeft 0#64 k = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  simp only [getLsbD_rol _ _ hz, BitVec.getLsbD_zero]

theorem rol_rol (a : BitVec 64) {j k n : Nat} (h : (j + k) % 64 = n % 64) :
    BitVec.rotateLeft (BitVec.rotateLeft a j) k = BitVec.rotateLeft a n := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getLsbD_rol _ _ hz, getLsbD_rol _ _ (Nat.mod_lt _ (by decide)), getLsbD_rol _ _ hz]
  congr 1
  omega

theorem rol_zero (a : BitVec 64) : BitVec.rotateLeft a 0 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getLsbD_rol _ _ hz]
  congr 1
  omega

theorem rol_xsum (f : Nat → BitVec 64) (n k : Nat) :
    BitVec.rotateLeft (xsum f n) k = xsum (fun p => BitVec.rotateLeft (f p) k) n := by
  induction n with
  | zero => exact rol_zero_word k
  | succ n ih => rw [xsum, xsum, rol_xor, ih]

/-- The term of bit `p` of a number. -/
def piece (W : Nat) (env : Nat → BitVec 64) (l p : Nat) : BitVec 64 :=
  if l.testBit p then BitVec.rotateLeft (env (p % W)) (p / W) else 0#64

/-- The word of a number: bit `k * W + i` stands for word `i` rotated left by `k`. -/
def denL (W : Nat) (env : Nat → BitVec 64) (l : Nat) : BitVec 64 := xsum (piece W env l) (64 * W)

theorem denL_xor (W : Nat) (env : Nat → BitVec 64) (l m : Nat) :
    denL W env (l ^^^ m) = denL W env l ^^^ denL W env m := by
  rw [denL, denL, denL, ← xsum_xor]
  refine xsum_congr fun p _ => ?_
  simp only [piece, Nat.testBit_xor]
  cases l.testBit p <;> cases m.testBit p <;> simp

theorem denL_zero (W : Nat) (env : Nat → BitVec 64) : denL W env 0 = 0#64 := by
  rw [denL, ← xsum_zero (64 * W)]
  refine xsum_congr fun p _ => ?_
  simp [piece]

/-- The word of one bit. -/
theorem denL_bit (W : Nat) (env : Nat → BitVec 64) {i : Nat} (hi : i < 64 * W) :
    denL W env (1 <<< i) = BitVec.rotateLeft (env (i % W)) (i / W) := by
  have hsplit : 64 * W = i + 1 + (64 * W - (i + 1)) := by omega
  have hbit : ∀ p, p ≠ i → piece W env (1 <<< i) p = 0#64 := by
    intro p hp
    rw [piece, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne (Ne.symm hp)]
    rfl
  rw [denL, hsplit, xsum_add, xsum,
    xsum_congr (g := fun _ => 0#64) fun p hp => hbit p (by omega),
    xsum_congr (g := fun _ => 0#64) fun p _ => hbit (i + 1 + p) (by omega), xsum_zero, xsum_zero,
    piece, Nat.one_shiftLeft, Nat.testBit_two_pow_self, ite_eq_left rfl, BitVec.zero_xor,
    BitVec.xor_zero]

theorem denL_one (W : Nat) (env : Nat → BitVec 64) {i : Nat} (hi : i < W) :
    denL W env (1 <<< i) = env i := by
  rw [denL_bit W env (by omega), Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, rol_zero]

/-- The number of a rotation by `k`, for `k` of at most 64. -/
def rotL (W l k : Nat) : Nat :=
  ((l &&& (2 ^ ((64 - k) * W) - 1)) <<< (k * W)) ||| ((l >>> ((64 - k) * W)) &&& (2 ^ (k * W) - 1))

/-- The word of `rotL` is the word rotated. -/
theorem denL_rotL (W : Nat) (env : Nat → BitVec 64) (l : Nat) {k : Nat} (hk : k ≤ 64) :
    denL W env (rotL W l k) = BitVec.rotateLeft (denL W env l) k := by
  rcases Nat.eq_zero_or_pos W with hW | hW
  · subst hW
    exact (rol_zero_word k).symm
  have h1 : 64 * W = k * W + (64 - k) * W := by
    rw [← Nat.add_mul]; congr 1; omega
  have h2 : 64 * W = (64 - k) * W + k * W := by omega
  have hbit : ∀ p, (rotL W l k).testBit p =
      ((decide (k * W ≤ p) && (l.testBit (p - k * W) && decide (p - k * W < (64 - k) * W))) ||
        (l.testBit ((64 - k) * W + p) && decide (p < k * W))) := by
    intro p
    simp only [rotL, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, ge_iff_le]
  rw [denL, denL, rol_xsum]
  conv => lhs; rw [h1, xsum_add]
  conv => rhs; rw [h2, xsum_add, BitVec.xor_comm]
  congr 1
  · refine xsum_congr fun p hp => ?_
    have hn : ¬ k * W ≤ p := by omega
    have hm : ((64 - k) * W + p) % W = p % W := by rw [Nat.mul_add_mod_self_right]
    have hd : ((64 - k) * W + p) / W = 64 - k + p / W := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.add_comm]
    simp only [piece, hbit, hn, hp, decide_true, decide_false, Bool.false_and, Bool.false_or,
      Bool.and_true, hm, hd]
    split
    · exact (rol_rol _ (by omega)).symm
    · exact (rol_zero_word k).symm
  · refine xsum_congr fun q hq => ?_
    have hn : ¬ k * W + q < k * W := by omega
    have hm : (k * W + q) % W = q % W := by rw [Nat.mul_add_mod_self_right]
    have hd : (k * W + q) / W = k + q / W := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.add_comm]
    simp only [piece, hbit, hn, Nat.le_add_right, Nat.add_sub_cancel_left, hq, decide_true,
      decide_false, Bool.and_false, Bool.or_false, Bool.and_true, Bool.true_and, hm, hd]
    split
    · exact (rol_rol _ (by omega)).symm
    · exact (rol_zero_word k).symm

/-! ## Normal forms -/

/-- `k n`, after the evaluation of `n`: the kernel evaluates an argument where it is used, and
this keeps it from building the term of a number in the place of the number. -/
def force {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => α) n (k 0) fun m => k (Nat.succ m)

/-- The number of a rotation by `k`, with the operations that the kernel evaluates at once. -/
def rot (W l k : Nat) : Nat :=
  force (Nat.mul (Nat.mod k 64) W) fun u =>
  force (Nat.mul (Nat.sub 64 (Nat.mod k 64)) W) fun d =>
  Nat.lor (Nat.shiftLeft (Nat.land l (Nat.sub (Nat.pow 2 d) 1)) u)
    (Nat.land (Nat.shiftRight l d) (Nat.sub (Nat.pow 2 u) 1))

/-- The number of the low `n` bits of the constant `c`, where word 0 is the word 1. -/
def spread (W c : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.xor (spread W c n) (bif c.testBit n then Nat.shiftLeft 1 (Nat.mul n W) else 0)

/-- A product that has a name: its factors `x` and `y`, the index of its word, and a term of it. -/
structure Entry where
  x : Nat
  y : Nat
  idx : Nat
  /-- A term of the product, which the checker does not read. -/
  t : KT

/-- A normal form and the table of the products that have a name, or a failure. -/
inductive Res where
  | fail
  | ok (v : Nat) (T : List Entry)

def Res.bind (r : Res) (k : Nat → List Entry → Res) : Res :=
  match r with
  | .fail => .fail
  | .ok v T => k v T

/-- The result of the number `v`, evaluated. -/
def ret (v : Nat) (T : List Entry) : Res := force v fun v => .ok v T

/-- The index of a product of the table, or 0. -/
def find (x y : Nat) : List Entry → Nat
  | [] => 0
  | ⟨x', y', i, _⟩ :: T =>
    bif Nat.beq x x' then (bif Nat.beq y y' then i else find x y T) else find x y T

/-- The index of the next product. -/
def next (A : Nat) : List Entry → Nat
  | [] => A
  | e :: _ => Nat.succ e.idx

/-- The upper rows of a number added to the lower. -/
def fold (s u : Nat) : Nat :=
  force u fun u => Nat.xor (Nat.shiftRight u s) (Nat.land u (Nat.sub (Nat.pow 2 s) 1))

/-- The position of the highest row of `s` bits that is not zero, of `2 ^ k` rows, added to
`acc`. -/
def lg (s : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, u, acc =>
    force (Nat.shiftRight u (Nat.mul s (Nat.pow 2 k))) fun h =>
    bif Nat.beq h 0 then lg s k u acc else lg s k h (Nat.add acc (Nat.pow 2 k))

/-- A rotation that follows the rotation of `u`: the row of the last word that is in an odd
number of rows. No theorem depends on its value. -/
def pick (W one u : Nat) : Nat :=
  force u fun u =>
  force (fold W (fold (Nat.mul 2 W) (fold (Nat.mul 4 W) (fold (Nat.mul 8 W) (fold (Nat.mul 16 W)
    (fold (Nat.mul 32 W) u)))))) fun f =>
  lg W 6 (Nat.land (Nat.shiftRight u (lg 1 12 f 0)) one) 0

/-- The product of `x` and `y`, whose term is `t`, by the table. -/
def prod (A W x y : Nat) (t : KT) (T : List Entry) : Res :=
  bif Nat.beq x 0 then .ok 0 T
  else bif Nat.beq x y then .ok x T
  else
    force (find x y T) fun i =>
    bif Nat.beq i 0 then
      force (next A T) fun n =>
      bif Nat.blt n W then ret (Nat.shiftLeft 1 n) (⟨x, y, n, t⟩ :: T) else .fail
    else ret (Nat.shiftLeft 1 i) T

/-- The term, or its complement where the bit is set. -/
def flip (f : Bool) (a : KT) : KT := bif f then not a else a

/-- The product of `x` and `y`, the normal forms of `a` and `b`. The factors are rotated, each
is replaced by its complement where bit 0 of its constant is set, and the smaller is first. `one`
is the number of the word of ones. -/
def andV (A W one x y : Nat) (a b : KT) (T : List Entry) : Res :=
  force (Nat.mod (pick W one (Nat.lor x y)) 64) fun k =>
  force (rot W x (Nat.sub 64 k)) fun x1 =>
  force (rot W y (Nat.sub 64 k)) fun y1 =>
  let fx := Nat.beq (Nat.mod x1 2) 1
  let fy := Nat.beq (Nat.mod y1 2) 1
  force (bif fx then Nat.xor x1 one else x1) fun x2 =>
  force (bif fy then Nat.xor y1 one else y1) fun y2 =>
  let t := and (flip fx (rol a (Nat.sub 64 k))) (flip fy (rol b (Nat.sub 64 k)))
  (bif Nat.ble x2 y2 then prod A W x2 y2 t T else prod A W y2 x2 t T).bind fun v T' =>
  force (Nat.xor (Nat.xor v (bif fx then y1 else 0)) (bif fy then x2 else 0)) fun w =>
  ret (rot W w k) T'

/-- Whether `a` is a shift left and `b` a shift right that leave no bit in common. -/
def apart : KT → KT → Bool
  | shl _ k, shr _ j => Nat.ble 64 (k + j)
  | _, _ => false

/-- The normal form of a term. Word 0 is the constant 1, word `n + 1` is atom `n`, and the words from
`A` are the products of the table. -/
def norm (A W one : Nat) : KT → List Entry → Res
  | atom n, T => bif Nat.blt (Nat.succ n) A then ret (Nat.shiftLeft 1 (Nat.succ n)) T else .fail
  | const c, T => ret (spread W c 64) T
  | xor a b, T =>
    (norm A W one a T).bind fun x T1 => (norm A W one b T1).bind fun y T2 => ret (Nat.xor x y) T2
  | bic a b, T =>
    (norm A W one a T).bind fun x T1 => (norm A W one b T1).bind fun y T2 =>
      (andV A W one x y a b T2).bind fun v T3 => ret (Nat.xor x v) T3
  | rol a k, T => (norm A W one a T).bind fun x T1 => ret (rot W x k) T1
  | and a b, T =>
    (norm A W one a T).bind fun x T1 => (norm A W one b T1).bind fun y T2 =>
      andV A W one x y a b T2
  | or a b, T =>
    (norm A W one a T).bind fun x T1 => (norm A W one b T1).bind fun y T2 =>
      bif apart a b || apart b a then ret (Nat.xor x y) T2
      else (andV A W one x y a b T2).bind fun v T3 => ret (Nat.xor (Nat.xor x y) v) T3
  | not a, T => (norm A W one a T).bind fun x T1 => ret (Nat.xor x one) T1
  | shl a k, T =>
    (norm A W one a T).bind fun x T1 =>
      andV A W one (rot W x k) (spread W (Nat.shiftLeft 0xffffffffffffffff k) 64) (rol a k)
        (const (Nat.shiftLeft 0xffffffffffffffff k)) T1
  | shr a k, T =>
    (norm A W one a T).bind fun x T1 =>
      andV A W one (rot W x (Nat.sub 64 k)) (spread W (Nat.shiftRight 0xffffffffffffffff k) 64)
        (rol a (Nat.sub 64 k)) (const (Nat.shiftRight 0xffffffffffffffff k)) T1

/-- The table after two lists of terms with the same normal forms, entry by entry. -/
def same (A W one : Nat) : List KT → List KT → List Entry → Res
  | [], [], T => .ok 0 T
  | a :: as, b :: bs, T =>
    (norm A W one a T).bind fun x T1 => (norm A W one b T1).bind fun y T2 =>
      bif Nat.beq x y then same A W one as bs T2 else .fail
  | _, _, _ => .fail

def Res.isOk : Res → Bool
  | .fail => false
  | .ok _ _ => true

/-- The check that two lists of terms have the same words, entry by entry, for atoms below
`A - 1` and at most `W - A` products. -/
def eqvAllAt (A W : Nat) (as bs : List KT) : Bool :=
  Nat.blt 0 A && Nat.ble A W &&
    force (spread W 0xffffffffffffffff 64) fun one => (same A W one as bs []).isOk

/-! ## The check is sound -/

theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

/-- The word of `rot` is the word rotated. -/
theorem denL_rot (W : Nat) (env : Nat → BitVec 64) (l k : Nat) :
    denL W env (rot W l k) = BitVec.rotateLeft (denL W env l) k := by
  have h : rot W l k = rotL W l (k % 64) := by
    rw [rot, force_eq, force_eq]
    rfl
  rw [h, denL_rotL W env l (Nat.le_of_lt (Nat.mod_lt k (by decide))),
    BitVec.rotateLeft_mod_eq_rotateLeft]

theorem denL_natXor (W : Nat) (env : Nat → BitVec 64) (l m : Nat) :
    denL W env (Nat.xor l m) = denL W env l ^^^ denL W env m :=
  denL_xor W env l m

/-- The bits of the word of `spread` are the low bits of the constant. -/
theorem getLsbD_denL_spread {W : Nat} {env : Nat → BitVec 64} (hW : 0 < W) (h0 : env 0 = 1#64)
    (c : Nat) {n z : Nat} (hn : n ≤ 64) (hz : z < 64) :
    (denL W env (spread W c n)).getLsbD z = (decide (z < n) && c.testBit z) := by
  induction n with
  | zero => simp [spread, denL_zero]
  | succ n ih =>
    have hlt : n * W < 64 * W := Nat.mul_lt_mul_of_pos_right hn hW
    have hbit : (denL W env (Nat.shiftLeft 1 (Nat.mul n W))).getLsbD z = decide (z = n) := by
      show (denL W env (1 <<< (n * W))).getLsbD z = _
      rw [denL_bit W env hlt, Nat.mul_mod_left, Nat.mul_div_cancel _ hW, h0, getLsbD_rol _ _ hz,
        BitVec.getLsbD_one]
      simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, decide_eq_decide]
      omega
    rw [spread, denL_natXor, BitVec.getLsbD_xor, ih (Nat.le_of_succ_le hn)]
    by_cases hzn : z = n
    · -- The new bit.
      subst hzn
      cases hc : c.testBit z
      · simp [denL_zero]
      · rw [Bool.cond_true, hbit]
        simp
    · -- A bit that the step leaves.
      have hd : decide (z < n + 1) = decide (z < n) := by
        rw [decide_eq_decide]
        omega
      cases hc : c.testBit n
      · simp [denL_zero, hd]
      · rw [Bool.cond_true, hbit, hd, decide_eq_false hzn, Bool.xor_false]

/-- The word of the number of a constant is the constant. -/
theorem denL_spread {W : Nat} {env : Nat → BitVec 64} (hW : 0 < W) (h0 : env 0 = 1#64) (c : Nat) :
    denL W env (spread W c 64) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getLsbD_denL_spread hW h0 c (Nat.le_refl 64) hz, BitVec.getLsbD_ofNat]

/-- The indices of a table count up from `A`. -/
def Counted (A : Nat) : List Entry → Prop
  | [] => True
  | e :: T => e.idx = next A T ∧ Counted A T

/-- The word at the index of each product is the word of its term. -/
def Named (rho env : Nat → BitVec 64) (T : List Entry) : Prop :=
  ∀ e, e ∈ T → env e.idx = eval rho e.t

/-- The word at the index of each product is the product of the words of its factors. -/
def Valid (W : Nat) (env : Nat → BitVec 64) (T : List Entry) : Prop :=
  ∀ e, e ∈ T → e.idx < W ∧ denL W env e.x &&& denL W env e.y = env e.idx

/-- What a result from the table `T` gives: its table extends `T`, and under `H` its number has
`Q`. -/
def Post (A W : Nat) (rho env : Nat → BitVec 64) (T : List Entry) (r : Res) (H : Prop)
    (Q : Nat → Prop) : Prop :=
  ∀ v T', r = .ok v T' → (Counted A T → Counted A T') ∧
    (Named rho env T' → Named rho env T ∧ (Valid W env T → H → Valid W env T' ∧ Q v))

section

variable {A W one : Nat} {rho env : Nat → BitVec 64}

theorem post_fail {T : List Entry} {H : Prop} {Q : Nat → Prop} :
    Post A W rho env T .fail H Q :=
  fun _ _ h => nomatch h

/-- A result that keeps the table. -/
theorem post_ok {T : List Entry} {H : Prop} {Q : Nat → Prop} {v : Nat}
    (h : Valid W env T → H → Q v) : Post A W rho env T (.ok v T) H Q := by
  intro v' T' he
  cases he
  exact ⟨id, fun hn => ⟨hn, fun hv hH => ⟨hv, h hv hH⟩⟩⟩

theorem post_ret {T : List Entry} {H : Prop} {Q : Nat → Prop} {v : Nat} (h : H → Q v) :
    Post A W rho env T (ret v T) H Q := by
  rw [ret, force_eq]
  exact post_ok fun _ => h

/-- Two results in sequence. -/
theorem post_bind {T : List Entry} {r : Res} {k : Nat → List Entry → Res} {H : Prop}
    {Q Q' : Nat → Prop} (h1 : Post A W rho env T r H Q)
    (h2 : ∀ v T1, Post A W rho env T1 (k v T1) (H ∧ Q v) Q') :
    Post A W rho env T (r.bind k) H Q' := by
  cases r with
  | fail => exact post_fail
  | ok v T1 =>
    intro v' T' he
    obtain ⟨c1, n1⟩ := h1 v T1 rfl
    obtain ⟨c2, n2⟩ := h2 v T1 v' T' he
    refine ⟨fun h => c2 (c1 h), fun hn => ?_⟩
    obtain ⟨hn1, k2⟩ := n2 hn
    obtain ⟨hn0, k1⟩ := n1 hn1
    refine ⟨hn0, fun hv hH => ?_⟩
    obtain ⟨hv1, hq⟩ := k1 hv hH
    exact k2 hv1 ⟨hH, hq⟩

/-- An index that `find` gives is that of an entry with the two factors. -/
theorem find_mem {x y : Nat} {T : List Entry} (h : find x y T ≠ 0) :
    ∃ e, e ∈ T ∧ e.x = x ∧ e.y = y ∧ e.idx = find x y T := by
  induction T with
  | nil => exact absurd rfl h
  | cons e T ih =>
    obtain ⟨x', y', i, t⟩ := e
    rw [find] at h ⊢
    cases hx : Nat.beq x x' <;> cases hy : Nat.beq y y' <;>
      simp only [hx, hy, Bool.cond_true, Bool.cond_false] at h ⊢
    case true.true =>
      exact ⟨_, List.mem_cons_self, (Nat.eq_of_beq_eq_true hx).symm,
        (Nat.eq_of_beq_eq_true hy).symm, rfl⟩
    all_goals
      obtain ⟨e, he, hr⟩ := ih h
      exact ⟨e, List.mem_cons_of_mem _ he, hr⟩

/-- `prod` gives the word of the term of the product. -/
theorem post_prod {x y : Nat} {t : KT} {T : List Entry} {H : Prop}
    (h : H → denL W env x &&& denL W env y = eval rho t) :
    Post A W rho env T (prod A W x y t T) H fun v => denL W env v = eval rho t := by
  rw [prod]
  cases hx : Nat.beq x 0
  case true =>
    -- A factor is zero.
    refine post_ok fun _ hH => ?_
    rw [← h hH, Nat.eq_of_beq_eq_true hx, denL_zero, BitVec.zero_and]
  cases hxy : Nat.beq x y
  case true =>
    -- The factors are the same.
    refine post_ok fun _ hH => ?_
    rw [← h hH, ← Nat.eq_of_beq_eq_true hxy, BitVec.and_self]
  rw [Bool.cond_false, Bool.cond_false, force_eq]
  cases hi : Nat.beq (find x y T) 0
  · -- The table has the product.
    rw [Bool.cond_false, ret, force_eq]
    refine post_ok fun hv hH => ?_
    obtain ⟨e, he, ex, ey, ei⟩ := find_mem (Nat.ne_of_beq_eq_false hi)
    obtain ⟨hlt, hp⟩ := hv e he
    rw [← ei, ← h hH, ← ex, ← ey, hp]
    exact denL_one W env hlt
  · -- The product takes the next index.
    rw [Bool.cond_true, force_eq]
    cases hn : Nat.blt (next A T) W
    · exact post_fail
    have hlt : next A T < W := by simpa only [Nat.blt_eq] using hn
    rw [Bool.cond_true, ret, force_eq]
    intro v' T' he
    cases he
    refine ⟨fun hc => ⟨rfl, hc⟩, fun hnm => ⟨fun e he => hnm e (List.mem_cons_of_mem _ he),
      fun hv hH => ?_⟩⟩
    have ht : env (next A T) = eval rho t := hnm _ List.mem_cons_self
    refine ⟨fun e he => ?_, (denL_one W env hlt).trans ht⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hlt, (h hH).trans ht.symm⟩
    · exact hv e he

/-- A product from the product of its factors or of their complements. -/
theorem and_flip (X Y : BitVec 64) (f g : Bool) :
    (bif f then ~~~X else X) &&& (bif g then ~~~Y else Y) ^^^ (bif f then Y else 0#64) ^^^
      (bif g then (bif f then ~~~X else X) else 0#64) = X &&& Y := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  cases f <;> cases g <;>
    simp only [Bool.cond_true, Bool.cond_false, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_zero, hz, decide_true, Bool.true_and] <;>
    cases X.getLsbD z <;> cases Y.getLsbD z <;> rfl

/-- `andV` gives the product of the words of the two terms. -/
theorem post_andV (h1 : denL W env one = BitVec.allOnes 64) {x y : Nat} {a b : KT}
    {T : List Entry} {H : Prop} (hx : H → denL W env x = eval rho a)
    (hy : H → denL W env y = eval rho b) :
    Post A W rho env T (andV A W one x y a b T) H
      fun v => denL W env v = eval rho a &&& eval rho b := by
  have hk : Nat.mod (pick W one (Nat.lor x y)) 64 < 64 := Nat.mod_lt _ (by decide)
  simp only [andV, force_eq]
  generalize Nat.mod (pick W one (Nat.lor x y)) 64 = k at hk ⊢
  generalize Nat.beq (Nat.mod (rot W x (Nat.sub 64 k)) 2) 1 = f
  generalize Nat.beq (Nat.mod (rot W y (Nat.sub 64 k)) 2) 1 = g
  have hflip : ∀ (f : Bool) (u : Nat), denL W env (bif f then Nat.xor u one else u) =
      bif f then ~~~denL W env u else denL W env u := by
    intro f u
    cases f
    · rfl
    · rw [Bool.cond_true, Bool.cond_true, denL_natXor, h1, BitVec.xor_allOnes]
  have hterm : ∀ (f : Bool) (c : KT), eval rho (flip f c) =
      bif f then ~~~eval rho c else eval rho c := by
    intro f c
    cases f <;> rfl
  have hgate : ∀ (f : Bool) (u : Nat), denL W env (bif f then u else 0) =
      bif f then denL W env u else 0#64 := by
    intro f u
    cases f
    · exact denL_zero W env
    · rfl
  refine post_bind (Q := fun v => denL W env v = eval rho
    (and (flip f (rol a (Nat.sub 64 k))) (flip g (rol b (Nat.sub 64 k))))) ?_ fun v T1 => ?_
  · -- The product of the rotated factors, in either order.
    cases Nat.ble _ _
    · refine post_prod fun hH => ?_
      simp only [eval, hflip, hterm, denL_rot, hx hH, hy hH]
      exact BitVec.and_comm _ _
    · refine post_prod fun hH => ?_
      simp only [eval, hflip, hterm, denL_rot, hx hH, hy hH]
  · -- The complements and the rotation taken back.
    refine post_ret fun ⟨hH, hv⟩ => ?_
    simp only [eval, hterm] at hv
    simp only [denL_rot, denL_natXor, hgate, hflip, hv, hx hH, hy hH, and_flip]
    have hsum : (Nat.sub 64 k + k) % 64 = 0 % 64 := by
      show (64 - k + k) % 64 = 0 % 64
      omega
    rw [← rol_and, rol_rol _ hsum, rol_zero]

/-- Two terms that are apart have no bit in common. -/
theorem and_of_apart {a b : KT} (h : apart a b = true) : eval rho a &&& eval rho b = 0#64 := by
  unfold apart at h
  split at h
  · rename_i u k w j
    have hle : 64 ≤ k + j := Nat.le_of_ble_eq_true h
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    simp only [eval, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_zero]
    by_cases hzk : z < k
    · simp [hzk]
    · rw [BitVec.getLsbD_of_ge (eval rho w) (j + z) (by omega), Bool.and_false]
  · exact nomatch h

theorem testBit_ones (z : Nat) : Nat.testBit 0xffffffffffffffff z = decide (z < 64) :=
  Nat.testBit_two_pow_sub_one 64 z

/-- A shift left is a rotation under a mask. -/
theorem shl_eq (v : BitVec 64) (k : Nat) :
    BitVec.rotateLeft v k &&& BitVec.ofNat 64 (Nat.shiftLeft 0xffffffffffffffff k) = v <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  show (BitVec.rotateLeft v k &&& BitVec.ofNat 64 (0xffffffffffffffff <<< k)).getLsbD z = _
  simp only [BitVec.getLsbD_and, getLsbD_rol _ _ hz, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft,
    testBit_ones, BitVec.getLsbD_shiftLeft, hz, decide_true, Bool.true_and]
  by_cases hzk : z < k
  · have : ¬ z ≥ k := by omega
    simp [hzk, this]
  · have h1 : z ≥ k := by omega
    have h2 : z - k < 64 := by omega
    have h3 : (z + (64 - k % 64)) % 64 = z - k := by omega
    simp [hzk, h1, h2, h3]

/-- A shift right is a rotation under a mask. -/
theorem shr_eq (v : BitVec 64) (k : Nat) :
    BitVec.rotateLeft v (Nat.sub 64 k) &&& BitVec.ofNat 64 (Nat.shiftRight 0xffffffffffffffff k) =
      v >>> k := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  show (BitVec.rotateLeft v (64 - k) &&& BitVec.ofNat 64 (0xffffffffffffffff >>> k)).getLsbD z = _
  simp only [BitVec.getLsbD_and, getLsbD_rol _ _ hz, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight,
    testBit_ones, BitVec.getLsbD_ushiftRight, hz, decide_true, Bool.true_and]
  by_cases hzk : k + z < 64
  · have h3 : (z + (64 - (64 - k) % 64)) % 64 = k + z := by omega
    simp [hzk, h3]
  · rw [decide_eq_false hzk, Bool.and_false, BitVec.getLsbD_of_ge v (k + z) (by omega)]

theorem xor_and_eq_bic (X Y : BitVec 64) : X ^^^ (X &&& Y) = X &&& ~~~Y := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hz, decide_true,
    Bool.true_and]
  cases X.getLsbD z <;> cases Y.getLsbD z <;> rfl

theorem xor_and_eq_or (X Y : BitVec 64) : X ^^^ Y ^^^ (X &&& Y) = X ||| Y := by
  apply BitVec.eq_of_getLsbD_eq
  intro z _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases X.getLsbD z <;> cases Y.getLsbD z <;> rfl

/-- The normal form of a term has the word of the term. -/
theorem post_norm (hA : 0 < A) (hW : A ≤ W) (h0 : env 0 = 1#64)
    (hat : ∀ n, n + 1 < A → env (n + 1) = rho n) (h1 : denL W env one = BitVec.allOnes 64)
    (t : KT) : ∀ (T : List Entry) (H : Prop),
      Post A W rho env T (norm A W one t T) H fun v => denL W env v = eval rho t := by
  have hW0 : 0 < W := by omega
  induction t with
  | atom n =>
    intro T H
    rw [norm]
    cases hn : Nat.blt (Nat.succ n) A
    · exact post_fail
    · have hlt : n + 1 < A := by simpa only [Nat.blt_eq] using hn
      exact post_ret fun _ => (denL_one W env (i := n + 1) (by omega)).trans (hat n hlt)
  | const c => exact fun T H => post_ret fun _ => denL_spread hW0 h0 c
  | xor a b iha ihb =>
    refine fun T H => post_bind (iha _ _) fun x T1 => post_bind (ihb _ _) fun y T2 =>
      post_ret fun ⟨⟨_, hx⟩, hy⟩ => ?_
    rw [denL_natXor, hx, hy, eval]
  | bic a b iha ihb =>
    refine fun T H => post_bind (iha _ _) fun x T1 => post_bind (ihb _ _) fun y T2 =>
      post_bind (post_andV h1 (fun h => h.1.2) fun h => h.2) fun v T3 =>
        post_ret fun ⟨⟨⟨_, hx⟩, _⟩, hv⟩ => ?_
    rw [denL_natXor, hx, hv, eval, xor_and_eq_bic]
  | rol a k iha =>
    refine fun T H => post_bind (iha _ _) fun x T1 => post_ret fun ⟨_, hx⟩ => ?_
    rw [denL_rot, hx, eval]
  | and a b iha ihb =>
    exact fun T H => post_bind (iha _ _) fun x T1 => post_bind (ihb _ _) fun y T2 =>
      post_andV h1 (fun h => h.1.2) fun h => h.2
  | or a b iha ihb =>
    refine fun T H => post_bind (iha _ _) fun x T1 => post_bind (ihb _ _) fun y T2 => ?_
    cases hap : apart a b || apart b a
    · refine post_bind (post_andV h1 (fun h => h.1.2) fun h => h.2) fun v T3 =>
        post_ret fun ⟨⟨⟨_, hx⟩, hy⟩, hv⟩ => ?_
      rw [denL_natXor, denL_natXor, hx, hy, hv, eval, xor_and_eq_or]
    · refine post_ret fun ⟨⟨_, hx⟩, hy⟩ => ?_
      have hz : eval rho a &&& eval rho b = 0#64 := by
        rcases Bool.or_eq_true_iff.mp hap with h | h
        · exact and_of_apart h
        · rw [BitVec.and_comm]
          exact and_of_apart h
      rw [denL_natXor, hx, hy, eval, xor_eq_or_of_and_eq_zero _ _ hz]
  | not a iha =>
    refine fun T H => post_bind (iha _ _) fun x T1 => post_ret fun ⟨_, hx⟩ => ?_
    rw [denL_natXor, hx, h1, eval, BitVec.xor_allOnes]
  | shl a k iha =>
    refine fun T H => post_bind (iha _ _) fun x T1 => ?_
    rw [eval, ← shl_eq]
    exact post_andV h1 (a := rol a k) (b := const _) (fun h => by rw [denL_rot, h.2, eval])
      fun _ => denL_spread hW0 h0 _
  | shr a k iha =>
    refine fun T H => post_bind (iha _ _) fun x T1 => ?_
    rw [eval, ← shr_eq]
    exact post_andV h1 (a := rol a (Nat.sub 64 k)) (b := const _)
      (fun h => by rw [denL_rot, h.2, eval]) fun _ => denL_spread hW0 h0 _

/-- Two lists that `same` accepts have the same words. -/
theorem post_same (hA : 0 < A) (hW : A ≤ W) (h0 : env 0 = 1#64)
    (hat : ∀ n, n + 1 < A → env (n + 1) = rho n) (h1 : denL W env one = BitVec.allOnes 64)
    (as : List KT) : ∀ (bs : List KT) (T : List Entry) (H : Prop),
      Post A W rho env T (same A W one as bs T) H
        fun _ => as.map (eval rho) = bs.map (eval rho) := by
  induction as with
  | nil =>
    intro bs T H
    cases bs with
    | nil => exact post_ok fun _ _ => rfl
    | cons b bs => exact post_fail
  | cons a as ih =>
    intro bs T H
    cases bs with
    | nil => exact post_fail
    | cons b bs =>
      refine post_bind (post_norm hA hW h0 hat h1 a _ _) fun x T1 =>
        post_bind (post_norm hA hW h0 hat h1 b _ _) fun y T2 => ?_
      cases hxy : Nat.beq x y
      · exact post_fail
      · intro v T' he
        obtain ⟨c, n⟩ := ih bs T2 True v T' he
        refine ⟨c, fun hn => ⟨(n hn).1, fun hv ⟨⟨_, hx⟩, hy⟩ => ?_⟩⟩
        obtain ⟨hv', hq⟩ := (n hn).2 hv trivial
        refine ⟨hv', ?_⟩
        rw [List.map_cons, List.map_cons, hq, ← hx, ← hy, Nat.eq_of_beq_eq_true hxy]

end

/-- The words of a table: 1, the atoms below `A - 1`, and from `A` the words of the terms of the
products. -/
def envOf (A : Nat) (rho : Nat → BitVec 64) : List Entry → Nat → BitVec 64
  | [], i => if i = 0 then 1#64 else rho (i - 1)
  | e :: T, i => if A ≤ i ∧ i = e.idx then eval rho e.t else envOf A rho T i

/-- The words below `A` do not depend on the table. -/
theorem envOf_lt {A : Nat} (rho : Nat → BitVec 64) (T : List Entry) {i : Nat} (hi : i < A) :
    envOf A rho T i = if i = 0 then 1#64 else rho (i - 1) := by
  induction T with
  | nil => rfl
  | cons e T ih => rw [envOf, ite_eq_right (by omega), ih]

/-- The indices of a table are from `A` and below the next. -/
theorem idx_of_counted {A : Nat} {T : List Entry} (h : Counted A T) :
    A ≤ next A T ∧ ∀ e, e ∈ T → e.idx < next A T := by
  induction T with
  | nil => exact ⟨Nat.le_refl A, fun _ he => nomatch he⟩
  | cons e T ih =>
    obtain ⟨h1, h2⟩ := ih h.2
    have he : e.idx = next A T := h.1
    have hn : next A (e :: T) = e.idx + 1 := rfl
    refine ⟨by omega, fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · omega
    · have := h2 e' he'
      omega

/-- The words of a table have the word of each term at its index. -/
theorem named_envOf {A : Nat} (rho : Nat → BitVec 64) {T : List Entry} (h : Counted A T) :
    Named rho (envOf A rho T) T := by
  induction T with
  | nil => exact fun _ he => nomatch he
  | cons e T ih =>
    obtain ⟨h1, h2⟩ := idx_of_counted h.2
    have he : e.idx = next A T := h.1
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · rw [envOf, ite_eq_left ⟨by omega, rfl⟩]
    · have := h2 e' he'
      rw [envOf, ite_eq_right (by omega)]
      exact ih h.2 e' he'

/-- Two lists of terms that the check accepts have the same words. -/
theorem eqvAllAt_sound {A W : Nat} {as bs : List KT} (h : eqvAllAt A W as bs = true)
    (rho : Nat → BitVec 64) : as.map (eval rho) = bs.map (eval rho) := by
  simp only [eqvAllAt, force_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨hA, hW⟩, hok⟩ := h
  cases hr : same A W (spread W 0xffffffffffffffff 64) as bs [] with
  | fail =>
    rw [hr] at hok
    exact nomatch hok
  | ok v T =>
    have h0 : envOf A rho T 0 = 1#64 := envOf_lt rho T hA
    obtain ⟨c, n⟩ := post_same (rho := rho) hA hW h0 (fun n hn => envOf_lt rho T hn)
      (denL_spread (by omega) h0 _) as bs [] True v T hr
    exact ((n (named_envOf rho (c trivial))).2 (fun _ he => nomatch he) trivial).2

def ror (a : KT) (k : Nat) : KT := rol a (64 - k % 64)

theorem eval_ror (rho : Nat → BitVec 64) (a : KT) (k : Nat) :
    eval rho (ror a k) = BitVec.rotateRight (eval rho a) k := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [ror, eval, getLsbD_rol _ _ hz, BitVec.getLsbD_rotateRight]
  by_cases h : z < 64 - k % 64
  · rw [ite_eq_left h]
    congr 1
    omega
  · rw [ite_eq_right h, decide_eq_true hz, Bool.true_and]
    congr 1
    omega

/-! ## A round as terms -/

/-- The parity of column `x`. -/
def cT (a : Nat → KT) (x : Nat) : KT :=
  xor (xor (xor (xor (force x a) (force (x + 5) a)) (force (x + 10) a)) (force (x + 15) a))
    (force (x + 20) a)

/-- The sum that `θ` adds to column `x`. -/
def dT (a : Nat → KT) (x : Nat) : KT :=
  force ((x + 4) % 5) fun p => force ((x + 1) % 5) fun q => xor (cT a p) (rol (cT a q) 1)

/-- Lane `i` after `θ`, `ρ` and `π`. -/
def bT (a : Nat → KT) (i : Nat) : KT :=
  force (pi_source i) fun p => force (p % 5) fun x =>
    rol (xor (force p a) (dT a x)) (rho_offsets.getD p 0)

/-- Lane `i` after `χ`. -/
def chiT (a : Nat → KT) (i : Nat) : KT :=
  force ((i % 5 + 1) % 5 + 5 * (i / 5)) fun p => force ((i % 5 + 2) % 5 + 5 * (i / 5)) fun q =>
    xor (bT a i) (bic (bT a q) (bT a p))

end KT

/-- Lane `i` after a round, of the lanes `a` and the round constant `rc`. -/
def roundT (a : Nat → KT) (rc : KT) (i : Nat) : KT :=
  bif Nat.beq i 0 then .xor (KT.chiT a 0) rc else KT.force i (KT.chiT a)

/-- The word of `bT` is the lane after `θ`, `ρ` and `π`. -/
theorem KT.eval_bT (rho : Nat → BitVec 64) (a : Nat → KT) {i : Nat} (hi : i < 25) :
    (KT.bT a i).eval rho = nth i (pi (Keccak.rho (theta (lanes fun j => (a j).eval rho)))) := by
  have hp : pi_source i < 25 := by
    rw [pi_source]
    omega
  have hc : ∀ x, x < 5 → theta_c (lanes fun j => (a j).eval rho) x = (KT.cT a x).eval rho := by
    intro x hx
    simp only [theta_c, KT.cT, KT.force_eq, KT.eval]
    rw [nth_lanes _ (by omega), nth_lanes _ (by omega), nth_lanes _ (by omega),
      nth_lanes _ (by omega), nth_lanes _ (by omega)]
  rw [pi, nth_lanes _ hi, Keccak.rho, nth_lanes _ hp, theta, nth_lanes _ hp, nth_lanes _ hp, theta_d,
    hc _ (Nat.mod_lt _ (by decide)), hc _ (Nat.mod_lt _ (by decide)), rho_offset_eq _ hp]
  simp only [KT.bT, KT.dT, KT.force_eq, KT.eval]

/-- The word of `chiT` is the lane after `χ`. -/
theorem KT.eval_chiT (rho : Nat → BitVec 64) (a : Nat → KT) {i : Nat} (hi : i < 25) :
    (KT.chiT a i).eval rho =
      nth i (chi (pi (Keccak.rho (theta (lanes fun j => (a j).eval rho))))) := by
  rw [chi, nth_lanes _ hi, ← KT.eval_bT rho a hi, ← KT.eval_bT rho a (by omega),
    ← KT.eval_bT rho a (by omega), BitVec.and_comm]
  simp only [KT.chiT, KT.force_eq, KT.eval]

/-- A list of 25 words is `X` with `c` added to its first word, where each word is so. -/
private theorem map_range_eq_set (f : Nat → BitVec 64) (X : List (BitVec 64)) (c : BitVec 64)
    (hlen : X.length = 25) (h0 : f 0 = nth 0 X ^^^ c)
    (h : ∀ i, i + 1 < 25 → f (i + 1) = nth (i + 1) X) :
    (List.range 25).map f = X.set 0 (nth 0 X ^^^ c) := by
  apply List.ext_getElem
  · rw [List.length_set, hlen, List.length_map, List.length_range]
  · intro i h1 h2
    have hi : i < 25 := by rwa [List.length_set, hlen] at h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_set]
    cases i with
    | zero => rw [ite_eq_left rfl, h0]
    | succ i =>
      rw [ite_eq_right (by omega), h i hi, nth, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- The words of the 25 terms of a round are the round of the words of the lanes. The steps are
stated at variables, so that a kernel does not unfold the round to compare them. -/
theorem eval_roundT (rho : Nat → BitVec 64) (a : Nat → KT) {rc : KT} {ir : Nat}
    (hrc : rc.eval rho = round_constant ir) :
    ((List.range 25).map fun i => (roundT a rc i).eval rho) =
      keccak_round (lanes fun j => (a j).eval rho) ir := by
  have hlen (A : List (BitVec 64)) : (chi A).length = 25 := by rw [chi, length_lanes]
  have hround (A : List (BitVec 64)) : keccak_round A ir = (chi (pi (Keccak.rho (theta A)))).set 0
      (nth 0 (chi (pi (Keccak.rho (theta A)))) ^^^ round_constant ir) := by rw [keccak_round, iota]
  have h0 : (roundT a rc 0).eval rho = (KT.chiT a 0).eval rho ^^^ rc.eval rho := by
    rw [roundT, Nat.beq_refl, Bool.cond_true, KT.eval]
  have hs (i : Nat) : roundT a rc (i + 1) = KT.chiT a (i + 1) := by
    rw [roundT, show Nat.beq (i + 1) 0 = false from rfl, Bool.cond_false, KT.force_eq]
  exact (map_range_eq_set _ _ _ (hlen _)
    (h0.trans (congr (congrArg _ (KT.eval_chiT rho a (by decide))) hrc))
    fun i hi => (congrArg (KT.eval rho) (hs i)).trans (KT.eval_chiT rho a hi)).trans (hround _).symm

end FrodoAsm.Frodo
