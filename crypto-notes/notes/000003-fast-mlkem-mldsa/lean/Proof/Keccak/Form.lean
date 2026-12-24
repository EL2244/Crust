import Isa.IR
/-!
# Sums of rotated words

A form is a number: bit 64 r + v says that word v, rotated by r, is a term of the sum (modulo 2).
-/
namespace PQ.Keccak
open Isa

theorem bit_rot (x : W) (r i : Nat) (hi : i < 64) : (x.rotateLeft r).getLsbD i = x.getLsbD ((i + 64 - r % 64) % 64) := by
  rw [BitVec.getLsbD_rotateLeft]
  have := Nat.mod_lt r (show 0 < 64 by decide)
  by_cases h : i < r % 64
  · simp only [h, if_true]; congr 1; omega
  · simp only [h, if_false, hi, decide_true, Bool.true_and]; congr 1; omega

theorem rot_rot (x : W) (a b : Nat) : (x.rotateLeft a).rotateLeft b = x.rotateLeft (a + b) := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [bit_rot _ _ _ hi, bit_rot _ _ _ (Nat.mod_lt _ (by decide)), bit_rot _ _ _ hi]; congr 1; omega

theorem rot_congr (x : W) {a b : Nat} (h : a % 64 = b % 64) : x.rotateLeft a = x.rotateLeft b := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [bit_rot _ _ _ hi, bit_rot _ _ _ hi, h]

theorem rot_zero (x : W) : x.rotateLeft 0 = x := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [bit_rot _ _ _ hi]; congr 1; omega

theorem rot_xor (x y : W) (r : Nat) : (x ^^^ y).rotateLeft r = x.rotateLeft r ^^^ y.rotateLeft r := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [BitVec.getLsbD_xor, bit_rot _ _ _ hi]

theorem rot_and (x y : W) (r : Nat) : (x &&& y).rotateLeft r = x.rotateLeft r &&& y.rotateLeft r := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [BitVec.getLsbD_and, bit_rot _ _ _ hi]

theorem rot_nil (r : Nat) : (0#64).rotateLeft r = 0#64 := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [bit_rot _ _ _ hi]; simp

/-- The sum of t j over j < n. -/
def total (t : Nat → W) : Nat → W
  | 0 => 0#64
  | n + 1 => total t n ^^^ t n

theorem total_congr {t u : Nat → W} : ∀ {n}, (∀ j, j < n → t j = u j) → total t n = total u n
  | 0, _ => rfl
  | n + 1, h => by rw [total, total, total_congr fun j hj => h j (by omega), h n (by omega)]

theorem total_zero : ∀ n, total (fun _ => 0#64) n = 0#64
  | 0 => rfl
  | n + 1 => by rw [total, total_zero n]; rfl

theorem total_xor (t u : Nat → W) : ∀ n, total (fun j => t j ^^^ u j) n = total t n ^^^ total u n
  | 0 => by simp [total]
  | n + 1 => by rw [total, total, total, total_xor t u n]; ac_rfl

theorem total_add (t : Nat → W) (a : Nat) : ∀ b, total t (a + b) = total t a ^^^ total (fun j => t (a + j)) b
  | 0 => by simp [total]
  | b + 1 => by rw [← Nat.add_assoc, total, total, total_add t a b, BitVec.xor_assoc]

theorem total_rot (t : Nat → W) (r : Nat) : ∀ n, (total t n).rotateLeft r = total (fun j => (t j).rotateLeft r) n
  | 0 => rot_nil r
  | n + 1 => by rw [total, total, rot_xor, total_rot t r n]

theorem total_one (t : Nat → W) (k : Nat) : ∀ n, k < n → total (fun j => if j = k then t j else 0#64) n = t k
  | n + 1, h => by
    rw [total]
    by_cases e : n = k
    · subst e
      rw [total_congr (u := fun _ => 0#64) fun j hj => by simp; omega, total_zero, if_pos rfl, BitVec.zero_xor]
    · rw [total_one t k n (by omega), if_neg e, BitVec.xor_zero]

/-- The number of bits of a form. -/
@[irreducible] def size : Nat := 4096
theorem size_eq : size = 4096 := by unfold size; rfl

def term (e : Nat → W) (F j : Nat) : W := if F.testBit j then (e (j % 64)).rotateLeft (j / 64) else 0#64

/-- The value of a form when word v is e v. -/
def ev (e : Nat → W) (F : Nat) : W := total (term e F) size

theorem ev_xor (e : Nat → W) (F G : Nat) : ev e (Nat.xor F G) = ev e F ^^^ ev e G := by
  rw [ev, ev, ev, ← total_xor]
  refine total_congr fun j _ => ?_
  show term e (F ^^^ G) j = _
  simp only [term, Nat.testBit_xor]
  cases F.testBit j <;> cases G.testBit j <;> simp

/-- Word v, rotated by r. -/
def unit (v r : Nat) : Nat := Nat.pow 2 (Nat.add (Nat.mul 64 (Nat.mod r 64)) v)

theorem ev_unit (e : Nat → W) {v : Nat} (r : Nat) (h : v < 64) : ev e (unit v r) = (e v).rotateLeft r := by
  have m := Nat.mod_lt r (show 0 < 64 by decide)
  have := size_eq
  rw [ev, total_congr (u := fun j => if j = 64 * (r % 64) + v then (e (j % 64)).rotateLeft (j / 64) else 0#64),
    total_one (fun j => (e (j % 64)).rotateLeft (j / 64)) _ _ (by omega)]
  · rw [show (64 * (r % 64) + v) % 64 = v by omega]; exact rot_congr _ (by omega)
  · intro j _
    show term e (2 ^ (64 * (r % 64) + v)) j = _
    simp only [term, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (b := j)]

def limit : Nat := Nat.pow 2 size

def fold (G : Nat) : Nat := Nat.xor (Nat.mod G limit) (Nat.shiftRight G size)

def rotF (F r : Nat) : Nat := fold (Nat.shiftLeft (Nat.mod F limit) (Nat.mul 64 (Nat.mod r 64)))

theorem ev_fold (e : Nat → W) (G : Nat) : ev e (fold G) = total (term e G) (size + size) := by
  have := size_eq
  rw [fold, ev_xor, total_add, ev, ev]
  congr 1
  · refine total_congr fun j hj => ?_
    show term e (G % 2 ^ size) j = _
    simp [term, Nat.testBit_mod_two_pow, hj]
  · refine total_congr fun j _ => ?_
    show term e (G >>> size) j = _
    simp only [term, Nat.testBit_shiftRight, show (size + j) % 64 = j % 64 by omega]
    rw [rot_congr (a := (size + j) / 64) (b := j / 64) _ (by omega)]

theorem ev_rotF (e : Nat → W) (F r : Nat) : ev e (rotF F r) = (ev e F).rotateLeft r := by
  have m := Nat.mod_lt r (show 0 < 64 by decide)
  have := size_eq
  rw [rotF, ev_fold, ev, total_rot]
  show total (term e ((F % 2 ^ size) <<< (64 * (r % 64)))) _ = _
  generalize hk : r % 64 = k at m
  rw [show size + size = 64 * k + (size + (size - 64 * k)) by omega, total_add, total_add,
    total_congr (u := fun _ => 0#64), total_zero, total_congr (n := size - 64 * k) (u := fun _ => 0#64), total_zero,
    BitVec.zero_xor, BitVec.xor_zero]
  · refine total_congr fun j hj => ?_
    simp only [term, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, hj, Nat.le_add_right, Nat.add_sub_cancel_left,
      decide_true, Bool.true_and, ge_iff_le, show (64 * k + j) % 64 = j % 64 by omega]
    split
    · rw [rot_rot]; exact rot_congr _ (by omega)
    · exact (rot_nil r).symm
  · intro j _
    simp [term, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]; omega
  · intro j hj
    have : ¬ 64 * k ≤ j := by omega
    simp [term, Nat.testBit_shiftLeft, this]

end PQ.Keccak
