import Standards.Fips202.Lemmas
import Faest.Proof.Bits
/-! SHAKE128 part of the way through its input. -/
namespace Refine.Mqom.Sponge
open Faest
open scoped Standards
open Standards.Fips202 (KECCAK_p SHAKE128 pad10s1)

/-- A state, as a string of which the first 1600 bits count. -/
abbrev Cube := Nat → Bool

def rate : Nat := 1344
def store (A : Cube) : Vector Bool 1600 := .ofFn fun i => A i
def load (S : Vector Bool 1600) : Cube := fun i => S.toList.getD i false
abbrev keccakF := KECCAK_p 1600 24
def absorb (x : Bits) : Vector Bool 1600 := Standards.Fips202.absorb keccakF 1344 (by decide) x

/-- The suffix of SHAKE, and `pad10*1`. -/
def padding (n : Nat) : Bits := .replicate 5 true ++ .replicate (rate - 1 - (n + 5) % rate) false ++ .replicate 1 true

/-- The string `y` added to the state from place `p` on. -/
def add (A : Cube) (p : Nat) (y : Bits) : Cube := fun i => A i ^^ (p ≤ i && y.getD (i - p) false)

/-- The state after `x`: all whole blocks, and the rest without the permutation. -/
def partly (x : Bits) : Cube := fun i => load (absorb x) i ^^ (i < rate && x.getD (x.length / rate * rate + i) false)

theorem load_store (A : Cube) {i : Nat} (h : i < 1600) : load (store A) i = A i := by simp [load, store, h]

theorem load_eq (S : Vector Bool 1600) {i : Nat} (h : i < 1600) : load S i = S[i] := by simp [load, h]

theorem partly_nil : partly [] = fun _ => false := by
  funext i
  rw [partly, show absorb [] = Standards.zeros 1600 from rfl]
  by_cases h : i < 1600 <;> simp [-List.reduceReplicate, load, h]

theorem getD_append (x y : Bits) (i : Nat) :
    (x ++ y).getD i false = (x.getD i false ^^ (x.length ≤ i && y.getD (i - x.length) false)) := by
  by_cases h : i < x.length
  · simp [List.getElem?_append_left h, Nat.not_le.2 h]
  · simp [List.getElem?_append_right (Nat.not_lt.1 h), Nat.not_lt.1 h]

def blocks (x : Bits) (n : Nat) : Vector Bool 1600 := (List.range n).foldl (init := Standards.zeros 1600) fun S b =>
  keccakF (store fun i => load S i ^^ (i < rate && x.getD (rate * b + i) false))

theorem absorb_eq (x : Bits) : absorb x = blocks x (x.length / rate) := by
  have e : List.range (x.length / 1344) = (List.finRange (x.length / 1344)).map Fin.val :=
    List.ext_getElem (by simp) (by simp)
  rw [absorb, Standards.Fips202.absorb, blocks, rate, e, List.foldl_map]
  refine congrArg (List.foldl · _ _) (funext fun S => funext fun b => ?_)
  refine congrArg _ (Vector.ext fun i h => ?_)
  have := b.isLt
  rw [Standards.getElem_xor, Vector.getElem_cast, Vector.getElem_append]
  simp only [store, Vector.getElem_ofFn, load_eq _ h]
  split
  next c => simp [Standards.block, c, show 1344 * b.val + i < x.length by omega]
  next c => simp [c]

theorem blocks_succ (x : Bits) (n : Nat) : blocks x (n + 1) =
    keccakF (store fun i => load (blocks x n) i ^^ (i < rate && x.getD (rate * n + i) false)) := by
  rw [blocks, List.range_succ, List.foldl_append, blocks, List.foldl_cons, List.foldl_nil]

theorem blocks_append (x y : Bits) {n : Nat} (h : rate * n ≤ x.length) : blocks (x ++ y) n = blocks x n := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [Nat.mul_succ] at h
    rw [blocks_succ, blocks_succ, ih (by omega)]
    congr 2; funext i
    by_cases c : i < rate
    · rw [getD_append, decide_eq_false (show ¬x.length ≤ rate * n + i by omega)]; simp
    · simp [c]

/-- The block that `y` continues. -/
theorem block_append (x y : Bits) (h : x.length % rate + y.length ≤ rate) (i : Nat) :
    (load (absorb x) i ^^ (i < rate && (x ++ y).getD (x.length / rate * rate + i) false)) =
      add (partly x) (x.length % rate) y i := by
  rw [add, partly, Bool.xor_assoc, getD_append]
  congr 1
  simp only [rate] at h ⊢
  rw [show x.length / 1344 * 1344 + i - x.length = i - x.length % 1344 by omega]
  by_cases c : i < 1344
  · simp [c]; congr 2; apply propext; omega
  · simp [c, List.getElem?_eq_none (show y.length ≤ i - x.length % 1344 by omega)]

theorem partly_append (x y : Bits) (h : x.length % rate + y.length < rate) :
    partly (x ++ y) = add (partly x) (x.length % rate) y := by
  have e : (x ++ y).length / rate = x.length / rate := by simp only [rate, List.length_append] at h ⊢; omega
  funext i
  rw [← block_append x y (Nat.le_of_lt h), partly, absorb_eq, e, blocks_append _ _ (Nat.mul_div_le ..), absorb_eq]

theorem absorb_append (x y : Bits) (h : x.length % rate + y.length = rate) :
    absorb (x ++ y) = keccakF (store (add (partly x) (x.length % rate) y)) := by
  have e : (x ++ y).length / rate = x.length / rate + 1 := by simp only [rate, List.length_append] at h ⊢; omega
  rw [absorb_eq, e, blocks_succ, blocks_append _ _ (Nat.mul_div_le ..), ← absorb_eq, Nat.mul_comm,
    funext (block_append x y (Nat.le_of_eq h))]

theorem partly_whole {x : Bits} (h : x.length % rate = 0) : partly x = load (absorb x) := by
  funext i
  simp [partly, List.getElem?_eq_none (show x.length ≤ x.length / rate * rate + i by simp only [rate] at h ⊢; omega)]

theorem length_padding {n p : Nat} (h : 8 * p = n % rate) : n % rate + (padding n).length = rate := by
  simp only [padding, rate, List.length_append, List.length_replicate] at h ⊢; omega

theorem padding_eq (x : Bits) : x ++ [1, 1, 1, 1] ++ pad10s1 1344 (x ++ [1, 1, 1, 1]).length = x ++ padding x.length := by
  have e : ((-((x ++ [1, 1, 1, 1]).length : Nat) - 2) mod 1344).val = 1344 - 1 - (x.length + 5) % 1344 := by
    rw [Standards.val_mod, List.length_append, show ([1, 1, 1, 1] : Bits).length = 4 from rfl]; omega
  rw [padding, rate, ← e]; simp [pad10s1]

/-- The padding is the byte `1F` at its start plus the byte `80` at its end. -/
theorem add_padding (A : Cube) {n p : Nat} (h : 8 * p = n % rate) :
    add A (n % rate) (padding n) = add (add A (8 * p) (toBits 31#8)) (8 * 167) (toBits 128#8) := by
  funext i
  have a (j) : (31#8).getLsbD j = decide (j < 5) := by
    by_cases c : j < 8
    · revert j; decide
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega)]
  have b (j) : (128#8).getLsbD j = decide (j = 7) := by
    by_cases c : j < 8
    · revert j; decide
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega)]
  have c (k j) : (List.replicate k true).getD j false = decide (j < k) := by by_cases c : j < k <;> simp [c]
  have d (k j) : (List.replicate k false).getD j false = false := by by_cases c : j < k <;> simp [c]
  simp only [add, padding, getD_append, c, d, toBits_getD, a, b, Bool.xor_assoc, ← h, List.length_append, List.length_replicate]
  simp only [rate] at h ⊢
  clear a b c d
  congr 1
  by_cases 8 * p ≤ i <;> by_cases i < 8 * p + 5 <;> by_cases i = 1343 <;> grind

/-- The first bits of the output, from the state before the padding. -/
theorem getD_shake128 (x : Bits) {p d i : Nat} (h : 8 * p = x.length % rate) (hd : i < d) (hi : i < rate) :
    (SHAKE128 x d).toList.getD i false =
      load (keccakF (store (add (add (partly x) (8 * p) (toBits 31#8)) (8 * 167) (toBits 128#8)))) i := by
  rw [← add_padding _ h, ← absorb_append _ _ (length_padding h), ← padding_eq, load_eq _ (Nat.lt_trans hi (by decide))]
  have := Standards.Fips202.getElem_SPONGE keccakF pad10s1 1344 (x ++ [1, 1, 1, 1]) d (by decide) i hd
  simp only [Nat.div_eq_of_lt (show i < 1344 from hi), Nat.mod_eq_of_lt (show i < 1344 from hi), Nat.repeat] at this
  exact Eq.trans (by simp [hd]; rfl) this

end Refine.Mqom.Sponge
