import Spec.Keccak
/-!
# SHA-3 and SHAKE on bytes and lanes

The forms with which the proofs compute. `Proof/Twin/Sponge.lean` proves them equal to those of note 000014.
-/
namespace PQ.Spec

/-- The first `n` bytes of a stream. -/
def take (s : Nat → Byte) (n : Nat) : List Byte := (List.range n).map s

namespace Keccak

def lane (a : State) (x y : Nat) : Lane := a.getD (x % 5 + 5 * (y % 5)) 0

/-- The state whose lane `(x, y)` is `f x y`. -/
def build (f : Nat → Nat → Lane) : State := (List.range 25).map fun i => f (i % 5) (i / 5)

/-- The offsets of ρ, by index. -/
def offsets : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

def theta (a : State) : State :=
  let c := (List.range 5).map fun x => lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  let d := (List.range 5).map fun x => c.getD ((x + 4) % 5) 0 ^^^ (c.getD ((x + 1) % 5) 0).rotateLeft 1
  build fun x y => lane a x y ^^^ d.getD x 0

def rho (a : State) : State := build fun x y => (lane a x y).rotateLeft (offsets.getD (x + 5 * y) 0)

def pi (a : State) : State := build fun x y => lane a (x + 3 * y) x

def chi (a : State) : State := build fun x y => lane a x y ^^^ (~~~ lane a (x + 1) y &&& lane a (x + 2) y)

def iota (rc : Lane) (a : State) : State := build fun x y => if x = 0 ∧ y = 0 then lane a 0 0 ^^^ rc else lane a x y

def round (a : State) (rc : Lane) : State := iota rc (chi (pi (rho (theta a))))

@[reducible] def onLanes : Perm := ⟨round, fun _ _ => by simp [round, iota, build]⟩

variable [Perm]

/-- Byte `j` of a state. -/
def byte (a : State) (j : Nat) : Byte := BitVec.ofNat 8 ((a.getD (j / 8) 0).toNat >>> (8 * (j % 8)))

/-- Byte `i` of what is squeezed from the state `a`. -/
def squeeze (rate : Nat) (a : State) (i : Nat) : Byte := byte (Nat.repeat permute (i / rate) a) (i % rate)

def sponge (rate : Nat) (suffix : Byte) (m : List Byte) : Nat → Byte := squeeze rate (absorb rate (pad rate suffix m))

/-! The same, block by block, for efficient execution. -/

def blocks (rate : Nat) : Nat → State → List Byte
  | 0, _ => []
  | n + 1, a => take (byte a) rate ++ blocks rate n (permute a)

theorem repeat_permute (n : Nat) (a : State) : Nat.repeat permute n (permute a) = Nat.repeat permute (n + 1) a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat] at *; rw [ih]

theorem blocks_eq {rate : Nat} (h : 0 < rate) (n : Nat) (a : State) : blocks rate n a = take (squeeze rate a) (rate * n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [blocks, ih, Nat.mul_succ, Nat.add_comm (rate * n), take, take, take, List.range_add, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun i hi => ?_
      have := List.mem_range.1 hi
      simp [squeeze, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, Nat.repeat]
    · refine List.map_congr_left fun i _ => ?_
      simp [squeeze, Nat.add_div_left _ h, repeat_permute]

def spongeTake (rate : Nat) (suffix : Byte) (m : List Byte) (n : Nat) : List Byte :=
  (blocks rate (n / rate + 1) (absorb rate (pad rate suffix m))).take n

theorem spongeTake_eq {rate : Nat} (h : 0 < rate) (suffix : Byte) (m : List Byte) (n : Nat) :
    spongeTake rate suffix m n = take (sponge rate suffix m) n := by
  have : n ≤ rate * (n / rate + 1) := Nat.le_of_lt (Nat.lt_mul_div_succ n h)
  rw [spongeTake, blocks_eq h, take, ← List.map_take, List.take_range, Nat.min_eq_left this]; rfl

end Keccak

open Keccak
variable [Perm]

/-- The output of SHAKE128 and SHAKE256, byte by byte. -/
def shake128 (m : List Byte) : Nat → Byte := sponge 168 0x1f m
def shake256 (m : List Byte) : Nat → Byte := sponge 136 0x1f m

/-- Their first `n` bytes. -/
def shake128Take (m : List Byte) (n : Nat) : List Byte := take (shake128 m) n
def shake256Take (m : List Byte) (n : Nat) : List Byte := take (shake256 m) n

/-- SHA3 with a digest of `d` bytes (28, 32, 48 or 64). -/
def sha3 (d : Nat) (m : List Byte) : List Byte := take (sponge (200 - 2 * d) 0x06 m) d

def shake128Fast (m : List Byte) (n : Nat) : List Byte := spongeTake 168 0x1f m n
def shake256Fast (m : List Byte) (n : Nat) : List Byte := spongeTake 136 0x1f m n
def sha3Fast (d : Nat) (m : List Byte) : List Byte :=
  if d < 100 then spongeTake (200 - 2 * d) 0x06 m d else take (sponge (200 - 2 * d) 0x06 m) d

omit [Perm]

@[csimp] theorem shake128Take_eq : @shake128Take = @shake128Fast := by
  funext _ m n; exact (spongeTake_eq (by decide) ..).symm
@[csimp] theorem shake256Take_eq : @shake256Take = @shake256Fast := by
  funext _ m n; exact (spongeTake_eq (by decide) ..).symm
@[csimp] theorem sha3_eq : @sha3 = @sha3Fast := by
  funext _ d m; unfold sha3Fast; split
  · exact (spongeTake_eq (by omega) ..).symm
  · rfl

end PQ.Spec
