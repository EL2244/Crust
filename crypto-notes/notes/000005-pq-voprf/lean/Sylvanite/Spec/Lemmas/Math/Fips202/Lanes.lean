import Sylvanite.Spec.Fips202.Lanes
/-!
# Keccak-f[1600] and the sponge on lanes, for proofs about programs

No claim depends on these definitions: `keccakF_eq` and `shake256_eq` prove them equal to FIPS 202 of note 000014.
A state is a list of 25 lanes, lane `(x, y)` at position `x + 5 * y`; `lane` reduces `x` and `y` modulo 5.
-/
namespace Sylvanite.Fips202

/-- Lane `(x, y)`. -/
def lane (a : List (BitVec 64)) (x y : Nat) : BitVec 64 := a.getD (x % 5 + 5 * (y % 5)) 0#64

/-- The state whose lane `(x, y)` is `f x y`. -/
def ofLanes (f : Nat → Nat → BitVec 64) : List (BitVec 64) :=
  (List.range 25).map fun k => f (k % 5) (k / 5)

/-- Section 3.2.1, algorithm 1. `(x + 4) % 5` is `(x - 1) mod 5`; bit `(z - 1) mod w` of a lane
is bit `z` of the lane rotated by 1. -/
def theta (a : List (BitVec 64)) : List (BitVec 64) :=
  let c := (List.range 5).map fun x =>
    lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  let d := (List.range 5).map fun x =>
    c.getD ((x + 4) % 5) 0#64 ^^^ (c.getD ((x + 1) % 5) 0#64).rotateLeft 1
  ofLanes fun x y => lane a x y ^^^ d.getD x 0#64

/-- The offsets of algorithm 2, `(t + 1)(t + 2) / 2`, modulo 64, at position `x + 5 * y`. -/
def rhoOffsets : List Nat :=
  [ 0,  1, 62, 28, 27,
   36, 44,  6, 55, 20,
    3, 10, 43, 25, 39,
   41, 45, 15, 21,  8,
   18,  2, 61, 56, 14]

/-- Section 3.2.2, algorithm 2. -/
def rho (a : List (BitVec 64)) : List (BitVec 64) :=
  ofLanes fun x y => (lane a x y).rotateLeft (rhoOffsets.getD (x + 5 * y) 0)

/-- Section 3.2.3, algorithm 3: `A'[x, y] = A[(x + 3y) mod 5, x]`. -/
def pi (a : List (BitVec 64)) : List (BitVec 64) :=
  ofLanes fun x y => lane a (x + 3 * y) x

/-- Section 3.2.4, algorithm 4. -/
def chi (a : List (BitVec 64)) : List (BitVec 64) :=
  ofLanes fun x y => lane a x y ^^^ (~~~ lane a (x + 1) y &&& lane a (x + 2) y)

/-- Section 3.2.5: the lane `RC` of algorithm 6 for round indices 0 to 23. -/
def roundConstants : List (BitVec 64) :=
  [0x0000000000000001#64, 0x0000000000008082#64, 0x800000000000808a#64, 0x8000000080008000#64,
   0x000000000000808b#64, 0x0000000080000001#64, 0x8000000080008081#64, 0x8000000000008009#64,
   0x000000000000008a#64, 0x0000000000000088#64, 0x0000000080008009#64, 0x000000008000000a#64,
   0x000000008000808b#64, 0x800000000000008b#64, 0x8000000000008089#64, 0x8000000000008003#64,
   0x8000000000008002#64, 0x8000000000000080#64, 0x000000000000800a#64, 0x800000008000000a#64,
   0x8000000080008081#64, 0x8000000000008080#64, 0x0000000080000001#64, 0x8000000080008008#64]

/-- Section 3.2.5, algorithm 6, steps 1 and 4: lane (0, 0) is xored with `RC`. -/
def iota (rc : BitVec 64) : List (BitVec 64) → List (BitVec 64)
  | [] => []
  | w :: r => (w ^^^ rc) :: r

/-- Section 3.3: `Rnd(A, i_r)`, with `rc` the round constant of `i_r`. -/
def round (a : List (BitVec 64)) (rc : BitVec 64) : List (BitVec 64) :=
  iota rc (chi (pi (rho (theta a))))

/-- KECCAK-p[1600, 24], algorithm 7, which is KECCAK-f[1600] (section 3.4). -/
def keccakF (a : List (BitVec 64)) : List (BitVec 64) := roundConstants.foldl round a

/-! ## The sponge. `rate` is in bytes -/

/-- The 200 bytes of a state. -/
def bytesOfState (s : List (BitVec 64)) : List (BitVec 8) := s.flatMap bytesOfLane

/-- Algorithm 8, step 6, for one block. -/
def absorbBlock (s : List (BitVec 64)) (b : List (BitVec 8)) : List (BitVec 64) :=
  keccakF (xorBlock s b)

/-- Algorithm 8, steps 5 and 6, for a string of whole blocks. -/
def absorb (rate : Nat) (s : List (BitVec 64)) (p : List (BitVec 8)) : List (BitVec 64) :=
  (blocks rate (p.length / rate) p).foldl absorbBlock s

/-- Algorithm 8, steps 7 to 10: the first `n` blocks that are squeezed out of `s`. -/
def squeeze (rate : Nat) : Nat → List (BitVec 64) → List (BitVec 8)
  | 0, _ => []
  | n + 1, s => (bytesOfState s).take rate ++ squeeze rate n (keccakF s)

/-- Algorithm 8, steps 1 to 6: the state after all of the padded message has been absorbed. -/
def absorbed (rate : Nat) (suffix : BitVec 8) (m : List (BitVec 8)) : List (BitVec 64) :=
  absorb rate zeroState (pad rate suffix m)

/-- SPONGE[KECCAK-p[1600, 24], pad10*1, 8 * rate](m || suffix bits, 8 * n): `n` bytes. -/
def sponge (rate : Nat) (suffix : BitVec 8) (m : List (BitVec 8)) (n : Nat) : List (BitVec 8) :=
  (squeeze rate ((n + rate - 1) / rate) (absorbed rate suffix m)).take n

/-- Bytes `i` to `i + n` of the output for `m`. -/
def slice (rate : Nat) (suffix : BitVec 8) (m : List (BitVec 8)) (i n : Nat) : List (BitVec 8) :=
  (sponge rate suffix m (i + n)).drop i

def shake256Slice (m : List (BitVec 8)) (i n : Nat) : List (BitVec 8) := slice 136 0x1f#8 m i n

end Sylvanite.Fips202
