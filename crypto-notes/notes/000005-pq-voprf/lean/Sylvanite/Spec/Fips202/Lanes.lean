import Standards.Fips202
/-!
# SHAKE256 on bytes, and the bytes and lanes of a sponge

FIPS 202 is that of note 000014. Bytes fill the 64-bit lanes of a state in order, eight to a lane, the first byte least
significant (section 3.1.2 with appendix B.1).
-/
namespace Sylvanite.Fips202

open Standards Standards.Fips202 in
/-- The first `n` bytes of SHAKE256. The first bit of a byte is its least significant. -/
@[irreducible] def shake256 (m : List (BitVec 8)) (n : Nat) : List (BitVec 8) :=
  (bytesOfBitsLsb (SHAKE256 (bitsOfBytesLsb m) (8 * n))).toList

/-- Up to eight bytes as a lane, the first least significant. Missing bytes count as zero. -/
def laneOfBytes : List (BitVec 8) → BitVec 64
  | [] => 0#64
  | b :: r => laneOfBytes r <<< 8 ||| b.setWidth 64

/-- The eight bytes of a lane. -/
def bytesOfLane (w : BitVec 64) : List (BitVec 8) :=
  (List.range 8).map fun k => (w >>> (8 * k)).setWidth 8

/-- The block `b` xored into the first bytes of a state. -/
def xorBlock : List (BitVec 64) → List (BitVec 8) → List (BitVec 64)
  | [], _ => []
  | w :: r, b => (w ^^^ laneOfBytes (b.take 8)) :: xorBlock r (b.drop 8)

/-- The state of 1600 zero bits. -/
def zeroState : List (BitVec 64) := List.replicate 25 0#64

/-- The first `n` blocks of `rate` bytes of `p`. -/
def blocks (rate : Nat) : Nat → List (BitVec 8) → List (List (BitVec 8))
  | 0, _ => []
  | n + 1, p => p.take rate :: blocks rate n (p.drop rate)

/-- The message `m`, a suffix and the padding, for a sponge over any function at a rate of `rate` bytes. `suffix` holds
the bits of the suffix and the first 1 of the padding: `0x1f` for SHAKE (appendix B.2, table 6). -/
def pad (rate : Nat) (suffix : BitVec 8) (m : List (BitVec 8)) : List (BitVec 8) :=
  let q := rate - m.length % rate
  if q = 1 then m ++ [suffix ||| 0x80#8]
  else m ++ [suffix] ++ List.replicate (q - 2) 0#8 ++ [0x80#8]

end Sylvanite.Fips202
