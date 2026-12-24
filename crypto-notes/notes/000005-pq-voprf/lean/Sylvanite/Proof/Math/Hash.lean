import Meta.Num
import Sylvanite.Spec.Lemmas.Math.Hash
import Sylvanite.Spec.Hash
import Sylvanite.Spec.Lemmas.Eqns.Math.Fips202.Incremental
/-!
Lemmas on hashing: the word at the start of a frame, sums of tags, a block as SHAKE256 on bits, and the number of
digests.
-/
namespace Sylvanite.Hash
open Fips202

theorem wordAt_frame (t : Word) (f : List (List Byte)) : wordAt (frame t f) 0 = t := wordAt_zero ..

theorem tag_add (d i j : ℕ) : tag d i + BitVec.ofNat 64 j = tag d (i + j) := by
  unfold tag; rw [← BitVec.ofNat_add, Nat.add_assoc]

open Standards in
/-- A block is the first 1088 bits of SHAKE256 as FIPS 202 defines it on bits. -/
theorem shakeBlock_bits (m : List Sylvanite.Byte) :
    bitsOfBytesLsb (bytes (List.ofFn (shakeBlock m))) = (Standards.Fips202.SHAKE256 (bitsOfBytesLsb m) 1088).toList := by
  rw [bytes_shakeBlock, shake256]; exact bitsOfBytesLsb_bytesOfBitsLsb (n := 136) _

theorem length_digests (ws : List Word) : (digests ws).length = ws.length / num(digestWords) := by simp [digests]

end Sylvanite.Hash
