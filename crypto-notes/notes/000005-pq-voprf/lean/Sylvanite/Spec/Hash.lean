import Mathlib
import Sylvanite.Spec.Fips202.Lanes
import Meta.Num
/-!
How Sylvanite calls SHAKE256. Every call is a query to a function from byte strings to blocks of
136 bytes; the definitions take that function `O` as an argument, so that they also apply to a
random oracle. `shakeBlock` is the function that the code computes.
-/
namespace Sylvanite
open Fips202

abbrev Byte := BitVec 8
abbrev Word := BitVec 64
/-- `digestWords` little-endian words. -/
abbrev Digest := Fin num(digestWords) → Word
/-- 136 bytes, as 17 little-endian words. -/
abbrev Block := Fin 17 → Word

namespace Hash

/-- The bytes of a list of words, each least significant byte first. -/
def bytes (ws : List Word) : List Byte := ws.flatMap bytesOfLane

/-- Word `i` of a byte string. -/
def wordAt (b : List Byte) (i : ℕ) : Word := laneOfBytes ((b.drop (8 * i)).take 8)

/-- The first 136 bytes of SHAKE256. -/
def shakeBlock (m : List Byte) : Block := fun i => wordAt (shake256 m 136) i

/-- The first words of a block. -/
def digest (b : Block) : Digest := fun i => b (i.castLE (by decide))

/-- The tag of call number `index` of the kind `domain`, both below `2 ^ 32`. -/
def tag (domain index : ℕ) : Word := BitVec.ofNat 64 (domain * 2 ^ 32 + index)

/-- The query for hashing the words `m`. -/
def hashIn (tag : Word) (m : List Word) : List Byte := bytes (tag :: m)

def hash (O : List Byte → Block) (tag : Word) (m : List Word) : Digest := digest (O (hashIn tag m))

/-- One Fiat-Shamir step. -/
def fs (O : List Byte → Block) (tag : Word) (h : Digest) (m : List Word) : Digest :=
  hash O tag (List.ofFn h ++ m)

/-- Node `i` of a Merkle tree from its children. -/
def node (O : List Byte → Block) (tag : Word) (i : ℕ) (a b : Digest) : Digest :=
  hash O (tag + BitVec.ofNat 64 i) (List.ofFn a ++ List.ofFn b)

/-- The query for a tag and byte strings, each preceded by its length in eight bytes. -/
def frame (tag : Word) (fields : List (List Byte)) : List Byte :=
  bytesOfLane tag ++ fields.flatMap fun f => bytesOfLane (BitVec.ofNat 64 f.length) ++ f

/-- The query for block `j` of a stream. -/
def streamIn (tag : Word) (seed : Digest) (sid j : Word) : List Byte :=
  hashIn tag (List.ofFn seed ++ [sid, j])

/-- The words of the blocks `B 0, B 1, …` in order. -/
def flat (B : ℕ → Block) (n : ℕ) : Word := B (n / 17) ⟨n % 17, Nat.mod_lt _ (by decide)⟩

/-- The words of a stream. The block index is taken modulo `2 ^ 64`. -/
def stream (O : List Byte → Block) (tag : Word) (seed : Digest) (sid : Word) : ℕ → Word :=
  flat fun j => O (streamIn tag seed sid (BitVec.ofNat 64 j))

/-- A word string cut into digests; words beyond the last whole digest are dropped. -/
def digests (ws : List Word) : List Digest :=
  (List.range (ws.length / num(digestWords))).map fun k => fun i : Fin num(digestWords) => ws.getD (num(digestWords) * k + i) 0

end Hash
end Sylvanite
