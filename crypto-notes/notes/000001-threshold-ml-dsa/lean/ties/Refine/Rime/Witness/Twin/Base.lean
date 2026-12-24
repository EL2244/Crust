import Fips204.Witness.Parts
import Fips204.Witness.Vectors
import ShortLived.Proof.PackedRound
import Rime.Model.Encoding
/-! # Values of a run as natural numbers -/
namespace RimeTwin
open Common Fips204.Twin
open Rime (Block Challenge Phases)

/-- The vector that N holds from place a on, at w bits a value, each plus o. -/
def ints (n w o N a : ℕ) : Vec n ℤ := fun i => (dig w N (a + i) : ℤ) - o
def pairOf (w o N : ℕ) : Pair := (ints 5 w o N 0, ints 6 w o N 1280)
/-- A piece takes 4 bits a value, a nonce 20 bits and a challenge 2 bits. -/
def pieceOf (S : ℕ) : Pair := pairOf 4 4 S
def nonceOf (Y : ℕ) : Pair := pairOf 20 524288 Y
def ballOf (C : ℕ) : Challenge := fun k => (dig 2 C k : ℤ) - 1
/-- The vector mod m that N holds at w bits a value. -/
def rests (m n w N : ℕ) : Vec n (ZMod m) := fun i => (dig w N i : ℕ)
def phasesOf (w a0 a1 : ℕ) : Phases := ⟨.ofFn (rests (2 ^ 16) 6 16 w), .ofFn (rests (2 ^ 16) 6 16 a0), .ofFn (rests (2 ^ 16) 6 16 a1)⟩
/-- F, which is KMACXOF256 on the purpose, the counter and the label. -/
def blockOf (key : Bytes) (purpose n : ℕ) (label : Bytes) : Block := fun i =>
  Fips204.Keccak.kmacXof256 key (.ofNat 256 purpose :: Fips204.integerToBytes n 4 ++ label) (Rime.ascii "rime") i

/-- What is met in one attempt: the two nonces, the phases of the opened sum, the offset, the three places nearest to an edge,
and the candidate that is picked, with its commitment hash, its challenge and its high bits at 4 bits a value. -/
structure Try where
  (nonce1 nonce2 opened : ℕ) (shift : Fin 4096) (near0 near1 near2 : Fin (6 * 256)) (pick : Fin 8) (ct : Bytes) (ball high : ℕ)
end RimeTwin
