import Consensus.Statement.Standard
import Refine.Chain.Witness.Vectors.Data
/-! # The strings that the client reads and the messages that members sign

Term a has the members 0 to 3 and term b the members 2 to 5. A member's place in its committee is its index in lists and
messages, so member 3 has the place 3 in term a and the place 1 in term b. -/
namespace Refine.Chain.Witness.Vectors
open Fips204 (Bytes)
open _root_.Consensus (Subject ascii be)

/-- The encodings of the two committees. -/
def committeeA : Bytes := [0, 4] ++ id0 ++ keyA0 ++ id1 ++ keyA1 ++ id2 ++ keyA2 ++ id3 ++ keyA3
def committeeB : Bytes := [0, 4] ++ id2 ++ keyB2 ++ id3 ++ keyB3 ++ id4 ++ keyB4 ++ id5 ++ keyB5

/-- A list over four members: the count of members, the bitmap of the signers and their signatures. -/
def listOf (bitmap : Fin 256) (sigs : List Bytes) : Bytes := [0, 4, bitmap] ++ sigs.flatten
/-- The finalization of header 9 by the places 0, 2 and 3, its attestations by the places 0, 1 and 2, the finalization
of header 10 by the places 1, 2 and 3, and its attestations by the places 1 and 2. -/
def final9 : Bytes := listOf 0x0d [final9By0, final9By2, final9By3]
def attest9 : Bytes := listOf 0x07 [attest9By0, attest9By1, attest9By2]
def final10 : Bytes := listOf 0x0e [final10By3, final10By4, final10By5]
def attest10 : Bytes := listOf 0x06 [attest10By3, attest10By4]

/-- The subjects: header 9 in view 12 of epoch 0 on the view 11, header 10 in view 1 of epoch 1 on the view 0, and the
statements that they are final. -/
def vote9 : Subject := .finalize ⟨0, 12, 11, digest9⟩
def claim9 : Subject := .attest 9 digest9
def vote10 : Subject := .finalize ⟨1, 1, 0, digest10⟩
def claim10 : Subject := .attest 10 digest10
/-- What the member at place j signs for the subject s under a domain. -/
def signed (domain : Bytes) (j : ℕ) (s : Subject) : Bytes := ascii "simplex-lists" ++ domain ++ be 4 j ++ s.body

/-- cSHAKE256 under a label, cut at 48 bytes. -/
def labelled (label : String) (x : Bytes) : Bytes :=
  List.ofFn fun i : Fin 48 => Fips204.Keccak.cshake256 (ascii label) x i
/-- The string x with 1 added to its byte at place i, modulo 256. -/
def bump (i : ℕ) (x : Bytes) : Bytes := x.modify i (· + 1)

end Refine.Chain.Witness.Vectors
