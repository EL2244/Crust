import Common.Hops.Statement.ExpandA
import Refine.MoulinMajorityFull.Proof.Game.Field
import Rust.Std.Bytes
import MoulinMajority.Model.Bytes.Wire
/-! # The tables of the oracles and of ML-KEM, as the translated code reads them

The translated code takes the oracles as fixed tables. An instance of the class MoulinMajority.Rust.Ext holds them, and that
class extends Tables. They are the tables of the game on bytes: the hash, G and the PRF, then H, ExpandA and the rows
that G gives at "tie", and ML-KEM. These rows are the weights of the test in key generation that binds the shares of
s1 mod q to those mod P (moved.rs).

Five further fields give what the code can read and the game does not. SHAKE256 serves as H of FIPS 204, and the
coordinator's hash of long messages reads it too. Its first 256 bytes are H's answer. hx holds the rest, on which no
value depends unless SampleInBall runs past 256 bytes. SHAKE128 serves ExpandA. At the input of an entry of A its
first 1,344 bytes are a stream of ux with its first 256 values below q replaced by the transform of that entry
(Proof.FipsShake), and x128 holds all other bytes. So the tables leave out a stream on which ExpandA needs more than
1,344 bytes, and only the claims on uniform streams in the folder Stock pay for that case. more holds the bytes of G
and of the PRF past the end of the game's streams, which no draw of the game reads, and align stands for an address,
on which no value depends. -/
open Common Common.ExpandA Moulin.Engine MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora)

/-- The tables of the oracles and of ML-KEM. -/
structure Tables where
  /-- The hash, G and the PRF. -/
  (fn : (f : Fun) → f.Ans)
  /-- H, ExpandA and the rows of G at "tie". -/
  (ora : (z : Ora) → z.Ans)
  /-- The scheme that stands for ML-KEM, with its tests on keys and ciphertexts. -/
  (K : Kem)
  /-- The code's input check of a host key. It is free here, and the claims tie it to the test of K on keys, by a premise
  or by their choice of tables. -/
  (valid : Bytes → Bool)
  /-- The bytes of SHAKE256 from place 256 on. -/
  (hx : Bytes → ℕ → Fin 256)
  /-- For each seed, row and column of a matrix A, a stream of 1,344 bytes that holds at least 256 values below q. So at
  the tables ExpandA never reads past these bytes. -/
  (ux : Spot → Full)
  /-- SHAKE128 at all other inputs and places. -/
  (x128 : Bytes → ℕ → Fin 256)
  /-- The bytes of G and of the PRF from place 2^25 on. -/
  (more : Fun → ℕ → Fin 256)
  /-- A number whose rest mod 4 is the place at which Four aligns its buffer. -/
  (align : ℕ)
namespace Tables
variable (X : Tables)
/-- The value of a program whose calls get the given answers. At a draw it takes a chosen element of the support, so it is
the program's one value where the program draws nothing. -/
def ev {Q : Type} {R : Q → Type} {α : Type} (answer : (q : Q) → R q) : Prog Q R α → α
  | .ret a => a
  | .draw p k => ev answer (k p.support_nonempty.some)
  | .ask q k => ev answer (k (answer q))
/-- A call of the hash, G or the PRF, as the game's callFun answers it. At an input of G at "tie" that names a row of
weights, the first 1,280 bytes are that row of ora. -/
def call : (f : Fun) → f.Ans
  | .g s y => if h : s = label "tie" ∧ ∃ x : Dig × Omega × Fin 21, y = encode [List.ofFn x.1, MoulinMajority.pack [(false, 12)] (ofP (nth x.2.1)), le 2 x.2.2] then
      let x := h.2.choose; fun n => if n.val < 1280 then nth (X.ora (.tie x.1 x.2.1) x.2.2) n else X.fn (.g s y) n
    else X.fn (.g s y)
  | f => X.fn f
/-- The hash under the label s, on the encoded parts. -/
def hashOf (s : String) (parts : List Bytes) : Dig := X.call (.hash (encode (label s :: parts)))
/-- G under the label s, on the encoded parts. -/
def gOf (s : String) (parts : List Bytes) : MoulinMajority.Stream := X.call (.g (label s) (encode parts))
/-- The PRF under a key and the label s, on the encoded parts. -/
def prfOf (key : Bytes) (s : String) (parts : List Bytes) : MoulinMajority.Stream := X.call (.prf key (label s) (encode parts))
/-- SHAKE256 on y: the 256 bytes of H's answer, and then hx. -/
def shake256 (y : Bytes) (i : ℕ) : Fin 256 := if h : i < 256 then X.ora (.h y) ⟨i, h⟩ else X.hx y i
end Tables
/-- The least count from c on that is p modulo 4. -/
def upTo (p c : ℕ) : ℕ := c + (p % 4 + 4 - c % 4) % 4
/-- The order number of a committee's label: its first 8 bytes, low byte first. -/
def orderNo (label : Bytes) : ℕ := (label.take 8).foldr (fun b a => b.val + 256 * a) 0
end Refine.MoulinMajorityFull
