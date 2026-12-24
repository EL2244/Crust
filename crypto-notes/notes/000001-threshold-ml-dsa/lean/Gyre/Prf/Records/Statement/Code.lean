import Gyre.Prf.Words.Statement.Read
import Gyre.Records.Quantum.Statement.Stays
/-! # The written code of points and the reading of values, for many records

Points are written by the rules of `Gyre.Prf.Words.Statement.Code`, and values are read from blocks of words as in `Gyre.Prf.Words.Statement.Read`.
Inputs name members by their numbers in a record, and a number of any size has a code. -/
noncomputable section
namespace Gyre.Prf.Records
open Common Classical Quantum Gyre.Records Gyre.Records.Typed.Lifted
open Gyre.Engine (Setup)
open Gyre.Keyed (Key Digest)
open Gyre.Prf.Words (Writes write Block key digest column challenge element word family)
variable {p : Setup} {π : Primitives}

section
variable [Writes π.kem.EK] [Writes π.kem.CT] [Writes π.sig.PK]
instance : Writes (Typed.Parcel π) := ⟨fun w => write (w.ct, w.c, w.kappa, w.item)⟩
instance : Writes Typed.Job := ⟨fun | .keygen n => 0 :: write n | .sign a w B => 1 :: write (a, w, B) | .reshare a n => 2 :: write (a, n)⟩
instance : Writes (Typed.Node p π) := ⟨fun
  | .purpose a b c d e f => 0 :: write (a, b, c, d, e, f) | .record a b => 1 :: write (a, b) | .link a b => 2 :: write (a, b)
  | .key a b => 3 :: write (a, b) | .name a b c => 4 :: write (a, b, c) | .task a b c d => 5 :: write (a, b, c, d) | .matrix a => 6 :: write a
  | .objection a b => 7 :: write (a, b) | .hello a b c d => 8 :: write (a, b, c, d) | .gift a => 9 :: write a
  | .given a b c d => 10 :: write (a, b, c, d) | .receipt a b => 11 :: write (a, b) | .list a b c => 12 :: write (a, b, c)
  | .head a b c => 13 :: write (a, b, c) | .gamma a b c => 14 :: write (a, b, c) | .parcel a => 15 :: write a
  | .statement a b c d => 16 :: write (a, b, c, d) | .group a b => 17 :: write (a, b) | .body a => 18 :: write a | .message a => 19 :: write a
  | .approval a b => 20 :: write (a, b) | .first a b c => 21 :: write (a, b, c) | .next a b => 22 :: write (a, b)⟩
instance : Writes (Typed.In p π) := ⟨fun
  | .mask a b c d e f g => 0 :: write (a, b, c, d, e, f, g) | .kappa a b c d => 1 :: write (a, b, c, d) | .stream a b c d => 2 :: write (a, b, c, d)
  | .half a b c d => 3 :: write (a, b, c, d) | .tagKey a b c d => 4 :: write (a, b, c, d) | .tag a b c d e => 5 :: write (a, b, c, d, e)
  | .pad a b c d e f => 6 :: write (a, b, c, d, e, f) | .give a b c d e f => 7 :: write (a, b, c, d, e, f) | .coin a => 8 :: write a
  | .hash a => 9 :: write a | .nonce a b c d => 10 :: write (a, b, c, d)⟩
instance : Writes (Records.Late.In (kinds p π)) := ⟨fun
  | .hash a => 0 :: write (α := Typed.Node p π) a | .kappa a b c d => 1 :: write (α := Key × Digest × ℕ × ℕ) (a, b, c, d)
  | .challenge a => 2 :: write (α := Digest) a | .stream a b c d => 3 :: write (α := Key × Digest × ℕ × ℕ) (a, b, c, d)
  | .pad a b c d e f => 4 :: write (α := Option Key × Digest × Digest × (Fin (p.N + 1) × Fin (2 ^ 25)) × ℕ × ℕ) (a, b, c, d, e, f)⟩
end

def typed : (x : Typed.In p π) → Block → x.Out
  | .mask .. | .half .. | .tagKey .. | .tag .. => (key · 0) | .kappa .. | .hash _ | .nonce .. => digest
  | .stream .. | .pad .. | .give .. => column | .coin _ => challenge
def late : (x : Records.Late.In (kinds p π)) → Block → x.Out
  | .hash _ | .kappa .. => digest | .challenge _ => challenge | .stream .. => column | .pad .. => fun w => element (word w 0)
/-- The values of the online forgers. An address has one key for each number up to `p.T`. -/
def wide : (z : Both p π ⊕ Column p) → Block → Wide.Out z
  | .inl (.inl (.inl x)) | .inl (.inl (.inr (.inl x))) => typed x
  | .inl (.inl (.inr (.inr _))) => fun w i => key w i
  | .inl (.inr x) => late x | .inr _ => column
variable (p π) [Writes π.kem.EK] [Writes π.kem.CT] [Writes π.sig.PK]
/-- The families of the parties over the service and of the online forgers. -/
def forParties : Family (Typed.In.Out (p := p) (π := π)) := family typed
def forForgers : Family (Wide.Out (p := p) (π := π)) := family wide
end Gyre.Prf.Records
