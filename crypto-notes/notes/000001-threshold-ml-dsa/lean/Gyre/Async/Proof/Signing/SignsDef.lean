import Gyre.Async.Proof.Runs.RunTrue
import Gyre.Async.Proof.Signing.SignsOk
import Gyre.Async.Statement.Game.Values
/-! # The run that signs: shared definitions

This module defines the objects shared by the proofs about a run that produces a signature. The run is first built
with no corrupt party, from lemmas about a calm session of four members. It is then carried to the setup in which
party 3 is corrupt. The matrix A, the key, all shares, the keys and the offsets are 0. The streams supply the fresh
values `W`. -/
open Common
noncomputable section
namespace Gyre.Async.Base.Wit
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Classical

/-- The commitment matrix B1 = (1, 2, 4, ..., 2^13). Column `j` has the entry 2^j in degree 0 and 0 elsewhere. It maps the
bits at one place of the 14 polynomials to the number that these bits write. -/
def com : Com := fun _ j e => if e = 0 then 2 ^ j.val else 0
def key : Key := ⟨0, 0, 0⟩
/-- The value of row `r` that dealer `i` deals. It is built from `W (3 r)`, `W (3 r + 1)` and `W (3 r + 2)`. For each `g`
in 0, 1, 2, the sum over the dealers of i^g times these values is `W (3 r + g)`. Dealers other than 1, 2 and 3 deal 0. -/
def row (W : ℕ → Fq) (i r : ℕ) : Fq := let a := W (3 * r); let b := W (3 * r + 1); let c := W (3 * r + 2)
  if i = 1 then 2⁻¹ * (6 * a - 5 * b + c) else if i = 2 then -3 * a + 4 * b - c
  else if i = 3 then 2⁻¹ * (2 * a - 3 * b + c) else 0

end Gyre.Async.Base.Wit
