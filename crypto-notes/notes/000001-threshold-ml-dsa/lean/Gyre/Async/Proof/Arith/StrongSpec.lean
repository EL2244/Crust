import Gyre.Async.Statement.Circuit.Base
/-! # Reading ahead the openings that a signature reads

The proof of strong unforgeability for the signing circuit reads the signature of an accepted attempt before the
attempt ends. The winning condition is `winsStrongly` in Gyre.Async.Statement.Circuit.Signing. -/
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith
open Classical Finset

/-- Reads ahead the openings of steps 6, 7 and 8 that the signature reads: E, psi and the mask m (`lam`). It skips the
opening between psi and the mask. The mask list is empty for a rejected attempt. -/
def ahead (H : Bytes → Coin.P Out) (c : Attempt) : Coin.P (List Fq × List Fq × List Fq) := do
  let (e, c) ← next H c; let (psi, c) ← next H c; let (_, c) ← next H c; let (lam, _) ← next H c
  pure (e, psi, lam)

end Gyre.Async.Arith
