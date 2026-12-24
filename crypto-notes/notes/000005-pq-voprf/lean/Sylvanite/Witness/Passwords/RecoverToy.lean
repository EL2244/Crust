import Sylvanite.Witness.Passwords.Recover
/-!
A scheme `clear` that sends its input in the clear.
-/
open ENNReal
namespace Sylvanite.Pw.Recover
open Final Final.Model

/-- The first `n` bytes, padded with zeros. -/
def norm (n : ℕ) (x : Bytes) : Bytes := (List.range n).map fun i => x.getD i 0
theorem norm_eq {n : ℕ} {x : Bytes} (h : x.length = n) : norm n x = x :=
  List.ext_getElem (by simp [norm, h]) fun i h1 h2 => by simp [norm, h2]

/-- The request is the first input, cut or padded to the digest length, and every output is empty. -/
noncomputable def clear : Scheme Bytes H Unit where
  SK := Unit
  CK := Unit
  St := Unit
  nOut := 1
  out := PMF.pure []
  seed := PMF.pure []
  master := PMF.pure []
  derive _ _ := pure []
  keyGen _ := pure ((), some ((), []))
  secret _ := []
  ref _ := []
  blindEval _ _ _ := pure ((), some [])
  evaluate _ _ _ := pure ((), some [])
  verify _ _ _ y := pure ((), y = [])
  upkeep _ := pure ((), some [])
  reqId := id
  validate _ _ := pure ((), some ())
  shorten _ := pure none
  stored _ _ := pure ((), none)
  cref _ := []
  blind _ _ xs := pure ((), some (norm num(digestBytes) (xs.headD []), ()))
  finalize _ _ := pure (((), some [[]]), ())
  fn _ _ _ _ := pure (some [])

end Sylvanite.Pw.Recover
