import Sylvanite.Witness.TokDesk.Play
import Sylvanite.Proof.Impl.Tokens.DeskParts
/-!
The OPRF that the family plays: the scheme `toyS`, its client simulator `toyX`, and the functions `toyShort` and
`toyMac`.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind

abbrev Toy := Comp Empty (fun _ => Unit)

/-- A public key is its own name. Only the client's side is used. -/
@[reducible] noncomputable def toyS : Scheme Empty (fun _ => Unit) Unit where
  SK := Unit
  CK := Bytes
  St := Unit
  nOut := 1
  out := PMF.pure []
  seed := PMF.pure []
  master := PMF.pure []
  derive _ _ := pure []
  keyGen _ := pure ((), none)
  secret _ := []
  ref _ := []
  blindEval _ _ _ := pure ((), none)
  evaluate _ _ _ := pure ((), none)
  verify _ _ _ _ := pure ((), false)
  upkeep _ := pure ((), none)
  reqId := id
  validate pk r := pure ((), if (∀ x ∈ r, pk = x) ∧ num(digestBytes) ≤ pk.length then some pk else none)
  shorten pk := pure (some pk)
  stored sh r := pure ((), if sh = r then some r else none)
  cref := id
  blind _ _ _ := pure ((), none)
  finalize s _ := pure (((), none), s)
  fn _ _ _ _ := pure (some [])

@[reducible] noncomputable def toyX : toyS.ClientSim where
  St := ℕ × Bool
  Dev := Unit
  start _ _ lens := pure ((), some ([], lens.length, true))
  finish s r := pure (((), if s.2 ∧ r.head? = some 0 then some (.replicate s.1 ()) else none), s.1, false)
  one := ()
  fn _ _ _ _ := pure (some [])

def toyShort (pk : Bytes) : Toy (Option Bytes) := pure (some pk)
def toyMac (_ _ : Bytes) : Toy Bytes := pure (.replicate num(digestBytes) 0)

end Sylvanite.Tok.Desk.Weak
