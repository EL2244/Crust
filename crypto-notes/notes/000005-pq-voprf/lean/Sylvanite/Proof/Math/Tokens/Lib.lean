import Sylvanite.Spec.Math.Tokens.Lib
import Sylvanite.Proof.Math.Tokens.System
import Sylvanite.Proof.Math.Tokens.Record
import Sylvanite.Proof.Math.Tokens.AuthModel
import Sylvanite.Proof.Math.Tokens.JsonModel
import Sylvanite.Spec.Tokens.Sha256
/-!
Conditions on the machine over byte strings: `End.Ok` bounds the extensions of a shown token, and `At.Inv` is its
invariant.
-/
namespace Sylvanite.Tok.Client

variable {pd : ℕ → Bytes}

def End.Ok : End Bytes Bytes → Prop
  | .show x => x.ext.length ≤ 256
  | _ => True

/-- What the code needs in order not to panic. -/
def At.Inv (c : Config (lib pd)) : At (lib pd) Bytes Bytes → Prop
  | .idle | .forgetRead | .forgetSwap => True
  | .dueRead p => p.ext.length ≤ 256 ∧ p.cell < c.cells.length
  | .list p .. | .dueSwap p | .takeRead p => p.ext.length ≤ 256
  | .takeSwap x => x.ext.length ≤ 256
  | .keyRead p e | .keyCheck p e _ | .keyOld p e _ | .keyGet p e _ | .keyNew p e _ _ | .keySwap p e
  | .beginRead p e _ | .beginSwap p e _ | .nonces p e => p.ext.length ≤ 256 ∧ e.key.length ≤ 128
  | .keySeal p e _ short => p.ext.length ≤ 256 ∧ e.key.length ≤ 128 ∧ short.length ≤ 2 ^ 20
  | .blind p e ns reqs => p.ext.length ≤ 256 ∧ e.key.length ≤ 128 ∧ ns.length = c.kind.outputs * c.count ∧
      reqs.length < c.count ∧ ∀ r ∈ reqs, r.length ≤ 2 ^ 18
  | .post p e ns => p.ext.length ≤ 256 ∧ e.key.length ≤ 128 ∧ ns.length = c.kind.outputs * c.count
  | .finalize p e ns as parts i => p.ext.length ≤ 256 ∧ e.key.length ≤ 128 ∧
      ns.length = c.kind.outputs * c.count ∧ parts.length = c.count ∧ i < c.count ∧ as.length = i * c.kind.outputs
  | .addRead _ got | .addSwap _ got => (got ≠ [] ∧ got.length ≤ 1024) ∧ ∀ x ∈ got, x.ext.length ≤ 256
  | .refundRead _ e _ | .refundSwap _ e _ => e.Ok

end Sylvanite.Tok.Client
