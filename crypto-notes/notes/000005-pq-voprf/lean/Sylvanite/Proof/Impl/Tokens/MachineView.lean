import Sylvanite.Spec.Code.Tokens.MachineView
import Sylvanite.Gen.Tokens.Machine
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Proof.Math.Tokens.Lib
/-! How the values of accept.rs and machine.rs are read as values of the model. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client

theorem L_bare : L.bare = bare := rfl
theorem L_allows (a b) : L.allows a b = true ↔ AllowsOrigin a b := by simp [lib]
theorem L_sha : L.sha = sha256 := rfl

def resV {α β} (f : α → β) : core.result.Result α RErr → Except Err β
  | .Ok a => .ok (f a)
  | .Err e => .error (errV e)

abbrev consV := consistentV

def offerV (o : auth.Offer) : Client.Offer := ⟨challengeV o.challenge, o.token_key.map vV, vV o.extensions⟩
def walletV (w : record.Wallet) : Wallet Bytes Bytes := ⟨w.version.val, w.held.val.map credV⟩

/-- The code's next position, action and memory are those of the model, and the invariant holds. -/
def Sim (c : accept.Config) (r : machine.At × machine.Action) (m : machine.Memory) (x : Next L Bytes Bytes Bytes) : Prop :=
  memV m = x.1 ∧ atV r.1 = x.2.1 ∧ actionV r.2 = x.2.2.bytes ∧ x.2.1.Inv (cfgV c)

end Sylvanite.Impl.Tok.Cl
