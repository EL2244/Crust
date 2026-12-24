import Sylvanite.Spec.Ind.Core
import Sylvanite.Spec.Tokens.Hosted
import Sylvanite.Spec.Code.Tokens.MachineView
import Sylvanite.Spec.Math.Tokens.Pub
/-!
Parts of the game of Spec/Tokens/Desk.lean and of the simulator of Spec/Tokens/DeskSim.lean: access to a record, the MAC keys,
stored tokens without their secrets, and the making of a token when it is shown.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind

open Classical in
/-- Reading and compare-and-swap of a record, with faults as in Spec/Tokens/Unlink.lean. -/
noncomputable def access (cur : Bytes) (fault : Option Bool) : Option (Bytes × Bytes) → Event × Bytes
  | none => (if fault.isSome then .Failed .Store else ofBytes cur, cur)
  | some (old, new) => (if fault.isSome then .Failed .Store else .Flag (cur = old),
      if cur = old ∧ fault ≠ some false then new else cur)

/-- The MAC keys, by the number of the client. -/
class Secrets where key : ℕ → Array U8 32#usize
def secret [Secrets] (c : accept.Config) (n : ℕ) : Array U8 32#usize := if c.sealed then Secrets.key n else .repeat _ 0#u8

/-- A stored token without nonce and authenticator: type, challenge digest, key id, extensions and the time at which it ends. -/
abbrev Blank := Client.Cred Unit Unit
/-- The number of the wallet's version, and its tokens. -/
abbrev Stock := Client.Wallet Unit Unit

def blanks (b : Bytes) : Stock := (Client.decWallet b).elim ⟨0, []⟩ (.map (fun _ => ()) fun _ => ())

abbrev Sim {Q R} (M : Model Q R) (Leak D : Type) := M.Adv (Core D) (Core.Ans Leak)
abbrev Ev := Client.Event Unit Unit Stock

def plain (ev : Event) : Ev := Client.Event.map (fun _ => ()) (fun _ => ()) blanks (eventV ev).plain

variable {Q : Type} {R : Q → Type} {M : Model Q R} {Leak D : Type} (one : D)

/-- A token gets its nonce, and its authenticator under the key `ref`, when it is shown. -/
noncomputable def mint (ref : Bytes) (x : Blank) : Sim M Leak D Cl.V := do
  let ν ← Comp.coin (PMF.uniformOfFintype (Fin 32 → Byte))
  let x : Client.Cred Bytes Bytes := x.map (fun _ => List.ofFn ν) fun _ => []
  let y ← call (RG := Core.Ans Leak) (.value ref x.ext one x.inp.bytes)
  pure ((toVec { x with auth := y }.header).getD (.new _))

end Sylvanite.Tok.Ind
