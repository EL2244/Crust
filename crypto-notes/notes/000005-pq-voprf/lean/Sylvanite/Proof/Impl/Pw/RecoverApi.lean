import Sylvanite.Proof.Impl.Pw.RecoverPlays
import Sylvanite.Proof.Impl.Pw.PlayApi
import Sylvanite.Proof.Math.Passwords.RevealDefs
import Sylvanite.Proof.Math.Passwords.ToolsRun
import Sylvanite.Proof.Math.Passwords.ToolsFlat
import Sylvanite.Proof.Math.Passwords.BridgeOk
import Sylvanite.Proof.Math.Passwords.BridgeCostParty
/-! The core's key references are short. -/
open Aeneas Aeneas.Std

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Code
variable (X : Setting) {M : Model Bytes H} (N : M.Slices)

namespace RecoverPlay

theorem shortRefs (O) : ShortRefs ((X.coins O).ans X.hard) := fun s k hk => by
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hk
  show (bytesOf _ _).length < _
  unfold bytesOf
  cases value _ with
  | none => simp
  | some a => simp [bytesV]

end RecoverPlay
end Sylvanite.Impl.Pw
