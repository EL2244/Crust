import Sylvanite.Spec.Passwords.WebProbeCode
import Sylvanite.Spec.Code.Pw.Joined
import Sylvanite.Spec.Math.Passwords.WebDefs
import Sylvanite.Spec.Math.Passwords.LimitDefs
import Sylvanite.Spec.Lemmas.Math.Final.ClientDefs
/-!
`onProbe`, the probe game of WebProbeCode on the setting's host, and `OnCode`: `Unsounded` on the code, for calls
within the sizes that it takes.
-/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.ProbePlay
open Sylvanite.Pw Sylvanite.Pw.Probe HardenPlay AccountPlay
open Web (Desk Act)
open WebPlay (flaky ledger Shelf Lim answerC okDesk)
open Final Final.Model Code ENNReal
variable (X : Setting) {M : Model Final.Bytes Pw.H} (N : M.Slices)

noncomputable def onProbe (b : Bool) (j : Bool → Watch → Bool) (O : Final.Bytes → Block) :=
  @game (X.hs O).toHasher _ _ _ _ (X.host O) ((X.coins O).ans X.hard) b j

open Classical in
/-- `Unsounded` on the code, for calls within the sizes that it takes. -/
def OnCode (work : Budget → ℕ) (δ : ℕ → ℝ≥0∞) : Prop := ∀ past A b O, Op.weights.Bounds A b → let A := unseen past A
  Calls A (Sum.elim (fun q => if (onProbe X false (fun x _ => x) O).small q then 0 else 1) fun _ => 0) 0 →
  gap (wins N (onProbe X false fun x _ => x) A) (wins N (onProbe X true fun x _ => x) A) ≤
    wins N (onProbe X false fun _ w => w.passed) A + δ (work b)

end Sylvanite.Impl.Pw.ProbePlay
