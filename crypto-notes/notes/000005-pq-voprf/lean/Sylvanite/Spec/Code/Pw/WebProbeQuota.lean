import Sylvanite.Spec.Passwords.WebProbeQuota
import Sylvanite.Spec.Code.Pw.WebProbe
/-! `Refilled`: the bound of `OnCode` behind the quota of an honest service (Spec/Passwords/WebProbeQuota). -/
namespace Sylvanite.Impl.Pw.ProbePlay
open Sylvanite.Pw Sylvanite.Pw.Probe Final Final.Model Code ENNReal
variable (X : Setting) {M : Model Final.Bytes Pw.H} (N : M.Slices)

open Classical in
/-- Once the entries under the seeded handles have refilled, the worlds differ by `δ` until a check passes. -/
def Refilled (work : Budget → ℕ) (δ : ℕ → ℝ≥0∞) : Prop := ∀ rates past A b O, Gated.weights.Bounds A b →
  let A world := unseen past ((quota rates true world).adv A)
  Calls (A false) (Sum.elim (fun q => if (onProbe X false (fun x _ => x) O).small q then 0 else 1) fun _ => 0) 0 →
  gap (wins N (onProbe X false fun x _ => x) (A false)) (wins N (onProbe X true fun x _ => x) (A true)) ≤
    wins N (onProbe X false fun _ w => w.passed) (A false) + δ (work b)

end Sylvanite.Impl.Pw.ProbePlay
