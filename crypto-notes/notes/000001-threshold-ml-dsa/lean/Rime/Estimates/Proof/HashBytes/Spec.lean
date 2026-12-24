import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Proof.HashBytes.Code
import Rime.Estimates.Proof.Rest
import Rime.Proof.Encoding.OneSpec
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
/-! # Suites 7 and 11: the wire -/
noncomputable section
namespace Rime.Estimates.Whole
open Classical Finset Function Shared.Games Common Rime.Estimates.Encoding
variable {G : Setting}
/-- Public values have one encoding each, with their lengths, under the prefix pre. The suite byte is free. -/
def Wired (w : Wire G) (pre : String) : Prop := w.Fits ∧ (∀ x, (w.ct x).length = 1568) ∧ w.pre = pre
/-- The calls below for one call: one more for an adversary that gets whole streams. -/
def weight (whole : Bool) (k : ℕ) : ℕ := if whole then k + 1 else k
end Rime.Estimates.Whole
