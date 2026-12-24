import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
import Graupel.Proof.WeightsSpec
noncomputable section
namespace Graupel.Proof.Whole
open Classical Finset Function Common Graupel.Proof.Up
open Graupel (Key)
open Common (Game Layer Nothing)
open Common.Hop (val)
open Common (via_call via_sample via_ite)
open Graupel.Proof.Sign (Engine Top Caps Output)
open scoped ENNReal
variable {E : Engine}

namespace Outer
theorem reads_pure (g : (z : Sign.Top) → z.Ans E) (pk m y) : ∃ ok mu, fixed g (verify (hashing call) pk m y) = .pure ok ∧
    fixed g (digest (hashing call) pk m) = .pure mu := ⟨_, _, rfl, rfl⟩
theorem pure_le {a b : Bool} (h : a = true → b = true) : PMF.pure a true ≤ PMF.pure b true := by
  cases a; exacts [by simp, by rw [h rfl]]
end Outer
end Graupel.Proof.Whole
