import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Sign (Engine Top Caps raised)
open Graupel (Streams)
open scoped ENNReal
variable {E : Engine} {S : Setup E}

def cells (S : Setup E) (x : Moment) (u : Use) : List Draws := (List.ofFn fun b => (x.who (S.hon x.set b), x.τ.2, u)).reverse
theorem avg_shift {V : Type} [AddCommGroup V] [Fintype V] (v : V) (F : V → ℝ≥0∞) :
    avg (unif V) F = avg (unif V) fun x => F (x + v) := by
  simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply]
  exact (Equiv.sum_comp (Equiv.addRight v) fun x => _ * F x).symm

end Graupel.Proof.Up
