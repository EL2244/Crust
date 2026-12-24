import Graupel.Statement.Tamper.Release.Claim
import Graupel.Statement.Tamper.Strong.Course
/-! # Graupel after a tampered key generation: the layers for the strong form by points

The layers from the real game down to fresh blocks are those of Tamper.Release.Claim. The solvers are those of
Strong.Release.Layers with the change. Below the table a change only sets Γ, so these three solvers are written once, for
each law of the new Γ, and the claim after the ideal key generation uses them too. -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Finset Function Common Common.Threshold
open Graupel.Proof Graupel.Proof.Two
open Graupel.Release (recorded Marks.beyondGoal)
open Graupel.Tamper.Release (Opens entries)

/-! ## Below the table -/
section
variable {D : Type} (law : D → Pair → Gamma → PMF Gamma) (shift : D → Fin 128 → ℝ)
/-- The holder with a new Γ, whose law reads the change, the signing key and the old Γ. -/
def turned (d : D) (k : Sign.Holder) : PMF Sign.Holder := (law d k.s k.γ).map fun γ => { k with γ }
/-- The solvers of the generator and of the lock set Γ at the change. -/
def toBlocks := late (Graupel.Release.Marks.toBlocks caps engine) Sign.Call.isOra any false
  fun (d : D) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (turned law d s.1.1.1)
def toLock := late (Graupel.Release.Marks.toLock caps engine) Sign.Call.isOra any false
  fun (d : D) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (turned law d s.1.1)
/-- The key-only forger adds shift d to the vector r that stands for the rounding error of Γ. -/
def toForger := late (Graupel.Release.Marks.toForger caps engine.toEngine) Sign.Call.isOra any ([], ⟨[], 0, fun _ => false⟩)
  fun (d : D) s => pure (true, ({ s.1.1 with r := fun k => s.1.1.r k + shift d k }, s.1.2), s.2)
end
/-- After a tampered key generation, Γ and r move by the named vector. -/
def moving (d : Near) (_ : Pair) (γ : Gamma) : PMF Gamma := pure (γ + d)
def Near.real (d : Near) (k : Fin 128) : ℝ := d.1 k

/-! ## On the table and above it -/
/-- The solvers of ring-LWE under the opening key and of circular security move the seed and Γ. -/
def toOpening := late Graupel.Release.Marks.toOpening Sign.Call.isOra any false
  fun d s => pure (true, ((s.1.1.1, shifted d s.1.1.2), s.1.2), s.2)
def toCircular := late Graupel.Release.Marks.toCircular Sign.Call.isOra any false
  fun d s => pure (true, ((s.1.1.1, shifted d s.1.1.2), s.1.2), s.2)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The reduction to the PRF is that of Tamper.Release.Claim, with the last step of Strong.Release.Layers. -/
def toPrf := let L := Graupel.toPrf F T N .opened C
  late (recorded (keeping F T N C L.ν (fun z => call (Sum.inr z)) () L.host L.last) []
      (fun x s r l => entries F T N Opens s.1 s.2.1 x r.1 ++ l)
      fun f s l => (Graupel.Release.Marks.toPrf F T N C).last f (s.2, blank l))
    Move.isOracle (refusal F T N) false
    fun (d : Change) s => pure (decide (Short (d.moved s.1.1)), (s.1.1, d.config F T N C s.1.1 s.1.2.1, ()), s.2)
end Graupel.Tamper.Strong
