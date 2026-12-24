import Graupel.Proof.IdealKeygen.Draws
import Graupel.Proof.Strong.Release.Counts
import Graupel.Proof.Tamper.Strong.Plan
open Common.Hop
/-! # Graupel after a steered key generation: the games below the table, with the draw written on Γ -/
noncomputable section
namespace Graupel.Tamper.Strong.Below
open Classical Function Common Graupel.Proof Graupel.Proof.Sign
open Common (Game)
open Graupel.Release.Marks (Points noting ending)
open Graupel.IdealKeygen (drawOn sampled chance_map)
variable {D : Type} (law : D → Pair → Gamma → PMF Gamma) (C : Caps) (E : Two.Sign.Engine)

/-- The holder with another Γ. -/
def reset (γ : Gamma) (k : Holder) : Holder := { k with γ }
/-- The law of Γ at the change, and the state with the new Γ. -/
abbrev lawAt {σ : Type} (d : D) (s : (Holder × σ) × Points) : PMF Gamma := law d s.1.1.s s.1.1.γ
abbrev turning {σ : Type} (_ : D) (γ : Gamma) (s : (Holder × σ) × Points) : (Holder × σ) × Points := ((reset γ s.1.1, s.1.2), s.2)
def triedAt (m : Mode) (ok : Mat → Prop := fun _ => True) : Game Sign.Given (Named InReply D) Sign.Output :=
  drawOn Inner.dist ((fun k => (k.given, (k, Tries.start, fun _ => none), Points.start)) <$> sample (Two.Sign.holders E))
    (noting C (code C E m) (·.pk)) (fun o s => (· && decide (ok s.1.1.pk.A)) <$> ending (code C E m) (·.pk) o s)
    Sign.Call.isOra any (lawAt law) turning
theorem tried_drawn (m ok B) : Game.chance (tried law m ok) B =
    Game.chance (sampled (Graupel.Release.Marks.tried caps engine m ok) Sign.Call.isOra any false (lawAt law) turning) B :=
  chance_map (Graupel.Release.Marks.tried caps engine m ok) _ _ (lawAt law) (fun _ s γ => reset γ s.1.1)
    (fun k s => ((k, s.1.2), s.2)) B
theorem tried_at (m ok B) : Game.chance (tried law m ok) B = (triedAt law caps engine m ok).chance B :=
  (tried_drawn ..).trans IdealKeygen.late_on
end Graupel.Tamper.Strong.Below
