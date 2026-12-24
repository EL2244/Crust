import Graupel.Adaptive.Quantum.Proof.After.SignChain
import Graupel.Adaptive.Quantum.Proof.Strong.SignChain
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Plan
open Common.Hop
/-! # After influenced keys, with the record of picked points: the games below the table -/
noncomputable section
namespace Graupel.Falls.Signer.Pointed.Shifted
open Classical Function Common Graupel.Adaptive Graupel.Proof
open Common (Game)
open Graupel.Adaptive.After (Drift)
open Graupel.Falls.Signer.Moved (withGamma gammaOf)
open Graupel.IdealKeygen (sampled drawOn late_on chance_map)
open Graupel.Proof.Sign (Mode)
open Graupel.Release.Marks (Points)
open Graupel.Tamper (any)
variable {S : After.Source} (D : Drift S) {Δ : Type} (gm : Δ → Holder → PMF Gamma) (C : Caps) (E : Engine)

/-- The game with no table, and the games on fresh blocks. -/
def free := Tamper.late (core caps engine) Call.isOra any false
  fun (d : D.Δ) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (D.move d s.1.1.1)
def fresher (m : Mode) (i : Bool) := Tamper.late (tried caps engine m i) Call.isOra any false
  fun (d : D.Δ) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (D.move d s.1.1)
/-- The law of Γ at the change, and the state with the new Γ. -/
abbrev law {σ : Type} (d : Δ) (s : (Holder × σ) × Points) : PMF Gamma := gm d s.1.1
abbrev turning {σ : Type} (_ : Δ) (γ : Gamma) (s : (Holder × σ) × Points) : (Holder × σ) × Points := ((withGamma s.1.1 γ, s.1.2), s.2)
/-- The games on fresh blocks, as games on their oracles. -/
def triedAt (m : Mode) (i : Bool) (ok : Mat → Prop := fun _ => True) : Game Given (Tamper.Named (InReply C) Δ) Output :=
  drawOn Sign.Inner.dist ((fun k => (k.given, (k, (.start, fun _ => none), .start), .start)) <$> sample (holders E))
    (keeping C (Sign.code C E m) (closer C E i) (·.pk)) (fun o s => (· && decide (ok s.1.1.pk.A)) <$> ending (Sign.code C E m) (·.pk) o s)
    Call.isOra any (law gm) turning
theorem tried_drawn (m i B) : Game.chance (fresher D m i) B =
    Game.chance (sampled (tried caps engine m i) Call.isOra any false (law (gammaOf D)) turning) B :=
  chance_map (tried caps engine m i) _ _ (law (gammaOf D)) (fun _ s => withGamma s.1.1) (fun k s => ((k, s.1.2), s.2)) B
theorem tried_at (m i B) : Game.chance (fresher D m i) B = (triedAt (gammaOf D) caps engine m i).chance B := (tried_drawn ..).trans late_on
end Graupel.Falls.Signer.Pointed.Shifted
