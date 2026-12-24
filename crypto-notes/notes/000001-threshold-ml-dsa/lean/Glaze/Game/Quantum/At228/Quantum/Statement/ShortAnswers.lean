import Glaze.Game.Quantum.At228.Quantum.Statement.AllOracles
import Glaze.Game.Quantum.Statement.ShortAnswers

/-! # `G` in superposition: the solvers at the end, with short answers for commitments, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Quantum/Statement/ShortAnswers`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. The bounds, figures and limits are those of `Quantum/Statement/AllOracles` in this folder. -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (layout rest rules setup)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Networked Sized both byBorn hardnessBy holding' keyRoot lowered plain player realizer solver)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Tossing
export Glaze.Game.Quantum.Tossing (allAdvantages allTotal gameLayer raisedShort raisedShortLaw)
end Glaze.Game.At228.Quantum.Tossing
noncomputable section
namespace Glaze.Game.At228.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum OnEngine
open MoulinUnaided.EngineWire (Suite)
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {Z : Type} {V : Z → Type} (r : ℕ)

variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} (𝒜 : Networked (All.model D oneKey k n Qr) Φ V) (ν : (z : Z) → PMF (V z))
/-- `stripped` and `strippedLaw` on points. -/
def strippedShort := recast (unseeded C (raisedShort r 𝒜 ν))
def strippedShortLaw := both (raisedShortLaw (M := All.model D oneKey k n Qr) (Φ := Φ) r ν) (Ora₄.law (ρ := Γ.ρ))

/-- **With both databases, the two forms have one distribution under every host**, for each adversary. So do the key-only forgers. -/
def ShortSame : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k C R (n : Numbers) Qr (Φ : Suite (setup Γ C R)) r (Z : Type) (V : Z → Type) ν
  (𝒜 : Networked (All.model D oneKey k n Qr) Φ V),
  (∀ x, Same ((stacked n Qr C (strippedShort r 𝒜 ν)).plays (stackedLaw (strippedShortLaw (Φ := Φ) r ν)) x)
    ((stacked n Qr C (stripped r 𝒜 ν)).plays (stackedLaw (strippedLaw (Φ := Φ) r ν)) x)) ∧
  ∀ U j M, let B := wholeForger n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) M
    let B' := wholeForger n Qr C U j (strippedLaw (Φ := Φ) r ν) (stripped r 𝒜 ν) M
    (∀ o a, Same (B o a) (B' o a)) ∧ keyOnly (shownDeal U) B = keyOnly (shownDeal U) B' ∧ hardness U B = hardness U B'
/-- **The solvers keep the adversary's slots and layers on points**, with at most two calls a slot, of which at most one is a call of `H`. This is `WholeSolvers` at `h + 520 l`
classical calls and `2 l` moves. The count of classical calls holds those of private oracles. -/
def ShortSolvers : Prop := OnAllOracles fun Γ _ _ _ C _ n Qr Φ r U j _ _ ν 𝒜 q d h l _ => Γ.Fits n →
  ∀ (J β : Type) (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β) (e : ℕ), (∀ r k, Law.Calls (fun _ => true) (last r k) e) →
  let ℬ := stacked n Qr C (strippedShort r 𝒜 ν); let μ := stackedLaw (strippedShortLaw (Φ := Φ) r ν)
  let L := (holding' μ).comp ((plain (realizer n Qr C)).comp (solver (lowered n (2 * l)) C U j pre last)); let all (_ : Bytes ⊕ L.Z) := true
  L.run ℬ.shadow = JointTest.Quantum.solver n.counts pre last (player (lowered n (2 * l)) C U j (realize C n.Qa n.Qs Qr (ℬ.plays μ))) ∧
  (ℬ.through L).Within all (fun f => Law.Plain all f 2 ∧ Law.Calls Sum.isLeft f 1) q d
    (2 * (h + 520 * l) + 2 ^ 33 * (2 * l + 1) + (64 * (n.L + 1) + 2) * n.Qa + e) ∧
  ∀ i, Same (L.run ℬ.shadow i) (aside L.ν ((ℬ.through L).shadow i))
/-- **The advantages in `AllSecure` are those of these circuits.** -/
def ShortNamed : Prop := OnAllOracles fun Γ _ _ _ C _ n Qr Φ r U j _ _ ν 𝒜 _ _ _ l _ => Γ.Fits n →
  let B := wholeForger n Qr C U j (strippedLaw (Φ := Φ) r ν) (stripped r 𝒜 ν) (2 * l)
  let run := wholeCircuit n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l)
  keyOnly (shownDeal U) B = keyOnly (shownDeal U) (curry (run _ _ .pure JointTest.Quantum.lastPair)) ∧ hardness U B = hardnessBy U run
/-- **The parts joined on points.** The chance of a forgery by Born's rule meets the bounds of `AllSecure` at the advantages of these circuits. -/
def ShortAssembled : Prop := OnAllOracles fun Γ P oneKey k C R n Qr Φ r U j _ _ ν 𝒜 q d h l m => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let L := (holding' ν).comp (gameLayer Φ (rules r) ((rest C R (All.model P.draws oneKey k n Qr)).after layout))
  let run := wholeCircuit n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l)
  ∀ T : Mixture (.random (both (All.protocol P.draws oneKey k).ν L.ν)) fun _ => true,
    let Bound (x : ℝ) := byBorn T (𝒜.through L) () ≤ allTotal r (𝒜.plays ν) (.quantum q d h) m (joinedBound Γ C n Qr k e q d (h + 520 * l) l x)
    Bound (keyOnly (shownDeal U) (curry (run _ _ .pure JointTest.Quantum.lastPair))) ∧ Bound (hardnessBy U run)
/-- **Unforgeability at the forger on points**, down to key-only forgery, and to SelfTargetMSIS with MLWE. -/
def ShortSecure : Prop := OnAllOracles fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let A := 𝒜.plays ν; let B := wholeForger n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l); let h' := h + 520 * l
  OnWire.forgery r A ≤ allTotal r A (.quantum q d h) m (joinedBound Γ C n Qr k e q d h' l (keyOnly (shownDeal U) B)) ∧
  OnWire.forgery r A ≤ allTotal r A (.quantum q d h) m (joinedBound Γ C n Qr k e q d h' l (hardness U B))
/-- **Unforgeability in numbers**, at the advantages of the circuits on points. -/
def ShortInFigures : Prop := OnAllOracles fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m => k = 256 → P.Meets (2⁻¹ ^ 44) → let h' := h + 520 * l
  Sized Γ n (Fintype.card Φ.Tag) Qr r d h' l m 0 → let A := 𝒜.plays ν
  InFigures q d h' (OnWire.forgery r A) (allAdvantages r A)
    (keyRoot n (hardnessBy U (wholeCircuit n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l)))) (argumentRoot n Γ.ρ.N q d h' l)
/-- **The chance of a verdict is the chance by Born's rule**, for each circuit that `ShortSolvers` names, on tables that are drawn whole. -/
def ShortBorn : Prop := OnAllOracles fun Γ _ _ _ C _ n Qr Φ r U j _ _ ν 𝒜 _ _ _ l _ => Γ.Fits n →
  ∀ (J : Type) (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P Prop) (e : ℕ) i, (∀ r k, Law.Calls (fun _ => true) (last r k) e) →
  let μ := strippedShortLaw (Φ := Φ) r ν; let ℬ := strippedShort r 𝒜 ν
  let L := (holding' (stackedLaw μ)).comp ((plain (realizer n Qr C)).comp (solver (lowered n (2 * l)) C U j pre last)); let E := (World.romWith L.ν).env
  Tabled E (fun _ => true) ∧ ∀ T : Mixture E fun _ => true, Pr (wholeCircuit n Qr C U j μ ℬ (2 * l) J Prop pre last i) = byBorn T ((stacked n Qr C ℬ).through L) i

end Glaze.Game.At228.Quantum.Tossing
