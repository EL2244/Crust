import Adaptive.CcaJoin
import AdaptiveBinary.End
/-! Forgery under adaptive corruption, down to MLWE, SelfTargetMSIS and IND-CCA of ML-KEM. -/
namespace Threshold.Moulin
open Skel Processor
open E2E.AK (Ky)
open E2E (advMLWE succSTM)

/-- Bounds, with IND-CCA in the place of the game with openings. -/
def BoundsCca (cca : (k r : Nat) → KemA → Nat → Nat → Bytes → Bytes → Ky → Prog Bytes Ky Bool) (x : Rat) (B : RedA) (z : Size) (ν : Nat)
    (γ δ : Rat) : Prop :=
  BelowCca cca x (z.g * (153 / 100 * (advMLWE B.dist + succSTM B.solve) + 1 / 2 ^ 195 + seeds (z.all 0) z.n) + checks z ν + 0) B.kem z 0 γ δ ∧
    ∀ sb M t, Prog.Budget (fun _ => 1) (B.solve sb M t) (z.all 0)
theorem Bounds.cca {x γ δ : Rat} {B : RedA} {z : Size} {ν : Nat} (h : Bounds x 0 B z ν γ) (s : Spread γ) (f : Fails δ) :
    BoundsCca Adaptive.reductionK x B z ν γ δ := ⟨h.1.cca s f, h.2⟩
namespace Adaptive
/-- **On the program text.** -/
theorem secureCca (W A z ν γ δ) (h : Within some W A z ν γ) (f : Fails δ) :
    BoundsCca reductionK (chance (stepA (codeMachine JCode.entry)) (W, start _, ())
      (fun o s => won (codeMachine JCode.entry) s.1 s.2.1 Fips.verify o) A) (reduction W A z) z ν γ δ :=
  Bounds.cca (secure W A z ν γ h) h.2.1 f
/-- **On the binaries.** -/
theorem secureOnCca (W A z ν γ δ) (h : Within (some ·.1) W A z ν γ) (o : A.Budget (·.cost (off (moulin JCode.entry) JCode.entry) 0) 0)
    (f : Fails δ) : BoundsCca reductionK (chance (stepOnA (moulin JCode.entry) JCode.entry) (W, start _, ())
      (fun o s => won (codeMachine JCode.entry) s.1 s.2.1 Fips.verify o) A) (reductionOn W A z) z ν γ δ :=
  Bounds.cca (secureOn W A z ν γ h o) h.2.1 f
end Adaptive
/-- info: 'Threshold.Moulin.Adaptive.secureCca' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.secureCca
/-- info: 'Threshold.Moulin.Adaptive.secureOnCca' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Adaptive.secureOnCca
/-- info: 'Threshold.Moulin.Below.cca' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Below.cca
end Threshold.Moulin
