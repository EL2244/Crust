import OneOracleAdaptive.End
import OneOracleAdaptive.Strong
import AdaptiveBinary.EndMT
/-! The end theorems of the strong form. -/
namespace Threshold.Moulin.OneOracle
open Skel Processor
open On (within_wrap shows liftA answer answerT)
theorem Three.of {i x B z ν γ} (p : FewA z B.1.solve ∧ FewA z B.2.1.solve) (h : Three dual x B z ν γ) : Three (way i) x B z ν γ :=
  ⟨Bounds.of p.1 h.1, .of p.2 h.2.1, h.2.2⟩
section
variable {code : Entry → Lang.Proc} {ι : Type} {B : ι → Binary Entry} {c : Bool}
theorem strongA_of {red} (f : ∀ W A z ν γ, Within some W A z ν γ → FewA z (red W A z : RedM).solve) (h : Moulin.StrongA code red) :
    StrongA (way c) code red := fun W A z ν γ w => Bounds.of (f W A z ν γ w) (back sameA.2.2.2.2.2.1 h W A z ν γ w)
theorem strongOnA_of {an red} (f : ∀ W A z ν γ, Within some W A z ν γ → FewA z (red W A z : RedM).solve)
    (h : Moulin.StrongOnA B code (liftA an id red)) : StrongOnA (way c) B code (liftA an id red) := fun W A z ν γ w b =>
  Bounds.of (f W _ z ν γ (within_wrap id w)) (back (congrFun (congrFun sameA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _) _) h W A z ν γ w b)
variable {red : (Num → Com) → Clock → AdvA (Timed XQ) Many → Size → RedM × RedA × (E2E.Mat → List Fields.Fq → Dist E2E.Sis) × KemA}
  (f : ∀ W C A z ν γ, Within Timed.cmd W A z ν γ → FewA z (red W C A z).1.solve ∧ FewA z (red W C A z).2.1.solve)
include f
theorem strongTA_of (h : Moulin.StrongTA code red) : StrongTA (way c) code red := fun W C A z ν γ o w =>
  .of (f W C A z ν γ w) (back sameA.2.2.2.2.2.2.2.1 h W C A z ν γ o w)
theorem strongOnTA_of {an} (h : Moulin.StrongOnTA B code fun W C => liftA an id (red · C) W) :
    StrongOnTA (way c) B code fun W C => liftA an id (red · C) W := fun W C A z ν γ o w b =>
  .of (f W C _ z ν γ (within_wrap id w)) (back (congrFun (congrFun sameA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _) _) h W C A z ν γ o w b)
omit f
theorem cutT_few {room Rep} (hR : Refines code room Rep) (W C A z ν γ) (w : Within Timed.cmd W A z ν γ) :
    FewA z (cutMT code room W C A z).1.solve ∧ FewA z (cutMT code room W C A z).2.1.solve :=
  ⟨cutMT_few hR C w, by unfold cutMT; dsimp only; exact lateBT_few hR C w⟩
end
noncomputable def reductionM := cutM JCode.entry fits
noncomputable def reductionMT := cutMT JCode.entry fits
noncomputable def reductionOnM := liftA (answer (shows JCode.entry)) id (cutM (fun e => On.opened (JCode.entry e)) fits)
noncomputable def reductionOnMT (W : Num → Com) (C : Clock) :=
  liftA (answerT (shows JCode.entry)) id (cutMT (fun e => On.opened (JCode.entry e)) fits · C) W
/-- **On the program text.** -/
theorem strongA (c : Bool) : StrongA (way c) JCode.entry reductionM := Adaptive.blind.elim fun _ h => by
  unfold reductionM; exact strongA_of (fun _ _ _ _ _ => cutM_few h.1) (cut_strong h.1 h.2)
theorem strongTA (c : Bool) : StrongTA (way c) JCode.entry reductionMT := Adaptive.blind.elim fun _ h => by
  unfold reductionMT; exact strongTA_of (cutT_few h.1) (cut_strongT h.1 h.2)
/-- **On machine code.** -/
theorem strongOnA (c : Bool) : StrongOnA (way c) (moulin JCode.entry) JCode.entry reductionOnM := Adaptive.blindOn.elim fun _ h => by
  unfold reductionOnM
  exact strongOnA_of (fun _ _ _ _ _ => cutM_few h.1) (On.strongA_on (fun i => (On.carried i).1) On.tidy (cut_strong h.1 h.2))
theorem strongOnTA (c : Bool) : StrongOnTA (way c) (moulin JCode.entry) JCode.entry reductionOnMT := Adaptive.blindOn.elim fun _ h => by
  delta reductionOnMT
  exact strongOnTA_of (cutT_few h.1) (On.strongTA_on (fun i => (On.carried i).1) On.tidy (cut_strongT h.1 h.2))
end Threshold.Moulin.OneOracle
