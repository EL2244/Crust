-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.Family`.
import MoulinHelped.Adaptive.Static.Proof.Soundness.FamPlan
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
variable {G : Setup}

def Stop.StepsP : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (I : SessionId G) (v : ℕ)
  (shift : Vals →ₗ[Twin] Table G), G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → v < 3 → Stop.ShiftOk I.1 false shift → I.1.receivers = ∅ →
  ∀ (w : World G) (s : U.σ) (x : Move G), Stop.InFamily ρ I v (fun δ : Kp => shift (Stop.spike (ρ I.1) v (δ, 0))) w →
    Stop.StepOk ρ aim I v (fun δ : Kp => shift (Stop.spike (ρ I.1) v (δ, 0))) (Stop.roots (ρ I.1) v) w s x
def Stop.StepsQ : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G) (aim : Aim G) (I : SessionId G)
  (shift : Vals →ₗ[Twin] Table G), G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → Stop.ShiftOk I.1 false shift → I.1.receivers = ∅ →
  ∀ (w : World G) (s : U.σ) (x : Move G), Stop.InFamily ρ I 3 (fun δ : Kq => shift (Stop.spike (ρ I.1) 3 (0, δ))) w →
    Stop.StepOk ρ aim I 3 (fun δ : Kq => shift (Stop.spike (ρ I.1) 3 (0, δ))) (Stop.roots (ρ I.1) 3) w s x
theorem Stop.familyP (keeps : Keeps) (stays : Stop.Stays) (steps : Stop.StepsP) : Stop.FamilyP := by
  intro G α ρ U aim I v shift hG hρ hI hk0 hv hs A w s hb hl hn
  by_cases hn' : I.1.receivers = ∅
  swap
  · refine (Finset.sum_eq_zero fun δ _ => ?_).le.trans zero_le
    exact Stop.reach_zero (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun z _ h => hn' h.1.choose_spec.1) A _ trivial
  have h0 : w.bump I (shift (Stop.spike (ρ I.1) v (0, 0))) = w := by
    rw [Stop.spike_zero, LinearMap.map_zero, World.bump_zero]
  exact Stop.family_of keeps stays hG hρ (fun w s x hw => steps G ρ U aim I v shift hG hρ hI hk0 hv hs hn' w s x hw) A w s
    ⟨(congrArg (fun w' : World G => w'.Sane ρ) h0).mp (hb 0), hb, hl, hn⟩
theorem Stop.familyQ (keeps : Keeps) (stays : Stop.Stays) (steps : Stop.StepsQ) : Stop.FamilyQ := by
  intro G α ρ U aim I shift hG hρ hI hk0 hs A w s hb hl hn
  by_cases hn' : I.1.receivers = ∅
  swap
  · refine (Finset.sum_eq_zero fun δ _ => ?_).le.trans zero_le
    exact Stop.reach_zero (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun z _ h => hn' h.1.choose_spec.1) A _ trivial
  have h0 : w.bump I (shift (Stop.spike (ρ I.1) 3 (0, 0))) = w := by
    rw [Stop.spike_zero, LinearMap.map_zero, World.bump_zero]
  exact Stop.family_of keeps stays hG hρ (fun w s x hw => steps G ρ U aim I shift hG hρ hI hk0 hs hn' w s x hw) A w s
    ⟨(congrArg (fun w' : World G => w'.Sane ρ) h0).mp (hb 0), hb, hl, hn⟩
end MoulinHelped.Adaptive
