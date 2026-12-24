import Common.Threshold.Refused.Proof.Bearing
import Common.Tools.Prog
/-! # The goal as a judgement on the end of the play -/
noncomputable section
namespace Common.Threshold.Refused.Proof
open Classical Common Common.Threshold
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}
/-- The play and the verifier's answer. -/
def ending (M : Model S) (C : Finset τ.Id) (A : Adversary S (Forgery τ)) : Prog O RO (Prop × Forgery τ × Config S) := do
  let (f, g) ← M.play C A
  let v ← S.verify g.log.pub f.origin.key f.msg f.sig
  pure (v, f, g)
def judge (N : Model S) (x : Prop × Forgery τ × Config S) : Prop :=
  (x.1 ∧ N.Protects x.2.2.log (strictAt 4) x.2.1.origin) ∧ N.New x.2.2.log x.2.2.log.Answered true 4 x.2.1
theorem game_judge (M N : Model S) (C) (A) : M.game C (N.unanswered 4) A = judge N <$> ending M C A := by
  simp [Model.game, Model.unanswered, Model.forged, Model.valid, ending, judge]
theorem judge_le (N : Model S) (x) (h : judge N x) : judge N.bearing x := ⟨⟨h.1.1, protects_bearing.2 h.1.2.1⟩, new_bearing.2 h.2⟩
theorem pr_mono {Q β : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R β) (f g : β → Prop)
    (i : ∀ b, f b → g b) : E.Pr (f <$> p) ≤ E.Pr (g <$> p) :=
  Prog.Le.pr E (Prog.Le.bind fun b => Prog.Le.ret (i b))
theorem aside_map {Z Z' β : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α)
    (f : α → β) : aside ν (f <$> p) = f <$> aside ν p := by simp [aside]
end Common.Threshold.Refused.Proof
