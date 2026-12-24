import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Counted.Proof.Programs.AlgVals
import MoulinHelped.Counted.Proof.Programs.ByteLeanCut
import MoulinHelped.Counted.Proof.Programs.SeatTask
import MoulinHelped.Proof.Packed.SizeForms
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters
open Classical Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open scoped ENNReal
variable {E : Library} {δ : ℝ≥0∞}

abbrev restOf : Code := .comp .snd .snd
abbrev spreadHost : Code := .pair (.comp .ask (.comp .snd .fst)) .snd
section
variable {Q γ : Type} {R : Q → Type} {J : Port Q R} {P : γ → Val × ℕ → ℕ → Prop} {p : Prog Q R γ} {v w : Val} {c f g : Code} {j : ℕ}
theorem sim_then (e : run E c v = pure (w, j)) (h : Sim δ J (fun r y n => P r (y.1, j + y.2 + 1) n) p (run E f w)) :
    Sim δ J P p (run E (.comp f c) v) := by rw [run, e]; exact h.right _ fun _ _ _ => id
theorem sim_zero (e : run E c v = pure (num 0, j)) (h : Sim δ J (fun r y n => P r (y.1, j + y.2 + 1) n) p (run E g v)) :
    Sim δ J P p (run E (.ite c f g) v) := by
  rw [run, e]; change Sim _ _ _ _ (Prog.bind (if num 0 = num 0 then _ else _) _); rw [if_pos rfl]; exact h.right _ fun _ _ _ => id
theorem sim_one (e : run E c v = pure (num 1, j)) (h : Sim δ J (fun r y n => P r (y.1, j + y.2 + 1) n) p (run E f v)) :
    Sim δ J P p (run E (.ite c f g) v) := by
  rw [run, e]; change Sim _ _ _ _ (Prog.bind (if num 1 = num 0 then _ else _) _); rw [if_neg (by simp)]; exact h.right _ fun _ _ _ => id
end
theorem tail_le {a b : ℕ} {p : Val} {n : ℕ} (h : (pair (num a) (pair (num b) p)).size ≤ n) : p.size ≤ n := by
  simp only [Val.size] at h; omega
end MoulinHelped.Counted.Cheaters
