import Moulin.Proof.Lines.Chain.GateGuard
import Block.Signer.Proof.Chain.Spec
/-! # Matrices that are not good are rare -/
open Common Moulin.Proof.Lines Moulin.Proof.Lines.Chain
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit] [BlockSigner.Chain.Steer]
noncomputable section
namespace BlockSigner.Chain
open Classical
open Common.Hop (Tools leaves_map leaves_bind)
open Shared.Gauss.Core.Mix (leaves_any)

theorem reply_keeps (code) (x : Ask) (s : Moulin.Proof.Lines.Chain.State) : Leaves (fun y => y.2.A = s.A) (reply code x s) := by
  cases x with
  | f y => exact leaves_map _ fun _ => rfl
  | opens cls rho =>
    change (if s.named = none then (some s.T, { s with named := some (cls, rho) }) else (none, s)).2.A = s.A
    split_ifs <;> rfl
  | use u =>
    simp only [reply]
    split
    · exact leaves_map _ fun a => by cases a <;> rfl
    · rfl
theorem guards (T : Tools) : Guards := fun hM C B => by
  unfold core
  refine Test.on_last T _ (unif Mat) _ _ _ _ B (fun A => ¬ Good A) (fun A (σ : Pair × Moulin.Proof.Lines.Chain.State) => σ.2.A = A)
    (fun A => ?_) (fun A x σ i => ?_) (fun A o σ good i => ?_) hM (by unfold eMatrix; positivity)
  · exact leaves_any _ fun s => rfl
  · exact leaves_bind (reply_keeps _ x σ.2) fun y e => e.trans i
  · have all : Good σ.2.A := i ▸ not_not.1 good
    simp only [all, implies_true]
end BlockSigner.Chain
