import Moulin.Proof.Chain.GateGuard
import MoulinMajority.Proof.Reduction.Plan
open MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.Gate
open Moulin.Proof Moulin.Proof.Test
open Classical Shared.Games Common
open Common.Hop (Tools val play)
open Common (Game)
open Common.Hop (avg_le_avg avg_const leaves_map leaves_bind fixed_bind)
open Shared.Gauss.Core.Mix (leaves_fixed leaves_any avg_bind' avg_add avg_mono avg_event fixed_draw)
open scoped ENNReal

theorem reply_keeps (code) (x : Ask) (s : Chain.State) : Leaves (fun y => y.2.A = s.A) (reply code x s) := by
  cases x with
  | hashCall y => exact leaves_map _ fun _ => rfl
  | publish cls rho =>
    change (if s.named = none then (some s.T, { s with named := some (cls, rho) }) else (none, s)).2.A = s.A
    split_ifs <;> rfl
  | use u =>
    simp only [reply]
    split
    · exact leaves_map _ fun a => by cases a <;> rfl
    · rfl

theorem guards (T : Tools) : Guards := fun C B => by
  unfold core
  refine on_last T _ (unif Mat) _ _ _ _ B (fun A => ∃ cls, ¬ Chain.Good cls A) (fun A (σ : Pair × Chain.State) => σ.2.A = A)
    (fun A => ?_) (fun A x σ i => ?_) (fun A o σ good i => ?_) matrices (by unfold Chain.eMatrix; positivity)
  · exact leaves_any _ fun s => rfl
  · exact leaves_bind (reply_keeps _ x σ.2) fun y e => e.trans i
  · have all (cls : Moulin.Proof.Class) : Chain.Good cls σ.2.A := by
      by_contra e
      exact good ⟨cls, i ▸ e⟩
    simp only [all, implies_true]

end MoulinMajority.Gate
