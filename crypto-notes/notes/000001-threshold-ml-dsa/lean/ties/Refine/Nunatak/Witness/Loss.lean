import Refine.Nunatak.Witness.BatchReady
import Refine.Nunatak.Proof.Whole.Kmac
/-! # The loss of an honest batch: its bound at KMAC, and a point where it is below 1 -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Function
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch

theorem rareKmac (K : CostKmac) : RareKmac := fun h C e e' c _ A m d o f M => by
  have := K h C e e' c false (silent A) m d o f fun x => ⟨(M x).1.map, (M x).2.1.map, (M x).2.2.map⟩
  unfold cost costUnderKmac at this
  unfold lossBound
  linarith
/-- At some outside calls and tables the right side of Completes is below 1, and each call of the batch succeeds with no loss
with a chance above 0. -/
def Spared : Prop := ∃ (C : Outside) (T : Tables),
  let run := tableRun C T ⟨0, false⟩ coded (network 0 0 (inTurn Witness.plan₁ once.roles))
  world.Pr ((·.2.2) <$> run) < 1 ∧ 0 < world.Pr ((fun r => r.1.2 = true ∧ ¬ r.2.2) <$> run)
theorem spared : Spared := by
  obtain ⟨C, e, x⟩ := flat_outside realOracles
  refine ⟨C, someTables, ?_⟩
  have p := kept_pos x someTables coded once_plan once_ok rfl
  have eq : tableRun C someTables ⟨0, false⟩ coded (network 0 0 (inTurn Witness.plan₁ once.roles)) =
      (fun r : Ending => (r.2.1.1, r.2.1.2.notes.forged = true, Bad r.2.2.1.1 ∨ r.2.2.2)) <$>
      onTables C someTables ⟨0, false⟩ coded (network 0 0 (inTurn Witness.plan₁ once.roles)) := by
    rw [onTables_eq]; exact wireRun_eq C _ coded _ _ _
  dsimp only
  rw [eq, Functor.map_map, Functor.map_map]
  refine ⟨?_, p.trans_le (Env.pr_mono_map _ _ fun _ _ y => ⟨y.1.1, y.2⟩)⟩
  have n := Env.pr_not world.env ((fun r : Ending => Noted' Witness.plan₁ once r.2.1.1.2 r.2.1.2 ∧ ¬ Off r.2.2) <$>
    onTables C someTables ⟨0, false⟩ coded (network 0 0 (inTurn Witness.plan₁ once.roles)))
  rw [Functor.map_map] at n
  refine lt_of_le_of_lt (Env.pr_mono_map _ _ (B := fun r : Ending => ¬ (Noted' Witness.plan₁ once r.2.1.1.2 r.2.1.2 ∧ ¬ Off r.2.2)) fun _ _ y z => z.2 y) ?_
  exact n.trans_lt (sub_lt_self 1 p)

end Refine.Nunatak.Whole
