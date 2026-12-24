import Ml87.Glaze.Game.Statement.Extract
import Ml87.Glaze.Common.Tools.Prog
-- A copy of `Glaze.Game.Proof.Generated.SignsAfterShift` at the constants of ML-DSA-87.
/-! # A step in the run after `run` is the step in `run`, on approvals moved by one place -/
noncomputable section
namespace Glaze.Game.Generated.After
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting}

def later (l : Ledger Γ) : Ledger Γ := { l with approved := fun | 0 => none | n + 1 => l.approved n }
def later₂ (s : State₂ Γ) : State₂ Γ := ((s.1.1, later s.1.2.1, s.1.2.2), s.2)
def later₃ (s : (scheme₃ Γ).State) : (scheme₃ Γ).State := (later₂ s.1, s.2)
theorem later_empty : later ({} : Ledger Γ) = {} := congrArg (Ledger.mk · _) (funext fun | 0 | _ + 1 => rfl)
theorem control_later (k i run x) (l : Ledger Γ) :
    control k i (run + 1) x (later l) = (fun r => (r.1, later r.2)) <$> control k i run x l := by
  have p : (later l).pools = l.pools := rfl
  have a : (later l).approved (run + 1) = l.approved run := rfl
  rcases x with x | x
  · cases x <;> simp only [control, map_pure]
    split_ifs
    · refine congrArg (fun z => pure (Said.done, Ledger.mk z _)) (funext fun | 0 => rfl | n + 1 => ?_)
      simp [later, update_apply]
    · rfl
  · cases x <;> simp only [control, p, a]
    all_goals repeat' first | rfl | split | simp only [map_bind] | refine bind_congr fun _ => ?_
theorem inner_later (i run sent x) (s : State₂ Γ) :
    inner i (run + 1) sent x (later₂ s) = (fun r => (r.1, later₂ r.2)) <$> inner i run sent x s := by
  simp only [inner, later₂, control_later, serve_map, Functor.map_map]
/-- A step of a pool, which leaves the state over the check. -/
def pooling (i : Party Γ.ρ) (id : B32) (x : In₂ Γ) (s : State₂ Γ) : Calls₂ Γ (Said₂ Γ × State₂ Γ) :=
  (s.2 id).elim (pure (.inner .refused, s)) fun p => do
    let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
    (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x
theorem pooling_later (i id x) (s : State₂ Γ) : pooling i id x (later₂ s) = (fun r => (r.1, later₂ r.2)) <$> pooling i id x s := by
  unfold pooling
  change (s.2 id).elim _ _ = _
  cases s.2 id
  · rfl
  · simp only [Option.elim_some, map_bind, Functor.map_map]
    exact bind_congr fun _ => congrArg (· <$> _) (funext fun r => by cases r <;> rfl)
theorem step₂_later (i run x) (s : State₂ Γ) : step₂ i (run + 1) x (later₂ s) = (fun r => (r.1, later₂ r.2)) <$> step₂ i run x s := by
  rcases x with x | x
  · simp only [step₂, outer, via_map, via_call, inner_later, Functor.map_map]
  · cases x <;> simp only [step₂, outer, via_map, via_call, via_bind, inner_later, Functor.map_map, via_via, via_self]
    case pool7 id x =>
      refine (congrArg (· >>= _) (pooling_later i id (.pool7 id x) s)).trans ?_
      simp only [bind_map_left, map_bind, inner_later, Functor.map_map]
      rfl
    all_goals first | rfl | exact pooling_later ..
theorem step₃_later (i run x) (s : (scheme₃ Γ).State) :
    (scheme₃ Γ).step i (run + 1) x () (later₃ s) = (fun r => (r.1, later₃ r.2)) <$> (scheme₃ Γ).step i run x () s := by
  dsimp only
  split_ifs
  · rfl
  · simp only [later₃, step₂_later, serve_map, Functor.map_map]

end Glaze.Game.Generated.After
