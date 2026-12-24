import Ml87.Glaze.Centred.Proof.Runs.SignsNamed
-- A copy of `Glaze.Centred.Proof.Runs.SignsLater` at the constants of ML-DSA-87.
/-! # A step in the run after `run` is the step in `run`, on approvals moved by one place -/
noncomputable section
namespace Glaze.Game.Generated.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Named Fixed.Copy
open Finset hiding image
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R}

def later (l : Ledger Γ) : Ledger Γ := { l with approved := fun | 0 => none | n + 1 => l.approved n }
def later₂ (s : State₂ Γ) : State₂ Γ := ((s.1.1, later s.1.2.1, s.1.2.2), s.2)
def later₃ (s : D.scheme.State) : D.scheme.State := ((later₂ s.1.1, s.1.2), s.2)
def later₇ (s : (scheme₇ D).State) : (scheme₇ D).State := (later₃ s.1, s.2)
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
    all_goals repeat' first | rfl | split | simp only [_root_.map_bind] | refine bind_congr fun _ => ?_
theorem inner_later (i run sent x) (s : State₂ Γ) (t) :
    D.inner i (run + 1) (sent, x, later₂ s) t = (fun r => ((r.1.1, later₂ r.1.2), r.2)) <$> D.inner i run (sent, x, s) t := by
  simp only [Draws.inner, later₂, control_later, serve_map, Functor.map_map]
theorem pool_later (i id x) (s : State₂ Γ) : poolStep i (later₂ s) id x = (fun r => (r.1, later₂ r.2)) <$> poolStep i s id x := by
  rw [poolStep, poolStep, show (later₂ s).2 id = s.2 id from rfl]
  rcases s.2 id with _ | p
  · rfl
  simp only [Option.elim_some, _root_.map_bind, Functor.map_map]
  exact bind_congr fun a => congrArg (· <$> _) (funext fun o => by cases o <;> rfl)
theorem step₂_later (i run x) (s : State₂ Γ) (t) :
    D.step₂ i (run + 1) x (later₂ s) t = (fun r => ((r.1.1, later₂ r.1.2), r.2)) <$> D.step₂ i run x s t := by
  have still {α : Type} (p : Calls₂ Γ α) (t : D.Store) : p.serve (fun y t => (·, t) <$> call y) t = (·, t) <$> p := by
    rw [serve_still, via_self]
  have pool := (pool_later i · · s)
  simp only [poolStep] at pool
  rcases x with x | x
  · simp only [Draws.step₂, outer, serve_map, serve_call, inner_later, Functor.map_map]
  cases x
  all_goals simp only [Draws.step₂, outer, serve_map, serve_call, inner_later, Functor.map_map, serve_via, still, serve_seq, _root_.map_bind, bind_map_left, pool]
  all_goals rfl
theorem lower_later (i run) (s : D.scheme.State) (y) : lower i (run + 1) (later₃ s) y = (fun r => (r.1, later₃ r.2)) <$> lower i run s y := by
  simp only [lower]
  split_ifs
  · rfl
  · simp only [later₃, step₂_later, serve_map, via_map, Functor.map_map]
theorem step₇_later (i run x) (s : (scheme₇ D).State) :
    (scheme₇ D).step i (run + 1) x () (later₇ s) = (fun r => (r.1, later₇ r.2)) <$> (scheme₇ D).step i run x () s := by
  rw [step₇_eq, step₇_eq]
  rcases x with x | x
  · simp only [wrapped, later₇, lower_later, Functor.map_map]
  cases x <;> simp only [wrapped, later₇, lower_later, Functor.map_map]
  · rfl
  all_goals
    cases s.2.inward _
    · rfl
    · simp only [Option.elim_some, _root_.map_bind, bind_map_left, Functor.map_map]

end Glaze.Game.Generated.Signing
