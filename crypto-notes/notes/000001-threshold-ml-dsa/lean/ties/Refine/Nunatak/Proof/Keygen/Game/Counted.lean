import Refine.Nunatak.Statement.KeygenGame
import Common.Tools.Calls
/-! # The calls of the reduction -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen Function

theorem calls_deliver {B : Hashes} {Yb : Type} (c : Party)
    (o : Call field (kem B) ⊕ Engine.Keygen.Wire.Ask field (kem B) Yb → Bool) (d : ℕ)
    (one : ∀ k i m h x, (o (.inr (.deliver k i m h x))).toNat ≤ d) (k i bad honest N) :
    (relay c (.deliver k i bad honest) N).Calls o d := by
  simp only [relay]
  split
  · trivial
  · split
    · trivial
    · exact .bind_le ((Prog.Calls.call _).mono (one _ _ _ _ _)) (fun r => by cases r <;> exact .pure _ 0) le_rfl
theorem counted : Counted := fun B Yb c A n d q _ a b o => by
  refine And.intro (Prog.Calls.map ?_) (And.intro (Prog.Calls.map ?_) (And.intro (Prog.Calls.map ?_) fun z => Prog.Calls.map ?_))
  · refine (Prog.Calls.serve (k := 1) (fun m N => ?_) a []).mono (one_mul _).le
    cases m with
    | start ρ => exact .bind_le (.call_one _) (fun _ => .pure _ 0) le_rfl
    | deliver => exact calls_deliver c _ 0 (fun _ _ _ _ _ => le_rfl) _ _ _ _ _
    | _ => exact .map (.call_zero rfl _)
  · refine (Prog.Calls.serve (k := 1) (fun m N => ?_) b []).mono (one_mul _).le
    cases m with
    | start ρ => exact .bind_le (.call_zero rfl 0) (fun _ => .pure _ 0) le_rfl
    | deliver => exact calls_deliver c _ 1 (fun _ _ _ _ _ => le_rfl) _ _ _ _ _
    | _ => exact .map (.call_zero rfl _)
  · refine (Prog.Calls.serve (k := 1) (fun m N => ?_) o []).mono (one_mul _).le
    cases m with
    | start ρ => exact .bind_le (.call_zero rfl 0) (fun _ => .pure _ 0) le_rfl
    | deliver => exact calls_deliver c _ 0 (fun _ _ _ _ _ => le_rfl) _ _ _ _ _
    | oracle => exact .map (.call_one _)
    | _ => exact .map (.call_zero rfl _)
  · refine (Prog.Calls.serve (k := 1) (fun m N => ?_) z []).mono (one_mul _).le
    cases m with
    | start ρ => exact .bind_le (.call_zero rfl 0) (fun _ => .pure _ 0) le_rfl
    | deliver => exact calls_deliver c _ 0 (fun _ _ _ _ _ => le_rfl) _ _ _ _ _
    | batch => exact .map (.call_one _)
    | _ => exact .map (.call_zero rfl _)

end Refine.Nunatak.Keygen.Game
