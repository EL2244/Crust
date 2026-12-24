import Refine.Nunatak.Statement.KeygenBound
import Common.Tools.Calls
/-! # The calls of the reduction to the game with bound broadcasts -/
noncomputable section
namespace Refine.Nunatak.Keygen.Bound
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen Function

variable {B : Hashes} {Yb α : Type} (c : Party)
theorem calls_deliver (o : Call field (kem B) ⊕ Engine.Keygen.Bind.Ask field (kem B) Yb → Bool) (d : ℕ)
    (one : ∀ k i m p g s x, (o (.inr (.deliver k i m p g s x))).toNat ≤ d) (k i z src N) :
    (relay c (.deliver k i z src) N).Calls o d := by
  simp only [relay]
  split
  · trivial
  · split
    · trivial
    · exact .bind_le ((Prog.Calls.call _).mono (one _ _ _ _ _ _ _)) (fun r => by rcases r with _ | ⟨_, _⟩ <;> exact .pure _ 0) le_rfl
variable {A : Adversary B Yb α} {n : ℕ}
theorem starts (a : A.Calls (· matches .start _) n) : (toBind c A).Calls (· matches .inr (.start _)) n := by
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun m N => ?_) a []).mono (one_mul _).le)
  cases m with
  | start ρ => exact .bind_le (.call_one _) (fun _ => .pure _ 0) le_rfl
  | deliver => exact calls_deliver c _ 0 (fun _ _ _ _ _ _ _ => le_rfl) _ _ _ _ _
  | _ => exact .map (.call_zero rfl _)
theorem delivers (a : A.Calls (· matches .deliver ..) n) : (toBind c A).Calls (· matches .inr (.deliver ..)) n := by
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun m N => ?_) a []).mono (one_mul _).le)
  cases m with
  | start ρ => exact .bind_le (.call_zero rfl 0) (fun _ => .pure _ 0) le_rfl
  | deliver => exact calls_deliver c _ 1 (fun _ _ _ _ _ _ _ => le_rfl) _ _ _ _ _
  | _ => exact .map (.call_zero rfl _)
theorem asks (a : A.Calls (· matches .oracle _) n) : (toBind c A).Calls Sum.isLeft n := by
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun m N => ?_) a []).mono (one_mul _).le)
  cases m with
  | start ρ => exact .bind_le (.call_zero rfl 0) (fun _ => .pure _ 0) le_rfl
  | deliver => exact calls_deliver c _ 0 (fun _ _ _ _ _ _ _ => le_rfl) _ _ _ _ _
  | oracle => exact .map (.call_one _)
  | _ => exact .map (.call_zero rfl _)
theorem counted : Counted := fun _ _ _ c _ _ _ _ a b o => ⟨starts c a, delivers c b, asks c o⟩

end Refine.Nunatak.Keygen.Bound
