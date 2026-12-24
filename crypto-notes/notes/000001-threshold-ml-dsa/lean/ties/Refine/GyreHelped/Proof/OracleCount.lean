import Refine.GyreHelped.Statement.Oracle
import Refine.GyreHelped.Proof.GameEnd
/-! # The calls of the reduction -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

theorem look_calls {N} {Q : Type} {R : Q → Type} (o : Q → Bool) (z : Point) (T : Table N) : (look (Q := Q) (R := R) z T).Calls o 0 := by
  unfold look; split
  · trivial
  · exact fun _ => trivial
theorem read_calls {N α} {Q : Type} {R : Q → Type} (o : Q → Bool) (p : Reading N α) (T : Table N) : (p.serve (look (Q := Q) (R := R)) T).Calls o 0 := by
  induction p generalizing T with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b T
  | ask x k ih => exact Prog.Calls.bind_le (look_calls o x T) (fun r => ih r.1 r.2) le_rfl
theorem forward_calls (P : Setting) (C key ids T j a msg rep ask out) (o) (h : o (.inr ask) = false) :
    (forward P C key ids T j a msg rep ask out).Calls o 0 := by
  unfold forward
  refine Prog.Calls.bind_le (read_calls o _ _) (b := 0) (fun ⟨d, T⟩ => ?_) le_rfl
  refine Prog.Calls.bind_le (a := 0) (b := 0) ⟨by simp [h], fun v => trivial⟩ (fun v => ?_) le_rfl
  exact Prog.Calls.bind_le (read_calls o _ _) (b := 0) (fun _ => trivial) le_rfl
theorem lazy_calls (P : Setting) (C key) (x st) :
    (lazyShim P C key x st).Calls (Sum.elim (fun _ => false) Layer.Ask.isHandoff) (1 * (Query.isHandoff x).toNat) ∧
    (lazyShim P C key x st).Calls (Sum.elim (fun _ => false) Layer.Ask.isOracle) (1 * (Query.isHash x).toNat) := by
  have relay_calls {τ : Type} {o j small step} {known : Option τ} {answer : τ → Up P.N (Bytes × List Name × Table P.N)} (h : ∀ k, (answer k).Calls o 0) :
      (relayWith C st j small step known answer).Calls o 0 := by
    unfold relayWith
    split
    · trivial
    split
    · trivial
    · split
      · exact Prog.Calls.bind_le (h _) (fun _ => .pure _ 0) le_rfl
      · trivial
  rcases x with _ | _ | _ | _ | z
  · exact ⟨Prog.Calls.bind_le (shim_calls blank P C _ _).1 (fun _ => .pure _ 0) le_rfl, Prog.Calls.bind_le (shim_calls blank P C _ _).2 (fun _ => .pure _ 0) le_rfl⟩
  · exact ⟨relay_calls fun _ => forward_calls _ _ _ _ _ _ _ _ _ _ _ _ rfl, relay_calls fun _ => forward_calls _ _ _ _ _ _ _ _ _ _ _ _ rfl⟩
  · exact ⟨relay_calls fun _ => forward_calls _ _ _ _ _ _ _ _ _ _ _ _ rfl, relay_calls fun _ => forward_calls _ _ _ _ _ _ _ _ _ _ _ _ rfl⟩
  · exact ⟨relay_calls fun _ => forward_calls _ _ _ _ _ _ _ _ _ _ _ _ rfl, relay_calls fun _ => forward_calls _ _ _ _ _ _ _ _ _ _ _ _ rfl⟩
  · rcases z with z | z | z
    · exact ⟨Prog.Calls.bind_le (look_calls _ _ _) (fun _ => .pure _ 0) le_rfl, Prog.Calls.bind_le (look_calls _ _ _) (fun _ => .pure _ 0) (Nat.zero_le _)⟩
    · simp only [lazyShim]
      split
      · exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩
      · exact ⟨Prog.Calls.bind_le (look_calls _ _ _) (fun _ => .pure _ 0) le_rfl, Prog.Calls.bind_le (look_calls _ _ _) (fun _ => .pure _ 0) (Nat.zero_le _)⟩
    · exact ⟨Prog.Calls.bind_le (look_calls _ _ _) (fun _ => .pure _ 0) le_rfl, Prog.Calls.bind_le (look_calls _ _ _) (fun _ => .pure _ 0) (Nat.zero_le _)⟩
theorem lifts_counts (P₀ : Setting) (B : RealForger P₀.N) (n Q₀ Q R : ℕ) (hB : B.Bounds n Q₀ Q R) : (fromReal P₀ B).Bounds n Q := by
  rintro ⟨pk, C, pair, x, T⟩ held
  refine ⟨?_, ?_⟩
  · exact Prog.Calls.bind_le (Prog.Calls.serve (fun x s => (lazy_calls { P₀ with a := pk.1, t := pk.2 } C _ x s).1) (hB.2 x held).1 _)
      (fun _ => .pure _ 0) (by omega)
  · exact Prog.Calls.bind_le (Prog.Calls.serve (fun x s => (lazy_calls { P₀ with a := pk.1, t := pk.2 } C _ x s).2) (hB.2 x held).2.1 _)
      (fun _ => .pure _ 0) (by omega)
end Refine.GyreHelped
