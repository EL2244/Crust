import Graupel.Moves.Quantum.Proof.UpperPlan
import Graupel.Proof.Resharing.KeyBase
/-! # Across resharing, with calls in superposition: looks as calls of the PRF -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Edge
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type} (F : Prims E L kem.CT) (S : Source)

/-- A look, as a call of the PRF. -/
def down : (x : Hatch L kem) → Prog (Door L kem) Door.Reply x.Reply | .inl x => call x | .inr z => call (Door.ask z.1 z.2)
/-- The calls of the classical players, as calls of these players. -/
def up : (y : Door L kem ⊕ Oracles) → Prog (Hatch L kem ⊕ Oracles) (Two Hatch.Reply Oracles.Ans) (Two Door.Reply Oracles.Ans y)
  | .inl x => call (Sum.inl (Sum.inl x)) | .inr z => call (Sum.inr z)
variable (test : Test E) (pass : Keys → Bool) (fin : Bytes × Sig → Players F → Prog Oracles Oracles.Ans β) (lost : β)
theorem players_eq : let P := Moves.players F S test pass fin lost; let P' := players F S test pass fin lost
    (∀ i, P'.first i = (P.first i).via up) ∧ (∀ a s, P'.last a s = (P.last a s).via up) ∧
    ∀ x s, (∀ z, x ≠ .inl (.inl (.oracle (.inr z)))) → P'.host x s = (P.host x s).via up := by
  refine ⟨fun i => ?_, fun a s => ?_, ?_⟩
  rotate_right
  rintro ((((z | z) | _ | _ | _) | _) | _) s h
  case inl.inl.oracle.inr => exact absurd rfl (h z)
  all_goals exact congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)
theorem run_down (A : Adversary F S) (i) :
    ((players F S test pass fin lost).run A i).via down = (Moves.players F S test pass fin lost).run A i := by
  obtain ⟨a, b, c⟩ := players_eq F S test pass fin lost
  have back {γ : Type} (p : Over L kem γ) : (p.via up).via (Keys.beneath down) = p := by
    rw [via_twice]; refine Eq.trans (congrArg (Prog.via · p) (funext ?_)) (via_self p)
    rintro (_ | _) <;> rfl
  rw [Layer.run, Keys.via_aside, Layer.run]
  refine congrArg _ ((Hop.via_bind ..).trans (congrArg₂ _ ((congrArg _ (a i)).trans (back _)) (funext fun y => (Hop.via_bind ..).trans
    (congrArg₂ _ ((Hop.via_serve ..).trans (congrArg (Prog.serve · _ _) (funext₂ fun x s => ?_)))
      (funext fun r => (congrArg _ (b ..)).trans (back _))))))
  by_cases h : ∃ z, x = .inl (.inl (.oracle (.inr z)))
  · obtain ⟨z, rfl⟩ := h; rcases s with s | s <;> rfl
  · exact (congrArg _ (c x s (not_exists.1 h))).trans (back _)
theorem calls_down {c : Door L kem → Bool} {p : Prog (Hatch L kem) Hatch.Reply α} {n} (h : Law.Calls c (p.via down) n) :
    Law.Calls (onBelow c) p n := by
  induction p generalizing n with
  | ret => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    rcases x with x | z
    exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ⟨Nat.zero_le _, fun r => Law.calls_mono (ih r (h.2 r)) (Nat.sub_le ..)⟩]
end Graupel.Reshare.Moves.Steady.Edge
