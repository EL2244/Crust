import Glaze.Game.Refused.Layers.Statement
import Glaze.Game.Pool.Main
import Glaze.Game.Argument.Main
import Glaze.Game.Witness.Forging
import Common.Threshold.Refused.Main
/-! # Glaze does not read the old committee of a command to reshare -/
noncomputable section
namespace Glaze.Game.Refused.Layers.Proof
open Common hiding Vec
open Common.Threshold Common.Threshold.Refused
section
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
theorem filterMap_voided (f : Event S → Option β) (skip : ∀ i run h new aux o n,
    f (.step i run (voided (.inl (.reshare h new aux))) o n) = f (.step i run (.inl (.reshare h new aux)) o n)) (w : Log S) :
    w.voided.events.filterMap f = w.events.filterMap f := by
  show (w.events.map _).filterMap f = _
  rw [List.filterMap_map]
  refine List.filterMap_congr fun e _ => ?_
  rcases e with ⟨i, run, (_ | _ | _ | _ | _) | _, o, n⟩ | i
  case step.inl.reshare => exact skip ..
  all_goals rfl
theorem swap_law {o : Move S → Bool} (h : ∀ i run y, o (.step i run (voided y)) = o (.step i run y)) {A : Adversary S α} {n x}
    (u : Law.Calls o (A x) n) : Law.Calls o (S.swap.run A x) n := (((swap_counts _ _ _ _ S).1 A x).1 o n h).1 u
/-- The swap keeps each count also for a program that goes on after the adversary. -/
theorem then_law {o : Move S → Bool} (h : ∀ i run y, o (.step i run (voided y)) = o (.step i run y))
    {p : Prog (Move S) Move.Reply α} {k : α → Prog (Move S) Move.Reply β} {n} (x) (u : Law.Calls o (p >>= k) n) :
    Law.Calls o (S.swap.run (fun _ => p) x >>= k) n := by
  induction p generalizing n with
  | ret a => exact u
  | draw q f ih => exact fun b m => ih b (u b m)
  | ask y f ih =>
    rcases y with z | ⟨i, run, y⟩ | i | ⟨c, y⟩
    case step => exact ⟨(congrArg Bool.toNat (h i run y)).le.trans u.1, fun r => (h i run y).symm ▸ ih r (u.2 r)⟩
    all_goals exact ⟨u.1, fun r => ih r (u.2 r)⟩
end
variable {Γ : Setting} {Qa Qs Qr : ℕ}
theorem deaf : (model Γ Qa Qs).Deaf := by
  refine ⟨fun _ _ x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  have e : joins w.voided = joins w := congrArg List.toFinset (filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w)
  have e' : answers w.voided = answers w := congrArg List.toFinset (filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w)
  simp only [model]
  rw [e, e']
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem deaf₂ : (model₂ Γ Qa Qs Qr).Deaf := by
  refine ⟨fun _ _ x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  simp only [model₂]
  rw [filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w, filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w]
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem deaf₃ : (model₃ Γ Qa Qs Qr).Deaf := by
  refine ⟨fun _ _ x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  simp only [model₃, model₂, plainLog, List.filterMap_map]
  rw [filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w, filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w]
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem meets : Meets := fun _ _ _ _ => ⟨⟨deaf, deaf₂, deaf₃⟩, fun _ _ h => h.1, fun _ _ h => h.1, fun _ _ h => h.1⟩
theorem pool : PoolToKeyOnly := fun Γ C n Qr U j A a b u =>
  have c : Counted₂ n ((scheme₂ Γ).swap.run A) := fun x => ⟨swap_law (fun _ _ _ => rfl) (u x).1, swap_law (fun _ _ _ => rfl) (u x).2⟩
  ⟨(swap_exact _ _ _ _ _ _ deaf₂ ..).trans_le (Game.poolToKeyOnly Γ C n Qr U j _ a b c), c⟩
theorem whole : WholeToKeyOnly := fun Γ C n Qr U j A a t b u =>
  have c : Counted₃ n ((scheme₃ Γ).swap.run A) := fun x => ⟨swap_law (fun _ _ _ => rfl) (u x).1, swap_law (fun _ _ _ => rfl) (u x).2⟩
  ⟨(swap_exact _ _ _ _ _ _ deaf₃ ..).trans_le (Game.wholeToKeyOnly Γ C n Qr U j _ a t b c), c⟩
theorem secret : KeySecret := fun Γ n C U j A M' a b u =>
  have c : Counted n (Untested.signing ((scheme Γ).swap.run A) M') := fun x =>
    ⟨then_law (fun _ _ _ => rfl) x (u x).1, then_law (fun _ _ _ => rfl) x (u x).2⟩
  ⟨(swap_exact _ _ _ _ _ _ deaf ..).trans_le (Untested.keySecret Γ n C U j _ M' a b c), c⟩
end Glaze.Game.Refused.Layers.Proof
