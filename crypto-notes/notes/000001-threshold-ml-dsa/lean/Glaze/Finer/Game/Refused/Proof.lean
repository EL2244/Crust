import Glaze.Finer.Game.Refused.Statement
import Glaze.Finer.Game.Main
import Glaze.Finer.Game.Whole.Main
import Glaze.Finer.Game.Closed.Main
import Common.Threshold.Refused.Proof.Marks
/-! # Glaze meets the condition on refused commands -/
noncomputable section
namespace Glaze.Game.Refused.Proof
open Common hiding Vec
open Common.Threshold Common.Threshold.Refused
variable {Γ : Setting} {Qa Qs Qr : ℕ}
theorem never : (scheme Γ).NeverReshares .refused := fun _ _ _ _ _ _ _ => rfl
theorem never₂ : (scheme₂ Γ).NeverReshares (.inner .refused) := fun _ _ _ _ _ _ _ => rfl
theorem never₃ : (scheme₃ Γ).NeverReshares (.inner .refused, none) := fun i run h new aux c s => by
  simp only [scheme₃]
  split_ifs <;> rfl
theorem allows (w i run x) (a : (model Γ Qa Qs).allows w i run x) : (model Γ Qa Qs).allows (w.heeded .refused) i run x := by
  have e : joins (w.heeded .refused) = joins w := congrArg List.toFinset (filterMap_heeded _ (fun _ _ _ _ _ _ _ => rfl) w _)
  have e' : answers (w.heeded .refused) = answers w := congrArg List.toFinset (filterMap_heeded _ (fun _ _ _ _ _ _ _ => rfl) w _)
  simp only [model] at a ⊢
  rw [e, e']; exact a
theorem allows₂ (w i run x) (a : (model₂ Γ Qa Qs Qr).allows w i run x) :
    (model₂ Γ Qa Qs Qr).allows (w.heeded (.inner .refused)) i run x := by
  simp only [model₂] at a ⊢
  rw [filterMap_heeded _ (fun _ _ _ _ _ _ _ => rfl) w, filterMap_heeded _ (fun _ _ _ _ _ _ _ => rfl) w]; exact a
theorem allows₃ (w i run x) (a : (model₃ Γ Qa Qs Qr).allows w i run x) :
    (model₃ Γ Qa Qs Qr).allows (w.heeded (.inner .refused, none)) i run x := by
  simp only [model₃, model₂, plainLog, List.filterMap_map] at a ⊢
  rw [filterMap_heeded _ (fun _ _ _ _ _ _ _ => rfl) w, filterMap_heeded _ (fun _ _ _ _ _ _ _ => rfl) w]; exact a
theorem meets : Meets := fun _ C _ _ _ =>
  ⟨⟨never, plain_foretold never allows (fun _ _ => id) C⟩,
    ⟨never₂, plain_foretold never₂ allows₂ (fun _ _ => id) C⟩,
    never₃, plain_foretold never₃ allows₃ (fun _ _ => id) C⟩
theorem strict_eq (C n) (A : Adversary (scheme Γ) _) : strict C n A = advantage n C (sieved C n A) :=
  plain_exact never allows (fun _ _ => id) ..
theorem strict₃_eq (C n Qr) (A : Adversary (scheme₃ Γ) _) : strict₃ C n Qr A = advantage₃ C n Qr (sieved₃ C n Qr A) :=
  plain_exact never₃ allows₃ (fun _ _ => id) ..
theorem counted {C n} {A : Adversary (scheme Γ) (Forgery (types Γ))} (u : Counted n A) : Counted n (sieved C n A) :=
  fun x => ⟨sieve_law (u x).1, sieve_law (u x).2⟩
theorem counted₃ {C n Qr} {A : Adversary (scheme₃ Γ) _} (u : Counted₃ n A) : Counted₃ n (sieved₃ C n Qr A) :=
  fun x => ⟨sieve_law (u x).1, sieve_law (u x).2⟩
theorem toKeyOnly : ToKeyOnly := fun Γ n C U j A a b u =>
  ⟨(strict_eq C n A).trans_le (Game.toKeyOnly Γ n C U j _ a b (counted u)), counted u⟩
theorem unforgeable : Unforgeable := fun Γ C n Qr U j A a b u =>
  let h := Whole.unforgeable Γ C n Qr U j _ a b (counted₃ (C := C) (Qr := Qr) u)
  ⟨(strict₃_eq C n Qr A).trans_le h.1, h.2⟩
theorem closed : Closed := fun ρ r L Qa Qs q qM a b c C Qr U j A d u =>
  let h := Closed.Main.overCoins ρ r L Qa Qs q qM a b c C Qr U j _ d (counted₃ (C := C) (Qr := Qr) u)
  ⟨(strict₃_eq C _ Qr A).trans_le h.1, h.2⟩
end Glaze.Game.Refused.Proof
