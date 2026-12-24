import Ml87.Glaze.Game.Refused.Statement
import Ml87.Glaze.Game.Refused.Swap
import Ml87.Glaze.Game.Main
import Ml87.Glaze.Game.Whole.Main
import Ml87.Glaze.Game.Closed.Main
/-! # Glaze at ML-DSA-87 does not read the old committee of a command to reshare -/
noncomputable section
namespace Glaze.Game.Refused.Proof
open Common hiding Vec
open Common.Threshold Ml87.Glaze
variable {Γ : Setting} {Qa Qs Qr : ℕ}
theorem deaf : (model Γ Qa Qs).Deaf := by
  refine ⟨fun _ _ x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  have e : joins w.voided = joins w := congrArg List.toFinset (Swap.filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w)
  have e' : answers w.voided = answers w := congrArg List.toFinset (Swap.filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w)
  simp only [model]
  rw [e, e']
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem deaf₃ : (model₃ Γ Qa Qs Qr).Deaf := by
  refine ⟨fun _ _ x => ?_, fun w i run x => ?_, fun _ _ => Iff.rfl⟩
  · rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  simp only [model₃, model₂, plainLog, List.filterMap_map]
  rw [Swap.filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w, Swap.filterMap_voided _ (fun _ _ _ _ _ _ _ => rfl) w]
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
theorem meets : Meets := fun _ _ _ _ => ⟨deaf, deaf₃⟩
theorem counted {n} {A : Adversary (scheme Γ) (Forgery (types Γ))} (u : Counted n A) : Counted n ((scheme Γ).swap.run A) :=
  fun x => ⟨Swap.calls (fun _ _ _ => rfl) (u x).1, Swap.calls (fun _ _ _ => rfl) (u x).2⟩
theorem counted₃ {n} {A : Adversary (scheme₃ Γ) _} (u : Counted₃ n A) : Counted₃ n ((scheme₃ Γ).swap.run A) :=
  fun x => ⟨Swap.calls (fun _ _ _ => rfl) (u x).1, Swap.calls (fun _ _ _ => rfl) (u x).2⟩
theorem toKeyOnly : ToKeyOnly := fun Γ n C U j A a b u =>
  ⟨(Swap.exact deaf ..).trans_le (Game.toKeyOnly Γ n C U j _ a b (counted u)), counted u⟩
theorem unforgeable : Unforgeable := fun Γ C n Qr U j A a b u =>
  let h := Whole.unforgeable Γ C n Qr U j _ a b (counted₃ u)
  ⟨(Swap.exact deaf₃ ..).trans_le h.1, h.2⟩
theorem closed : Closed := fun ρ r L Qa Qs q qM a b c C Qr U j A d u =>
  let h := Closed.Main.overCoins ρ r L Qa Qs q qM a b c C Qr U j _ d (counted₃ u)
  ⟨(Swap.exact deaf₃ ..).trans_le h.1, h.2⟩
end Glaze.Game.Refused.Proof
