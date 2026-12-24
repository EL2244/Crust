import Rime.BoundSessions.Proof.Game.Sessions.Relay
import Rime.BoundSessions.Statement.Claims
namespace Rime.BoundSessions.Model
export Rime.Model (rename)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Small

end Rime.BoundSessions.Model.Small
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop.Pass (bounds_layer)

namespace Small

variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}
theorem relay_calls (c : O ⊕ Send ρ W → Bool) (w : ℕ) (one : ∀ y, (c (.inr y)).toNat ≤ w)
    (y : Move ρ W) (s : Links) : Law.Calls (onBelow c) (relay (Rep := Rep) y s) w := by
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, y⟩ <;> unfold relay
  · dsimp only; split_ifs
    · exact ⟨one _, fun _ => trivial⟩
    · trivial
  · exact ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · exact fun _ _ => ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
theorem down_profile : (down ρ W Rep).Profile Sum.isLeft Sum.isLeft id := by
  rintro (o | y) s hx
  · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases hx
theorem down_quiet (y : Move ρ W) (s : Links) : Law.Calls (onBelow Sum.isLeft) (relay (Rep := Rep) y s) 0 :=
  relay_calls _ 0 (fun _ => le_rfl) y s
end Small
open Rime.BoundSessions.Model.Small Small

theorem relayed : Relayed := by
  intro ρ W
  refine ⟨fun O Rep A v N => ⟨fun h => ?_, fun h => ?_, fun q h i => ?_⟩, fun I Q Q' α R R' e back o o' eo A v N => ⟨fun h => ?_, fun h i => ?_⟩⟩
  · refine bounds_run (down ρ W Rep) () _ _ down_profile (fun _ => trivial) ?_ (fun _ _ => trivial) h
    rintro (o | y) s hx
    · exact absurd rfl hx
    · exact down_quiet y s
  · rw [← one_mul N]
    refine calls_run (down ρ W Rep) _ _ 1 (fun _ => trivial) ?_ (fun _ _ => trivial) h
    rintro (o | y) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact relay_calls _ 1 (fun _ => Bool.toNat_le _) y s
  · rw [← one_mul q]
    refine calls_run (down ρ W Rep) _ _ 1 (fun _ => trivial) ?_ (fun _ _ => trivial) h i
    rintro (o | y) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact down_quiet y s
  · refine bounds_run (rename R' e back) () _ _ (fun x s hx => ⟨.ask (.inl (e x)) fun r => .ret (back x r), rfl, fun _ =>
      ⟨(eo x).trans hx, le_rfl, fun _ => trivial⟩⟩) (fun _ => trivial) (fun x s hx => ⟨?_, fun _ => trivial⟩) (fun _ _ => trivial) h
    show (o' (e x)).toNat ≤ 0
    simp [eo, hx]
  · rw [← one_mul N]
    refine calls_run (rename R' e back) _ _ 1 (fun _ => trivial) (fun x s => ⟨?_, fun _ => trivial⟩) (fun _ _ => trivial) h i
    show (!o' (e x)).toNat ≤ 1 * (!o x).toNat
    simp [eo]
end Rime.BoundSessions.Model
