import Rime.BoundSessions.Proof.Game.Sessions.Face
import Rime.BoundSessions.Statement.Claims
open Common.Hop Rime.BoundSessions.Model.Small
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (Drawless)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Small

end Rime.BoundSessions.Model.Small
namespace Rime.BoundSessions.Wide
export Rime.Wide (Stream)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop (via_bind via_map raise_lower chance_eq chance_on)

open Rime.BoundSessions.Model.Small Small

variable {ρ : Row} {W : World ρ.n}
theorem renamed : Renamed := by
  intro ρ W c
  refine ⟨fun B => ?_, fun C => ⟨fun whole B => ?_, fun B => ?_⟩⟩
  · unfold below toTyped
    refine chance_rename (BoundSessions.game (signer ρ W) c) _ _ ?_ ?_ ?_ B
    · exact Small.via_call _
    · rintro (z | y) s
      · rfl
      · exact (Small.via_call _).trans ((map_same _).trans (raise_lower _)).symm
    · exact fun _ _ => Small.via_call _
  · unfold below toBytes
    refine chance_rename (Whole.game C whole (BoundSessions.game (signer ρ W) c).last) _ _ ?_ ?_ ?_ B
    · exact (raise_lower _).symm
    · rintro ((z | z) | y) s
      · rfl
      · rfl
      · exact ((map_same _).trans (raise_lower _)).symm
    · exact fun _ _ => (raise_lower _).symm
  · have twice {β : Type} (p : X (signer ρ W) β) :
        p.via (_root_.Rime.BoundSessions.Model.both C).text = raise (lower ((raise (lower (p.via C.text))).via (Wide.bytes C))) := by
      rw [raise_lower, raise_lower, Small.via_via]; rfl
    unfold below toBoth
    refine chance_rename (Wide.both C (BoundSessions.game (signer ρ W) c).last) _ _ ?_ ?_ ?_ B
    · exact twice _
    · rintro ((z | z) | y) s
      · rfl
      · rfl
      · exact (twice _).trans (map_same _).symm
    · exact fun _ _ => twice _

theorem hosts : Host := by
  refine fun ρ W => ⟨fun x k least weak o => ⟨o, id, fun _ => rfl⟩, fun w _ => ⟨fun whole x k least weak o => ?_, fun x k least weak o => ?_⟩⟩
  · rcases o with y | rho
    · exact ⟨.o y, Whole.shown _ whole y, fun _ => rfl⟩
    · exact ⟨.a rho, id, fun _ => rfl⟩
  · rcases o with p | y
    · exact ⟨.inl p, id, fun _ => rfl⟩
    · exact ⟨.inr (.o y), Whole.shown _ false y, fun _ => rfl⟩

theorem Small.text_drawless (C : Whole.Coding (signer ρ W)) (z) : Drawless (C.text z) := by cases z <;> exact fun _ => trivial
theorem Small.bytes_drawless (C : Whole.Coding (signer ρ W)) (z) : Drawless (Wide.bytes C z) := by
  cases z
  · exact fun _ => trivial
  · exact drawless_each fun _ => drawless_each fun _ _ => trivial
theorem Small.ora_countable (z : Ora (signer ρ W)) : Countable z.Ans := by
  rcases z with x | _ | x | _
  · cases x
    case draw x => cases x <;> infer_instance
    case dealDraw x => cases x <;> infer_instance
    all_goals infer_instance
  · infer_instance
  · show Countable (Masked.Point.Ans x)
    cases x <;> infer_instance
  · infer_instance
theorem steadies : Steadies := by
  refine fun ρ W => ⟨⟨ora_countable, fun _ _ => trivial, fun _ _ => trivial⟩, fun w _ => ⟨fun whole =>
    ⟨hash_countable _, ?_, text_drawless _⟩, ?_, ?_, fun z => drawless_via (text_drawless _ z) (bytes_drawless _)⟩⟩
  · rintro (_ | _) <;> exact fun _ => trivial
  · rintro (_ | z)
    · exact inferInstanceAs (Countable Wide.Stream)
    · exact hash_countable _ z
  · rintro (_ | _) <;> exact fun _ => trivial
end Rime.BoundSessions.Model
