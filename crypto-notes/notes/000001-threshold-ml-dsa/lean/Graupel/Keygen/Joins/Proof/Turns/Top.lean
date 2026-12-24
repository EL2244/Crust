import Graupel.Keygen.Joins.Proof.Turns.Bounds
import Graupel.Keygen.Joins.Proof.Staged.Held
import Graupel.Keygen.Joins.Proof.Staged.Step
/-! # Form 0 and tokens after the protocol of key generation: the claims -/
namespace Graupel.Keygen.Joins
open Turning
theorem Crews.staged : Crews.Staged := fun c _ F Z C blind fit =>
  ⟨(Crews.plain_fits blind C F Z).staged c blind fit, ((Crews.plain_fits blind C F Z).held _).staged c blind fit, fun form n =>
    ⟨(Crews.lists_fits blind C F Z form n).staged c blind fit, ((Crews.lists_fits blind C F Z form n).held _).staged c blind fit⟩⟩
theorem Tokens.staged : Tokens.Staged := fun c _ F Z C blind one fit =>
  ⟨(Tokens.plain_fits blind C F Z one).staged c blind fit, fun form n => (Tokens.lists_fits blind C F Z one form n).staged c blind fit⟩
theorem Crews.unforgeable (carries : Links.Joins.Own.Carries) : Crews.Unforgeable := Crews.unforgeable_of Crews.staged carries
theorem Tokens.unforgeable (carries : Links.Joins.Own.Carries) : Tokens.Unforgeable := Tokens.unforgeable_of Tokens.staged carries
end Graupel.Keygen.Joins
