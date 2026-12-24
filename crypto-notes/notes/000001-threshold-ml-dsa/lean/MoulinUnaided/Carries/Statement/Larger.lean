import MoulinUnaided.Carries.Statement.RefusedActive
import MoulinUnaided.Carries.Statement.RefusedJoined
/-! # The win that commands to reshare do not void is the larger one, on the engine with carries -/
namespace MoulinUnaided.Carries
set_option synthInstance.maxSize 2048 in
/-- For each argument, the chances are at least those of the games as they stand. So the paths of `Witness/JoinedPath` and
`Witness/ActivePlay` that win with a positive chance win there too. -/
def Larger : Prop :=
  @Joined.forgeryC ≤ @Joined.Refused.forgeryC ∧
  @Joined.Many.forgeryC ≤ @Joined.Many.Refused.forgeryC ∧
  @Active.forgeryC ≤ @Active.Refused.forgeryC
end MoulinUnaided.Carries
