import Graupel.Turns.Crew.Proof.FollowEnds
import Graupel.Turns.Crew.Proof.FollowJoin
import Graupel.Turns.Crew.Proof.FollowOpenTop
import Graupel.Turns.Crew.Proof.FollowOthersAll
import Graupel.Turns.Crew.Proof.FollowPure
/-! # Graupel by turns: the game placed is Graupel's game around the wrapper -/
namespace Graupel.Turns.Crew
theorem follows : Follows :=
  Follow.joined Follow.oracles Follow.openings Follow.approvings Follow.others Follow.ends Follow.pure_step
end Graupel.Turns.Crew
