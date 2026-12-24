import Rime.BoundSessions.Proof.KeyGeneration.EndRoute
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Twin Twin.of_calls Twin.«over» Twin.«then» TwinO TwinO.«over» TwinO.«then» calls twinO_discard twinO_fail twinO_ite twinO_pure twin_each twin_ite twin_pure twin_sample)
end Rime.BoundSessions.Keygen
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.BoundSessions.Keygen.Ending
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G)
variable (b : Box' T)
theorem read_twin (x) : Twin given Eq (read C' ld 13 b x) (read C' ld 13 b x) := by
  cases x <;> simp only [read, readImage, Nat.reduceLeDiff, if_true] <;> (try split) <;>
  repeat' first
    | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
    | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl
    | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
    | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
    | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩
end Rime.BoundSessions.Keygen.Ending
