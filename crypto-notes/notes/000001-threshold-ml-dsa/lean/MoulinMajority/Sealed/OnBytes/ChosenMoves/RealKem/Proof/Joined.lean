import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Bound
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Opens
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Thinned
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.TablesLevels
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.TablesEcho
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.RingTo
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.RingFrom
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Masses
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.NamedTop
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SealsTop
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Logged
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Guarded
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Flowed
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Hidden
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Settle
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SolvedTop
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.CountsLast
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.CountsThin
/-! # The steps, joined -/
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
theorem steps (r : Reduced) : Steps := ⟨opens, thinned_holds, @drawsHidden, toRing, Solve.solved, Secrets.keysNamed, fromRing, @keysHidden, @echoes, @Log.Wider.toLogged,
  @Guard.Wider.toGuarded, @Flow.Wider.toFlowing, @Seal.Wider.toShut, @Naming.Wider.toNames, fun _ _ _ _ ver pick A => Settle.Wider.game_by ver pick A, r,
  passing, booksPass, masses⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
