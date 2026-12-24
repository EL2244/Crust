import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.Bound
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.Opens
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.Thinned
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.TablesLevels
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.TablesEcho
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.RingTo
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.RingFrom
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.Masses
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.NamedTop
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.SealsTop
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.Logged
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.Guarded
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.Flowed
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.Hidden
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.Settle
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.SolvedTop
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.CountsLast
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Proof.CountsThin
/-! # The steps, joined -/
namespace MoulinMajority.Sealed.OnBytes.Moves.RealKem
theorem steps (r : Reduced) : Steps := ⟨opens, thinned_holds, @drawsHidden, toRing, Solve.solved, Secrets.keysNamed, fromRing, @keysHidden, @echoes, @Log.Wider.toLogged,
  @Guard.Wider.toGuarded, @Flow.Wider.toFlowing, @Seal.Wider.toShut, @Naming.Wider.toNames, fun _ _ _ _ ver pick A => Settle.Wider.game_by ver pick A, r,
  passing, booksPass, masses⟩
end MoulinMajority.Sealed.OnBytes.Moves.RealKem
