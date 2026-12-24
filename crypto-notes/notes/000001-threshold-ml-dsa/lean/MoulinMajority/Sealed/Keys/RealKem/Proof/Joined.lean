import MoulinMajority.Sealed.Keys.RealKem.Proof.Bound
import MoulinMajority.Sealed.Keys.RealKem.Proof.Opens
import MoulinMajority.Sealed.Keys.RealKem.Proof.Thinned
import MoulinMajority.Sealed.Keys.RealKem.Proof.TablesLevels
import MoulinMajority.Sealed.Keys.RealKem.Proof.TablesEcho
import MoulinMajority.Sealed.Keys.RealKem.Proof.RingTo
import MoulinMajority.Sealed.Keys.RealKem.Proof.RingFrom
import MoulinMajority.Sealed.Keys.RealKem.Proof.Masses
import MoulinMajority.Sealed.Keys.RealKem.Proof.NamedTop
import MoulinMajority.Sealed.Keys.RealKem.Proof.SealsTop
import MoulinMajority.Sealed.Keys.RealKem.Proof.Logged
import MoulinMajority.Sealed.Keys.RealKem.Proof.Guarded
import MoulinMajority.Sealed.Keys.RealKem.Proof.Flowed
import MoulinMajority.Sealed.Keys.RealKem.Proof.Hidden
import MoulinMajority.Sealed.Keys.RealKem.Proof.Settle
import MoulinMajority.Sealed.Keys.RealKem.Proof.SolvedTop
import MoulinMajority.Sealed.Keys.RealKem.Proof.CountsLast
import MoulinMajority.Sealed.Keys.RealKem.Proof.CountsThin
/-! # The steps, joined -/
namespace MoulinMajority.Sealed.Keys.RealKem
theorem steps (r : Reduced) : Steps := ⟨opens, thinned_holds, @drawsHidden, toRing, Solve.solved, Secrets.keysNamed, fromRing, @keysHidden, @echoes, @Log.Wider.toLogged,
  @Guard.Wider.toGuarded, @Flow.Wider.toFlowing, @Seal.Wider.toShut, @Naming.Wider.toNames, fun _ _ _ _ ver pick A => Settle.Wider.game_by ver pick A, r,
  passing, booksPass, masses⟩
end MoulinMajority.Sealed.Keys.RealKem
