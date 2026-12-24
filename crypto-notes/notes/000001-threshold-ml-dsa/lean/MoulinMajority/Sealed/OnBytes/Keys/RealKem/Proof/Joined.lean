import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.Bound
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.Opens
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.Thinned
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.TablesLevels
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.TablesEcho
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.RingTo
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.RingFrom
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.Masses
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.NamedTop
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.SealsTop
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.Logged
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.Guarded
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.Flowed
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.Hidden
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.Settle
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.SolvedTop
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.CountsLast
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Proof.CountsThin
/-! # The steps, joined -/
namespace MoulinMajority.Sealed.OnBytes.Keys.RealKem
theorem steps (r : Reduced) : Steps := ⟨opens, thinned_holds, @drawsHidden, toRing, Solve.solved, Secrets.keysNamed, fromRing, @keysHidden, @echoes, @Log.Wider.toLogged,
  @Guard.Wider.toGuarded, @Flow.Wider.toFlowing, @Seal.Wider.toShut, @Naming.Wider.toNames, fun _ _ _ _ ver pick A => Settle.Wider.game_by ver pick A, r,
  passing, booksPass, masses⟩
end MoulinMajority.Sealed.OnBytes.Keys.RealKem
