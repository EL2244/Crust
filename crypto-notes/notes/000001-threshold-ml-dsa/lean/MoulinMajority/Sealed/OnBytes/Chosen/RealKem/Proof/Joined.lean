import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.Bound
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.Opens
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.Thinned
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.TablesLevels
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.TablesEcho
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.RingTo
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.RingFrom
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.Masses
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.NamedTop
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.SealsTop
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.Logged
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.Guarded
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.Flowed
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.Hidden
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.Settle
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.SolvedTop
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.CountsLast
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Proof.CountsThin
/-! # The steps, joined -/
namespace MoulinMajority.Sealed.OnBytes.Chosen.RealKem
theorem steps (r : Reduced) : Steps := ⟨opens, thinned_holds, @drawsHidden, toRing, Solve.solved, Secrets.keysNamed, fromRing, @keysHidden, @echoes, @Log.Wider.toLogged,
  @Guard.Wider.toGuarded, @Flow.Wider.toFlowing, @Seal.Wider.toShut, @Naming.Wider.toNames, fun _ _ _ _ ver pick A => Settle.Wider.game_by ver pick A, r,
  passing, booksPass, masses⟩
end MoulinMajority.Sealed.OnBytes.Chosen.RealKem
