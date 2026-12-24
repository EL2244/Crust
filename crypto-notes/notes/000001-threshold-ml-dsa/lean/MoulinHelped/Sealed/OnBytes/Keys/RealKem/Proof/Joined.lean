import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.Bound
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.Opens
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.Thinned
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.TablesLevels
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.TablesEcho
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.RingTo
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.RingFrom
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.Masses
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.NamedTop
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.SealsTop
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.VeilTop
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.Logged
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.Guarded
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.Flowed
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.Hidden
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.Settle
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.SolvedTop
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.CountsLast
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.CountsThin
/-! # The steps, joined -/
namespace MoulinHelped.Sealed.OnBytes.Keys.RealKem
theorem steps (r : Reduced) : Steps := ⟨opens, thinned_holds, @drawsHidden, toRing, Solve.solved, Secrets.keysNamed, fromRing, @keysHidden, @echoes, @Log.Wider.toLogged,
  @Guard.Wider.toGuarded, @Flow.Wider.toFlowing, @Seal.Wider.toShut, @Veil.Wider.toVeiled, @Naming.Wider.toNames, fun _ _ _ _ ver pick A => Settle.Wider.game_by ver pick A, r,
  passing, booksPass, masses⟩
end MoulinHelped.Sealed.OnBytes.Keys.RealKem
