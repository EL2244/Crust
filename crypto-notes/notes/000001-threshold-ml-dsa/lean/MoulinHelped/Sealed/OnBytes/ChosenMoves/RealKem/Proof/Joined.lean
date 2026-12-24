import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Bound
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Opens
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Thinned
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.TablesLevels
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.TablesEcho
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.RingTo
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.RingFrom
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Masses
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.NamedTop
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SealsTop
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.VeilTop
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Logged
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Guarded
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Flowed
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Hidden
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Settle
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SolvedTop
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.CountsLast
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.CountsThin
/-! # The steps, joined -/
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
theorem steps (r : Reduced) : Steps := ⟨opens, thinned_holds, @drawsHidden, toRing, Solve.solved, Secrets.keysNamed, fromRing, @keysHidden, @echoes, @Log.Wider.toLogged,
  @Guard.Wider.toGuarded, @Flow.Wider.toFlowing, @Seal.Wider.toShut, @Veil.Wider.toVeiled, @Naming.Wider.toNames, fun _ _ _ _ ver pick A => Settle.Wider.game_by ver pick A, r,
  passing, booksPass, masses⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
