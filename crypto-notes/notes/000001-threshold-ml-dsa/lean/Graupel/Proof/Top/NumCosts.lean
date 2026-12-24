import Graupel.Proof.Top.RowHop
import Graupel.Proof.TwoSignTopShape
open Graupel.Lock Graupel.Reductions
/-! # Graupel: the counts of the reductions' calls -/
noncomputable section
namespace Graupel
open Classical Finset Function Common
open Graupel.Proof.Two
theorem lock_asks (S : Setting) (m : Fin 5) (B : Hop.Caller (Lock.Call.Reply S)) :
    Asks ((reduction S m).run B ()) (S.cap * 768 * 64) := by
  obtain ⟨p, spots, -⟩ := Lock.profiles Proof.Hops.tools
  refine Law.calls_mono ((p S m).2.2 B ()) ?_
  rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (spots m))
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)

theorem asks_sub : Asks (toOpening.run (central F T N C A) ()) 1 := opening_asks _
theorem asks_circ : Asks (toCircular.run (central F T N C A) ()) 1 := circular_asks _
theorem asks_blocks : Asks ((toBlocks caps engine).run (tableless F T N C A) ()) (2 ^ 64) :=
  (Sign.profiles caps engine).2.2.2.2.1.2 (tableless F T N C A) ()
theorem asks_lock (m : Fin 5) : Asks ((reduction (Sign.setup caps engine) m).run
    ((toLock caps engine).run (freshBlocks F T N C A)) ()) (2 ^ 60 * 768 * 64) :=
  lock_asks _ m _
end Graupel
