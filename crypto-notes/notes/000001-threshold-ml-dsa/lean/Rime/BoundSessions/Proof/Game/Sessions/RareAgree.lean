import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model.Rarely
open Classical Finset Function Shared.Games Shared.GamesRime Common

theorem xor_zero {a b : Fin 256} (h : (Fin.ofNat 256 (a.val ^^^ b.val)) = a) : b = 0 := by
  have l : a.val ^^^ b.val < 2 ^ 8 := Nat.xor_lt_two_pow a.2 b.2
  have e := congrArg Fin.val h
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (show _ < 256 from l)] at e
  have := congrArg (a.val ^^^ ·) e
  exact Fin.ext (by simpa [← Nat.xor_assoc] using this)
end Rime.BoundSessions.Model.Rarely
