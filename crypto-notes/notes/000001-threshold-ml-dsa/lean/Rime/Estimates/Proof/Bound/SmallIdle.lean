import Rime.Estimates.Proof.Bound.SmallIdleKey
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.KeyWorld
noncomputable section
namespace Rime.Estimates.Bound
open Classical Finset Function Shared.Games Shared.GamesRime Common
namespace Idle
section
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W))
theorem sums_only {B : Rest.Share.Player ρ W} (b : ∀ i, Only None Any (B i)) (i) : Only None Any ((Rest.Share.toSums C').run B i) :=
  run_quiet (Rest.Share.toSums C') Any i ((only_sample _).map fun _ _ => trivial) b fun _ _ _ _ => trivial
theorem ideal_only {B : Rest.Core.Many.Caller ρ W} (b : ∀ i, Only None Any (B i)) (i) :
    Only None Any ((Rest.Core.Many.toIdeal C').run B i) :=
  run_quiet (Rest.Core.Many.toIdeal C') Any i trivial b fun _ _ _ _ => trivial
end
def world (n : ℕ) (C : Finset (Fin n)) (h : Fin n) : World n :=
  { Rime.Live.toyWorld n C h (fun _ _ _ _ => 0) with qG := 1, qRun := 2 ^ 24, qOff := 2 ^ 92, qC := 2 ^ 68, qS := 2 ^ 64 }
end Idle
end Rime.Estimates.Bound
