import Sylvanite.Spec.Math.Nizk.Defs
import Sylvanite.Spec.Nizk.TailA
import Sylvanite.Spec.Nizk.TailB
/-! The round errors `TailB.eps` of tail B: degree test, projection, batching. -/
open Polynomial ENNReal
namespace Sylvanite.Nizk

variable {St Wit Coins Msg Part Leaf X D : Type}

variable [Fintype X] [Nonempty X]

namespace TailB
variable {F Con Grp : Type} [Field F] [Fintype F] [Fintype Con] [DecidableEq Con]
  {m k l η nz ρ nb dq : ℕ}

/-- The round errors of tail B: degree test, projection, batching. -/
noncomputable def eps (T : TailB F St X Con Grp m k l η nz ρ nb dq) (a : ℕ) (εp : ℝ≥0∞) :
    ℕ → ℝ≥0∞
  | 0 => epsDeg (2 ^ T.logN) (k + l) a (Fintype.card F) η
  | 1 => εp
  | _ => ((Fintype.card F : ℝ≥0∞) ^ ρ)⁻¹
end TailB

end Sylvanite.Nizk
