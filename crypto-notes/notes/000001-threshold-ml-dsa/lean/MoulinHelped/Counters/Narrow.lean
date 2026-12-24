import MoulinHelped.Model.Task
import MoulinHelped.Adaptive.Static.Model.Task
import MoulinMajority.Counters.Narrow
/-! # The searches for the dither of one rounding party succeed

The statement of `MoulinMajority/Counters/Narrow.lean`, for the copies of the searches in helped Moulin. -/
open Moulin MoulinMajority
namespace MoulinHelped
/-- **Wider searches.** On both dithers of each parameter set, and for each f, wider searches give the same sampler. -/
theorem narrowChain_same (c : Proof.Class) (a b k f : ℕ) :
    ∀ d ∈ [c.row.d1, c.row.d2], narrowUnder (20 + a) (64 + b) (1025 + k) f d = MoulinHelped.narrowChain f d :=
  MoulinMajority.narrowChain_same c a b k f
/-- The same in the model for adaptive corruption. -/
theorem Adaptive.narrowChain_same (c : Proof.Class) (a b k f : ℕ) :
    ∀ d ∈ [c.row.d1, c.row.d2], narrowUnder (20 + a) (64 + b) (1025 + k) f d = Adaptive.narrowChain f d :=
  MoulinMajority.narrowChain_same c a b k f
end MoulinHelped
