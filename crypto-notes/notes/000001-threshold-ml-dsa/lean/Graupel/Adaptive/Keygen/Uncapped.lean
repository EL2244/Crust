import Graupel.Adaptive.Keygen.Joined
import Graupel.Adaptive.Keygen.SessionsByRuns
import Graupel.Adaptive.Keygen.Proof.Whole.Uncapped
/-! # Many key generations on real messages with keys from a KEM, for each cap on sessions: the theorems -/
namespace Graupel.Adaptive.Keygen.Uncapped
theorem unforgeable : Uncapped.Holds Net.plain :=
  holds_of Joined.makes Joined.costs Joined.hides Joined.keyed_costs SessionsByRuns.unforgeable
theorem from_standard : Uncapped.FromStandard := fun x u =>
  ⟨fun y v => holds_of Joined.makes Joined.costs Joined.hides Joined.keyed_costs ((SessionsByRuns.from_standard x u).1 y v),
    fun p pre S a b => holds_of Joined.makes Joined.costs Joined.hides Joined.keyed_costs ((SessionsByRuns.from_standard x u).2 p pre S a b)⟩
end Graupel.Adaptive.Keygen.Uncapped
