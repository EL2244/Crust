import Quantum.Proof.SearchTop
import Quantum.Proof.SquaredTop
import Quantum.Witness.HideRelay
import Quantum.Witness.HideControlsSearch
import Quantum.Witness.OpensCross
import Quantum.Witness.OpensGame
import Quantum.Witness.TellControls
import Quantum.Proof.OpensTop
/-! # Hide, Search, Squared, Opens and Tells for quantum adversaries, gathered -/
namespace Quantum
theorem hiding_rules : HideBy ∧ HideOn ∧ HidePlayer ∧ HideStems ∧ FlaggedHide ∧ SearchRule ∧ SquaredRule :=
  ⟨hideBy, hideOn, hidePlayer, hideStems, flaggedHide, searchRule, squaredRule⟩
theorem telling_rules : OpensRule ∧ TellsRule := ⟨opens_all.1, opens_all.2.1⟩
end Quantum
