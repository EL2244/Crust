import MoulinUnaided.Proof.Active.InUseFigure
import MoulinUnaided.Active.Main
/-! # The theorems on encapsulations counted by use -/
namespace MoulinUnaided
open Common.Channels

theorem in_use_one_term : InUse.OneTerm := InUse.oneTerm
theorem in_use_from_one : InUse.FromOne := InUse.fromOne in_use_one_term
theorem in_use_counts : InUse.Counted := InUse.counted
theorem in_use_keys : InUse.Keys := InUse.keys_of many_keys
theorem in_use_priced : InUse.Priced := InUse.priced_of in_use_one_term in_use_keys
theorem in_use_unspent : InUse.Unspent := InUse.unspent
theorem in_use_at_one : InUse.AtOne := InUse.atOne
theorem in_use_solvers : InUse.Solvers := Active.solvers_in_use in_use_counts
theorem in_use_numbers : InUse.Figure :=
  Active.figure_in_use active_to_scheme active_counts (composes Moulin.IdealSigner.secure_classical) real_numbers in_use_priced
theorem in_use_sizes : InUse.Sizes := InUse.sizes
end MoulinUnaided
