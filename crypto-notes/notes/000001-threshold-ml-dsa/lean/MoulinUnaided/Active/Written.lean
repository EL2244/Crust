import MoulinUnaided.Proof.Active.WrittenFigure
import MoulinUnaided.Active.InUse
/-! # The theorems on contexts in the shape of the specification -/
namespace MoulinUnaided
open Common.Channels

theorem written_by_use : Written.ByUse := Written.byUse many_keys
theorem written_counts : Written.Counted := Written.counted
theorem written_to_hash : Written.ToHash := Written.toHash
theorem written_tasks : Written.Tasks := Written.tasks written_counts
theorem written_priced : Written.Priced := Written.priced many_keys written_to_hash in_use_one_term
theorem written_numbered : Written.Numbered := Active.numbered
attribute [local irreducible] Active.game
theorem written_rises : Written.Rises := Active.rises engine_forgets
theorem written_solvers : Written.Solvers := Active.solvers_written written_counts
theorem written_numbers : Written.Figure := Active.figure_written active_to_scheme active_counts (composes Moulin.IdealSigner.secure_classical)
  real_numbers written_priced written_rises crossed_numbers
theorem written_sizes : Written.Sizes := Written.sizes
end MoulinUnaided
