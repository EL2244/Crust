import Moulin.Proof.LockTop
/-! # The theorems on the locks of the three-round form and on conditional release with them -/
namespace Moulin

theorem locks_hide : Locks.Hides := Locks.hides
theorem locks_vanish : Locks.Vanishes := Locks.vanishes
theorem locks_one_opens : Locks.OneOpens := Locks.oneOpens
theorem locks_check : Locks.Check := Locks.check
theorem locks_sums : Locks.Sums := Locks.sums
theorem locks_release : Locks.Release := Locks.release
theorem locks_figure : Locks.Figure := Locks.figure

end Moulin
