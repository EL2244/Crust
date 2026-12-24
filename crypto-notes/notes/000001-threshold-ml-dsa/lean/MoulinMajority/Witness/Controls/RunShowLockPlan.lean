import MoulinMajority.Witness.Controls.RunShowWalkSkip
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

def skipRun (a : PrepRun G3) : PrepRun G3 := { a with wait := a.wait.map fun k r l => skipLock (k r l) }
def skipW (w : World G3) : World G3 := { w with runs := w.runs.map skipRun }
def FirstNoLock (p : PreCommit G3 (PrepResult G3)) : Prop := ∀ m k, p = .send m k → ¬ m.step matches .commit

end MoulinMajority.Ablation.Game
