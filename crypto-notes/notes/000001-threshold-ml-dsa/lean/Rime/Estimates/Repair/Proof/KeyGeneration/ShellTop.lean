import Rime.Estimates.Repair.Proof.KeyGeneration.ShellAll
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunTwoCase
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellStarred
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellThreeCase
namespace Rime.Estimates.Repair.Still.Keygen
theorem shell (tl : Tools) : Shell Shell.toEuf :=
  Shell.shell_from tl (Shell.starred Shell.On.case_two Shell.Three.case_three Shell.Four.case_four)
end Rime.Estimates.Repair.Still.Keygen
