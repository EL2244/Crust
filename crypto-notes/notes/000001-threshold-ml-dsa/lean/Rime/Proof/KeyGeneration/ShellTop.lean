import Rime.Proof.KeyGeneration.ShellAll
import Rime.Proof.KeyGeneration.ShellRunTwoCase
import Rime.Proof.KeyGeneration.ShellStarred
import Rime.Proof.KeyGeneration.ShellThreeCase
namespace Rime.Keygen
theorem shell (tl : Tools) : Shell Shell.toEuf :=
  Shell.shell_from tl (Shell.starred Shell.On.case_two Shell.Three.case_three Shell.Four.case_four)
end Rime.Keygen
