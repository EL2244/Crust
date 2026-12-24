import Rime.Mldsa87.Proof.KeyGeneration.ShellAll
import Rime.Mldsa87.Proof.KeyGeneration.ShellRunTwoCase
import Rime.Mldsa87.Proof.KeyGeneration.ShellStarred
import Rime.Mldsa87.Proof.KeyGeneration.ShellThreeCase
namespace Rime.Mldsa87.Keygen
theorem shell (tl : Tools) : Shell Shell.toEuf :=
  Shell.shell_from tl (Shell.starred Shell.On.case_two Shell.Three.case_three Shell.Four.case_four)
end Rime.Mldsa87.Keygen
