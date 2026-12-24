import RimeCapped.Keygen.Proof.ShellAll
import RimeCapped.Keygen.Proof.ShellRunTwoCase
import RimeCapped.Keygen.Proof.ShellStarred
import RimeCapped.Keygen.Proof.ShellThreeCase
namespace RimeCapped.Keygen.Hops
theorem shell (tl : Tools) : Shell Shell.toEuf :=
  Shell.shell_from tl (Shell.starred Shell.On.case_two Shell.Three.case_three Shell.Four.case_four)
end RimeCapped.Keygen.Hops
