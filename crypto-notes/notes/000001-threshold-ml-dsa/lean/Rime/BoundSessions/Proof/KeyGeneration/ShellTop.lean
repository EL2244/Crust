import Rime.BoundSessions.Proof.KeyGeneration.ShellAll
import Rime.BoundSessions.Proof.KeyGeneration.ShellRunTwoCase
import Rime.BoundSessions.Proof.KeyGeneration.ShellStarred
import Rime.BoundSessions.Proof.KeyGeneration.ShellThreeCase
namespace Rime.BoundSessions.Keygen
theorem shell (tl : Tools) : Shell Shell.toEuf :=
  Shell.shell_from tl (Shell.starred Shell.On.case_two Shell.Three.case_three Shell.Four.case_four)
end Rime.BoundSessions.Keygen
