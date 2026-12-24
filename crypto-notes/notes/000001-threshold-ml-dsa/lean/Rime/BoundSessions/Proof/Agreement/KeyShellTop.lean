import Rime.BoundSessions.Proof.Agreement.KeyShellAll
import Rime.BoundSessions.Proof.KeyGeneration.ShellRunTwoCase
import Rime.BoundSessions.Proof.KeyGeneration.ShellStarred
import Rime.BoundSessions.Proof.KeyGeneration.ShellThreeCase
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Shell.Four.case_four Shell.On.case_two Shell.Three.case_three Shell.starred Shell.toEuf)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.BoundSessions.Keygen.Shell (Four.case_four On.case_two Three.case_three reads starred toEuf)
end Rime.BoundSessions.Agreement.Keygen.Shell
namespace Rime.BoundSessions.Agreement.Keygen.Shell.On
export Rime.BoundSessions.Keygen.Shell.On (case_two)
end Rime.BoundSessions.Agreement.Keygen.Shell.On
namespace Rime.BoundSessions.Agreement.Keygen
theorem shell (tl : Tools) : Shell Shell.toEuf :=
  Shell.shell_from tl (Shell.starred Shell.On.case_two Shell.Three.case_three Shell.Four.case_four)
end Rime.BoundSessions.Agreement.Keygen
