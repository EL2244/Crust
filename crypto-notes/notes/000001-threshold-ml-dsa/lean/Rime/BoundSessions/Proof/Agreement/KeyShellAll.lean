import Rime.BoundSessions.Proof.Agreement.KeyShellEufTop
import Rime.BoundSessions.Proof.Agreement.KeyShellJoin
import Rime.BoundSessions.Proof.Agreement.KeyShellJoinOpen
import Rime.BoundSessions.Proof.Agreement.KeyShellPlainLast
import Rime.BoundSessions.Proof.KeyGeneration.ShellAll
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.BoundSessions.Keygen.Shell (Pl Starred Steps all_steps keeps reads toEuf)
end Rime.BoundSessions.Agreement.Keygen.Shell
namespace Rime.BoundSessions.Agreement.Keygen.Shell
open Classical
theorem shell_from (tl : Tools) (s : Steps Starred) : Keygen.Shell toEuf :=
  shell_of (charges tl) strays (types_of keeps fines (opens keeps) (all_steps s) Pl.lasts)
end Rime.BoundSessions.Agreement.Keygen.Shell
