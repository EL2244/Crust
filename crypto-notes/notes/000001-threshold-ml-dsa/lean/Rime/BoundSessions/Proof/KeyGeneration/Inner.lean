import Rime.BoundSessions.Proof.KeyGeneration.DrawTop
import Rime.BoundSessions.Proof.KeyGeneration.EndTop
import Rime.BoundSessions.Proof.KeyGeneration.Idle
import Rime.BoundSessions.Proof.KeyGeneration.Join
import Rime.BoundSessions.Proof.KeyGeneration.KemShape
import Rime.BoundSessions.Proof.KeyGeneration.KemTop
import Rime.BoundSessions.Proof.KeyGeneration.LateLazy
import Rime.BoundSessions.Proof.KeyGeneration.NameTop
import Rime.BoundSessions.Proof.KeyGeneration.PairTop
import Rime.BoundSessions.Proof.KeyGeneration.PrfTop
import Rime.BoundSessions.Proof.KeyGeneration.RoleTop
import Rime.BoundSessions.Proof.KeyGeneration.SeedTop
import Rime.BoundSessions.Proof.KeyGeneration.ShellEufCount
import Rime.BoundSessions.Proof.KeyGeneration.Spec
import Rime.BoundSessions.Proof.KeyGeneration.TossTop
namespace Rime.BoundSessions.Keygen
theorem claims_of (tl : Tools) (h : Shell @Shell.toEuf) : Claims :=
  ⟨joins solvers tl (seeds tl) h (draws tl) (roles tl) (kems tl) (names tl) (pads tl) (lates tl) (randoms tl) (tosses tl)
    (opens tl) idles (ends tl) counts, grows solvers, Shape.profiled tl, Shell.eufShape, kemShape tl, prfShape tl⟩
end Rime.BoundSessions.Keygen
