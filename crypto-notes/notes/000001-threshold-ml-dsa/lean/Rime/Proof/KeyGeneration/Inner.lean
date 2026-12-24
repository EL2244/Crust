import Rime.Proof.KeyGeneration.DrawTop
import Rime.Proof.KeyGeneration.EndTop
import Rime.Proof.KeyGeneration.Idle
import Rime.Proof.KeyGeneration.Join
import Rime.Proof.KeyGeneration.KemShape
import Rime.Proof.KeyGeneration.KemTop
import Rime.Proof.KeyGeneration.LateLazy
import Rime.Proof.KeyGeneration.NameTop
import Rime.Proof.KeyGeneration.PairTop
import Rime.Proof.KeyGeneration.PrfTop
import Rime.Proof.KeyGeneration.RoleTop
import Rime.Proof.KeyGeneration.SeedTop
import Rime.Proof.KeyGeneration.ShellEufCount
import Rime.Proof.KeyGeneration.Spec
import Rime.Proof.KeyGeneration.TossTop
namespace Rime.Keygen
theorem claims_of (tl : Tools) (h : Shell @Shell.toEuf) : Claims :=
  ⟨joins solvers tl (seeds tl) h (draws tl) (roles tl) (kems tl) (names tl) (pads tl) (lates tl) (randoms tl) (tosses tl)
    (opens tl) idles (ends tl) counts, grows solvers, Shape.profiled tl, Shell.eufShape, kemShape tl, prfShape tl⟩
end Rime.Keygen
