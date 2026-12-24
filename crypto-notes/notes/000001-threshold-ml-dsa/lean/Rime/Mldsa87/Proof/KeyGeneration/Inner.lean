import Rime.Mldsa87.Proof.KeyGeneration.DrawTop
import Rime.Mldsa87.Proof.KeyGeneration.EndTop
import Rime.Mldsa87.Proof.KeyGeneration.Idle
import Rime.Mldsa87.Proof.KeyGeneration.Join
import Rime.Mldsa87.Proof.KeyGeneration.KemShape
import Rime.Mldsa87.Proof.KeyGeneration.KemTop
import Rime.Mldsa87.Proof.KeyGeneration.LateLazy
import Rime.Mldsa87.Proof.KeyGeneration.NameTop
import Rime.Mldsa87.Proof.KeyGeneration.PairTop
import Rime.Mldsa87.Proof.KeyGeneration.PrfTop
import Rime.Mldsa87.Proof.KeyGeneration.RoleTop
import Rime.Mldsa87.Proof.KeyGeneration.SeedTop
import Rime.Mldsa87.Proof.KeyGeneration.ShellEufCount
import Rime.Mldsa87.Proof.KeyGeneration.Spec
import Rime.Mldsa87.Proof.KeyGeneration.TossTop
namespace Rime.Mldsa87.Keygen
theorem claims_of (tl : Tools) (h : Shell @Shell.toEuf) : Claims :=
  ⟨joins solvers tl (seeds tl) h (draws tl) (roles tl) (kems tl) (names tl) (pads tl) (lates tl) (randoms tl) (tosses tl)
    (opens tl) idles (ends tl) counts, grows solvers, Shape.profiled tl, Shell.eufShape, kemShape tl, prfShape tl⟩
end Rime.Mldsa87.Keygen
