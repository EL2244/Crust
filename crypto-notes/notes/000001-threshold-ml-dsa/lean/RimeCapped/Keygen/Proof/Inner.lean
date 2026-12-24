import RimeCapped.Keygen.Proof.DrawTop
import RimeCapped.Keygen.Proof.EndTop
import RimeCapped.Keygen.Proof.Idle
import RimeCapped.Keygen.Proof.Join
import RimeCapped.Keygen.Proof.KemShape
import RimeCapped.Keygen.Proof.KemTop
import RimeCapped.Keygen.Proof.LateLazy
import RimeCapped.Keygen.Proof.NameTop
import RimeCapped.Keygen.Proof.PairTop
import RimeCapped.Keygen.Proof.PrfTop
import RimeCapped.Keygen.Proof.RoleTop
import RimeCapped.Keygen.Proof.SeedTop
import RimeCapped.Keygen.Proof.ShellEufCount
import RimeCapped.Keygen.Proof.Spec
import RimeCapped.Keygen.Proof.TossTop
namespace RimeCapped.Keygen.Hops
theorem claims_of (tl : Tools) (h : Shell @Shell.toEuf) : Claims :=
  ⟨joins solvers tl (seeds tl) h (draws tl) (roles tl) (kems tl) (names tl) (pads tl) (lates tl) (randoms tl) (tosses tl)
    (opens tl) idles (ends tl) counts, grows solvers, Shape.profiled tl, Shell.eufShape, kemShape tl, prfShape tl⟩
end RimeCapped.Keygen.Hops
