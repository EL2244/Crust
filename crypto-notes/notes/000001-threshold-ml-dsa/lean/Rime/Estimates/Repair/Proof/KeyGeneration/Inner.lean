import Rime.Estimates.Repair.Proof.KeyGeneration.DrawTop
import Rime.Estimates.Repair.Proof.KeyGeneration.EndTop
import Rime.Estimates.Repair.Proof.KeyGeneration.Idle
import Rime.Estimates.Repair.Proof.KeyGeneration.Join
import Rime.Estimates.Repair.Proof.KeyGeneration.KemShape
import Rime.Estimates.Repair.Proof.KeyGeneration.KemTop
import Rime.Estimates.Repair.Proof.KeyGeneration.LateTop
import Rime.Estimates.Repair.Proof.KeyGeneration.NameTop
import Rime.Estimates.Repair.Proof.KeyGeneration.OpenTop
import Rime.Estimates.Repair.Proof.KeyGeneration.PairTop
import Rime.Estimates.Repair.Proof.KeyGeneration.PrfTop
import Rime.Estimates.Repair.Proof.KeyGeneration.RoleTop
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufCount
import Rime.Estimates.Repair.Proof.KeyGeneration.Spec
import Rime.Estimates.Repair.Proof.KeyGeneration.TossTop
import Rime.Estimates.Repair.Proof.ToolManyTop
namespace Rime.Estimates.Repair.Still.Keygen
theorem claims_of (tl : Tools) (h : Shell @Shell.toEuf) : Claims :=
  ⟨joins solvers tl h (draws tl) (roles tl) (kems tl) (names tl) (pads tl) (lates tl places) (randoms tl)
    (closes_of rfl (tosses tl) (opens tl) (ends tl)) idles counts, grows solvers, Shape.profiled tl, Shell.eufShape, kemShape tl, prfShape tl⟩
end Rime.Estimates.Repair.Still.Keygen
