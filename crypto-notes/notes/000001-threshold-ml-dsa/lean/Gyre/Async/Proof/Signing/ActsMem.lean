import Gyre.Async.Proof.Signing.Twin
set_option linter.unusedSectionVars false
namespace Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def alt (c d : Ctx K A P) : Ctx K A P :=
  { c with strm := d.strm, pad := d.pad, masked := d.masked, forms := d.forms, chkMasked := d.chkMasked
           chkForms := d.chkForms, mulMasked := d.mulMasked, mulForms := d.mulForms
           circ := { c.circ with forms := d.circ.forms, prods := d.circ.prods, result := d.circ.result } }
theorem Same.eq {c c' : Ctx K A P} (h : Same c c') : ∃ d, c' = alt c d := ⟨c', h⟩

namespace Move
variable (x : Proc P A)

variable (c d : Ctx K A P)
theorem position_live {s : Sid P A} {j : ℕ} {sh : Share A} (h : c.live x s = some (j, sh)) : position x s = j := by
  unfold Ctx.live at h
  split_ifs at h
  simp only [position, h, Option.map_some, Option.getD_some]
end Move

end Gyre.Async.Both
