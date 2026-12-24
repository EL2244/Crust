import Gyre.Async.Statement.Model.Parameters

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable (c : Ctx K A P)

theorem com_inj (hG : c.Good) {x y : A × A} (hx : x.2 * x.2 = x.2) (hy : y.2 * y.2 = y.2)
    (h : c.com x = c.com y) : x = y := by
  simp only [Ctx.com, Prod.mk.injEq] at h
  have e := hG.binds x.2 y.2 hx hy h.1
  have e2 : x.1 = y.1 := by
    have := h.2
    rw [e] at this
    exact add_left_cancel this
  exact Prod.ext e2 e

end Output

end Gyre.Async
