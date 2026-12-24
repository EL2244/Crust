import Refine.RimeOpen.Statement.Numbers
/-! # The bound with numbers reaches the code -/
namespace Rime.Tie.OpenTie.Code
theorem numbers_of (h : Carries) (o : Outer.Numbers) : Numbers := fun φ ℓ hℓ κ code hc U i k p cap win A qH N calls sends =>
  have c (least) := h φ ℓ hℓ κ code hc k least win A
  have b := o ℓ hℓ _ U i _ k p cap win (toModel A) qH (2 * N) ((c True).2.2.1 qH calls) ((c True).2.2.2 N sends)
  ⟨(c True).1.trans b.1, (c False).1.trans b.2⟩
end Rime.Tie.OpenTie.Code
