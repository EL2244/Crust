import Gyre.Async.Statement.Model.Lagrange

set_option linter.unusedSectionVars false

namespace Gyre.Async.Hiding

variable {K A ι V : Type} [CommRing K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]

theorem Positions.cons_node {C : List ℕ} {o : ℕ} (I : Nodes K) (hC : Positions I.N C) (ho : o ∉ C) (hoN : o ≤ I.N) :
    (o :: C).Nodup ∧ ∀ l ∈ o :: C, l ≤ I.N :=
  ⟨List.nodup_cons.2 ⟨ho, hC.nodup⟩, fun l hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    exacts [hoN, hC.le l hl]⟩

end Gyre.Async.Hiding
