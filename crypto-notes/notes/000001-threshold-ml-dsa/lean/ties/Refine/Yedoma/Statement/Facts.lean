import Refine.Yedoma.Statement.Request
/-! # The shape of what all know of an attempt -/
noncomputable section
namespace Refine.Yedoma

/-- The shape of a part by its number, and the values of h. -/
def partShape (part : ℕ) : Shape := shape (partKind part)
def Shape.rows (s : Shape) : ℕ := s.places / 2 ^ s.inner
/-- Indexes fit a byte, and the slots are slots of the engine. -/
def Facts.Fits (x : Facts) (p : Profile) : Prop :=
  x.index.length = 3 ∧ x.bits.length = 3 ∧ (∀ i ∈ x.index, i < 256) ∧ (∀ s ∈ x.bits, s < p.slots) ∧ x.long.1 < p.slots ∧ x.long.2 < p.slots

end Refine.Yedoma
