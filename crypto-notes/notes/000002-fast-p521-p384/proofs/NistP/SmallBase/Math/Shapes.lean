import NistP.SmallBase.Math.Layouts
import NistP.Spec.P384
import NistP.Spec.P521
/-! # The conditions on shapes can be decided -/
namespace NistP.SmallBase

theorem Fits.of {C : Curve} {s : Shape} (h : 1 ≤ s.columns ∧ 2 ≤ s.teeth ∧ (1 ≤ s.count ∧ s.count ≤ s.teeth) ∧
    C.n < 2 ^ (s.columns * s.teeth) ∧ s.bound < C.n ∧ s.shift = 0) : Fits C s := ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, .inl h.2.2.2.2.2⟩, h.2.2.2.1, h.2.2.2.2.2⟩

instance (C : Curve) (s : Shape) : Decidable (Fits C s) :=
  decidable_of_iff _ ⟨Fits.of, fun h => ⟨h.columns, h.teeth, h.count, h.places, h.small, h.plain⟩⟩

instance (C : Curve) (s : Shape) : Decidable (Room C s) :=
  decidable_of_iff (1 ≤ s.columns ∧ 2 ≤ s.teeth ∧ (1 ≤ s.count ∧ s.count ≤ s.teeth) ∧ s.bound < C.n ∧ s.Shifted) ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

instance (C : Curve) (s : Shape) : Decidable (Topped C s) := by unfold Topped; infer_instance

end NistP.SmallBase
