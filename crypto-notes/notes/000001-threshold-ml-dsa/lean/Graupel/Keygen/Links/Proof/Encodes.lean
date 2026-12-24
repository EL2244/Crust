import Graupel.Keygen.Links.Statement.Encodes
/-! # The inputs of the hash are countable -/
namespace Graupel.Keygen.Links
open Common Function

deriving instance Countable for Part
theorem encodes : Encodes := fun Λ ⟨_, a⟩ ⟨_, b⟩ => by
  have := a.countable; have := b.countable
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat (Λ.Name ⊕ Digest × (Λ.Past ⊕ Part))
  exact ⟨fun x => List.replicate (n x) 0, fun x y e => hn (by simpa using congrArg List.length e)⟩
end Graupel.Keygen.Links
