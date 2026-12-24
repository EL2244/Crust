import Graupel.Keygen.Links.Statement.Tools
/-! # The inputs of the hash have an encoding in bytes -/
namespace Graupel.Keygen.Links
open Common Function

/-- If names and the earlier common parts have injective encodings in bytes, so have the inputs of the hash. This says that the
inputs are countable and names no code. -/
def Encodes : Prop := ∀ Λ : Tools, (∃ code : Λ.Name → Bytes, Injective code) → (∃ code : Λ.Past → Bytes, Injective code) →
  ∃ code : Λ.Name ⊕ Digest × (Λ.Past ⊕ Part) → Bytes, Injective code
end Graupel.Keygen.Links
