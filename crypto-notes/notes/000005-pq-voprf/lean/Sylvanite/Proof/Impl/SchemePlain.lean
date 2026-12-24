import Sylvanite.Proof.Impl.Scheme
/-! scheme.rs: names, lengths and the set `Plain`. -/
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]
namespace Sylvanite.Impl.Scheme

theorem plain_verified : PlainMethods ∧ Naming ∧ Plain := ⟨⟨rfl, rfl⟩, naming, plain_ok⟩

end Sylvanite.Impl.Scheme
