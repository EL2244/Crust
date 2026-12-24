import Sylvanite.Spec.Uc.Sylvanite
namespace Sylvanite.Final.Uc

/-- Strings that the suite never hashes: those without its tag word, except inputs of DeriveKey. -/
def outside {P : Params} (C : Consts P) (b : Bytes) : Prop := free C b ∧ ∀ m l, b ≠ deriveIn C m l

end Sylvanite.Final.Uc
