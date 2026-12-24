import Sylvanite.Spec.Final.Client
/-! The condition that the loads of a public key under one reference, in full or short form, give one client key. -/
namespace Sylvanite.Final.Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type}

/-- Under `H`, the loads of a public key that give one reference give one client key, from the full form or the short one. -/
def LoadsAlike (S : Scheme Q R Leak) (H : ∀ q, R q) : Prop :=
  ∀ pk r l ck, (l, some ck) ∈ ((S.validate pk r).eval H).support →
    (∀ r' l' ck', (l', some ck') ∈ ((S.validate pk r').eval H).support → S.cref ck' = S.cref ck → ck' = ck) ∧
    ∀ sh l' ck', some sh ∈ ((S.shorten pk).eval H).support →
      (l', some ck') ∈ ((S.stored sh (S.cref ck)).eval H).support → ck' = ck

end Sylvanite.Final.Scheme
