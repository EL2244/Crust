import Sylvanite.Spec.Lemmas.Math.Protocol.KeyUnique
/-!
The hypothesis `KeyDetermined`: certified witnesses are good, and good witnesses of an honest public key decrypt to
the key of KeyGen.
-/
open Matrix
namespace Sylvanite
open _root_.Sylvanite.Neg
namespace Suite
variable {S : Suite} {Good : S.P.PkWit → Prop}

/-- Certified witnesses are good, and good witnesses of an honest key agree on the key. -/
structure KeyDetermined (S : Suite) (Good : S.P.PkWit → Prop) : Prop where
  cert : ∀ w, S.cert w → Good w
  unique : ∀ (c : S.P.KeyCoins) A w, c.K2 → w.Encrypts ⟨c.pub A, A⟩ → Good w → w.key = c.k

end Suite
end Sylvanite
