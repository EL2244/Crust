import Sylvanite.Spec.Math.Quantum.KeyGenEmb
import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Math.Quantum.OmuPlay
/-!
Adversaries given the public key of the seeded KeyGen with the two-level key id, and their translation to typed
queries.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Seeding
open Sylvanite.Comp hiding pure
open Privacy Suite Quantum Final
variable {S : Suite} {Z : Seeding S} {Bq A : Type} {α G : Type} {RG : G → Type} [DecidableEq (Bq ⊕ Z.Q)]
  [∀ q, Fintype (Z.BR Bq A q)] [∀ q, Nonempty (Z.BR Bq A q)] {M : Reg (Bq ⊕ Z.Q)}
variable (Z A M RG) in
/-- An adversary that is given the public key and calls the oracles `G`. -/
abbrev KAdv (α : Type) :=
  S.Pub → Comp ((Op (Z.BR Bq A) M ⊕ (Bq ⊕ Z.Q)) ⊕ G) (SumR (SumR OpR (Z.BR Bq A)) RG) α

variable (Z A) in
/-- The register over the typed queries. -/
noncomputable abbrev keyReg (M : Reg (Bq ⊕ Z.Q)) : Reg S.Q := (Z.keyEmb Bq A).keep.reg M

/-- The adversary on typed queries. It draws the two digests and keeps the other hashes in a
table that holds the key id. -/
noncomputable def KAdv.typed (B : Z.KAdv A RG M α) (k : S.Pub) :
    Comp ((Op S.R (Z.keyReg A M) ⊕ S.Q) ⊕ G) (SumR (SumR OpR S.R) RG) α :=
  coin Z.twoSd >>= fun d => (Z.keyEmb Bq A).keep.adv (B k) (kidTab k.pk k.π k.kid d)

end Sylvanite.Seeding
