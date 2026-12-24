import Sylvanite.Spec.Lemmas.Math.Quantum.LocalInst
import Sylvanite.Spec.Math.Protocol.Bytes.KidOmu
import Sylvanite.Spec.Math.Quantum.Seeds
/-!
Definitions for reading the two-level key id as the typed key id: the typed queries other than the key id, the table
of the two-level id of a key, and two uniform digests.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Seeding
open Sylvanite.Comp hiding pure
open Privacy Suite Quantum Final
variable {S : Suite} (Z : Seeding S) (Bq A : Type) {α : Type}

/-- The typed queries other than the key id. -/
def keyEmb : Emb S.R (Z.BR Bq A) where
  dec
    | .inr (.inl (.inl (.kid ..))) => none
    | .inr (.inl q) => some ⟨q, .refl _⟩
    | _ => none
  inj := by
    rintro (q | (q | q) | q) (q' | (q' | q') | q') a a' h h' e <;>
      (try cases q) <;> (try cases q') <;> cases h <;> cases h' <;> cases e <;> rfl

variable {Z Bq A}

/-- The entries of the two-level id of a key. -/
def kidTab (pk : PubKey S.H) (π : S.pk.Proof) (kid : S.H.Kid) (d : Z.Sd × Z.Sd) :
    Log (Bq ⊕ Z.Q) (Z.BR Bq A) :=
  [⟨.inr (.inr (.kid0 d.1 d.2)), kid⟩, ⟨.inr (.inr (.kid2 π)), d.2⟩, ⟨.inr (.inr (.kid1 pk)), d.1⟩]

/-- Two digests. -/
noncomputable abbrev twoSd (Z : Seeding S) : PMF (Z.Sd × Z.Sd) :=
  (PMF.uniformOfFintype Z.Sd).bind fun d => (PMF.uniformOfFintype Z.Sd).map (d, ·)

end Sylvanite.Seeding
