import Sylvanite.Spec.Math.Quantum.ThinMore
import Sylvanite.Spec.QuantumThin
import Sylvanite.Proof.Math.Quantum.AlgSparse
import Sylvanite.Proof.Math.Quantum.OmuExt
import Sylvanite.Proof.Math.Quantum.KeyGenEmb
/-! Intermediate programs: the thin extractor on typed oracles, and tables written in full. -/
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Quantum

namespace ProofSys
variable {St Ctx Wit : Type} {P : ProofSys St Ctx Wit} (E : P.Thin) {Y : Type} {RY : Y → Type}

variable {Q₂ : Type} {R₂ : Q₂ → Type}

/-- The extractor's answer to each call of a program that has proofs verified. -/
def Thin.step (ctx : St → Ctx) {M : Reg (P.Q ⊕ Q₂)} : ∀ x : Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y, Unit →
    TProg (SumR P.R R₂) M E.T E.D E.Tab Y RY (Option (SumR OpR (P.VR R₂ Y RY (Option Wit)) x × Unit))
  | .inl o, u => (fun r => some (r, u)) <$> TProg.call (.inl (.inl (.inl o)))
  | .inr (.inl (.inl q)), u => (fun r => some (r, u)) <$>
      TProg.reads (E.read (fun q => ask (R := SumR P.R R₂) (.inl q)) q)
  | .inr (.inl (.inr q)), u => (fun r => some (r, u)) <$>
      TProg.reads (liftR (ask (R := SumR P.R R₂) (.inr q)))
  | .inr (.inr (.inl v)), u => Option.map (·, u) <$>
      E.check (fun q => ask (R := SumR P.R R₂) (.inl q)) v.1 (ctx v.1) v.2
  | .inr (.inr (.inr y)), u => (fun r => some (r, u)) <$> TProg.call (.inr y)

end ProofSys

namespace Seeding
open Suite Bridge
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [Nonempty A] (β : Bridge Bq A Z.Q Z.R)
  (E : S.cl.Thin) {M : Reg Bq}

variable (Z) in
/-- The typed answers that the reduction has set: the key id's chain, the matrix and the key proof. -/
def setTab (k : S.Pub) (L : S.Logs) (d : Z.Sd × Z.Sd) : Log Z.Q Z.R :=
  [⟨.inr (.kid0 d.1 d.2), k.kid⟩, ⟨.inr (.kid2 k.π), d.2⟩, ⟨.inr (.kid1 k.pk), d.1⟩] ++
    ((G9.join (L.1, [], L.2.2)).filter fun e => wKid e.1 = 0).map fun e => ⟨.inl e.1, e.2⟩

end Seeding
end Sylvanite
