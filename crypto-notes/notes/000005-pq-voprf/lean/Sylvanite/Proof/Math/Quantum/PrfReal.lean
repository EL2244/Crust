import Sylvanite.Spec.Math.Quantum.PrfReal
import Sylvanite.Proof.Math.Quantum.PrfDefs
/-! The law of game R1 against the real servers `realSrv`, run on a random function that extends a table. -/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type}

variable (sk : Fin u → S.ServerKey)

variable [DecidableEq QR] [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)]

/-- R1 from the table `L`. -/
noncomputable def realLaw {M : Reg (Q S QR)} {α : Type} (B : Adv S u RR M α)
    (L : Log (Q S QR) (R S RR)) : PMF α :=
  (((den (fun q => ask (R := SumR (R S RR) (PR S u)) (.inl q)) B).subst (realSrv sk)).run
    (ro (unif (R S RR))) L).map Prod.fst

end Sylvanite.Suite.QPrf
