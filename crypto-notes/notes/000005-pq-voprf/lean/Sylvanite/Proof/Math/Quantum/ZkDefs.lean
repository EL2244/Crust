import Sylvanite.Spec.Math.Quantum.ZkDefs
import Sylvanite.Proof.Math.Quantum.Defs
import Sylvanite.Spec.Games
import Sylvanite.Proof.Math.Privacy.Defs
/-! Zero knowledge against quantum adversaries, as a property of a proof system. -/
open ENNReal
namespace Sylvanite
open Quantum

namespace Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α : Type}

/-- Every input counts. -/
abbrev all : Q → Prop := fun _ => True

/-- From `L` and `ψ`, no event gains more than `ε`, either way. -/
def QClose (ε : ℝ≥0∞) (c c' : Game R M α) (L : Log Q R) (ψ : Vec (Bas R M)) : Prop :=
  ∀ g : α → ℝ≥0∞, (∀ a, g a ≤ 1) →
    cval c g L ψ ≤ cval c' g L ψ + ε * nsq ψ ∧ cval c' g L ψ ≤ cval c g L ψ + ε * nsq ψ

end Quantum

namespace ProofSys
variable {St Ctx Wit : Type} {P : ProofSys St Ctx Wit}

/-- The simulated proof for a witness of which only `z` is used. -/
noncomputable def Sim.play (X : P.Sim) (code : X.Code) (st : St) (ctx : Ctx) (w : Wit)
    (m : P.Mask) : Comp (AP P.R) APR (Option P.Proof) :=
  Comp.coin X.Dchal >>= fun ρ => code st ctx ρ (X.proj st ctx w m ρ)

/-- Zero knowledge given `z`, from any state with at most `T` known inputs and against any quantum
continuation of at most `T` calls, which does not measure the database. It hides the witness only
as far as `X.proj` does (a `proj` that returns the witness meets it trivially), so it is used with
the suite's `proj` and with `ViewHides` or `PkHides`. -/
structure Sim.QZK (X : P.Sim) (code : X.Code) (Hon : St → Ctx → Wit → Prop) (cp : ℕ)
    (δ : ℕ → ℝ≥0∞) : Prop where
  run : ∀ st ctx ρ z L, (code st ctx ρ z).run roP L = X.sim st ctx ρ z L
  cost : ∀ st ctx ρ z, (code st ctx ρ z).QBound cp
  close : ∀ st ctx w m, Hon st ctx w → ∀ (M : Reg P.Q) (T : ℕ) (L : P.L) (ψ : Vec (Bas P.R M)),
    Supp all T L ψ → ∀ (α : Type) (D : Option P.Proof → Game P.R M α),
    (∀ π, (D π).Cost (wq all) T) →
    QClose (δ T) (inGame (reads (P.prove st ctx w m)) >>= D)
      (inGame (X.play code st ctx w m) >>= D) L ψ

end ProofSys
end Sylvanite
