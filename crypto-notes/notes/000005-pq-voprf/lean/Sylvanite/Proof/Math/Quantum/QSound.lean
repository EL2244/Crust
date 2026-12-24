import Sylvanite.Spec.Games
import Sylvanite.Proof.Math.Privacy.Defs
import Sylvanite.Spec.Final.Quantum
/-! Soundness of a proof system against quantum provers. -/
open ENNReal
namespace Sylvanite.ProofSys
open Quantum Final
variable {St Ctx Wit : Type} (P : ProofSys St Ctx Wit)

/-- A prover of `T` queries makes an accepted proof for a statement without a witness with
probability at most `ε T`. The context `ctx` is a fixed function of the statement. -/
def QSound (Rel : St → Ctx → Wit → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (ctx : St → Ctx) (M : Reg P.Q) (B : Prog P.R M P.Q P.R (St × P.Proof)) (T : ℕ),
    B.Cost (weight 1 fun _ => 1) T →
    Pr ((qrom P.R M).run (B >>= fun o => (o, ·) <$> Model.hon (P.verify o.1 (ctx o.1) o.2)))
      (fun o => o.2 = true ∧ ¬ ∃ w, Rel o.1.1 (ctx o.1.1) w) ≤ ε T

end Sylvanite.ProofSys
