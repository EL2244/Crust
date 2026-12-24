import Sylvanite.Proof.Math.Quantum.ClientDefs
/-! The one-shot claim of the client cores, in any model. -/
open ENNReal
namespace Sylvanite.Final
open Suite Seeding Quantum
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- No program of `T` queries in `M` names an accepted key that is unfit for a tag and inputs,
except with probability `ε T`. -/
def ClaimIn (M : Model (TQ C N) (TR C N)) (Good : P.PkWit → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (B : M.Prog (Option (Claim (C.suite N)))) (T : ℕ), B.Cost (Sum.elim M.cost fun _ => 1) T →
    Pr (M.run (B >>= fun c =>
      Model.hon (liftR ((C.seeding N).lift (judge (S := C.suite N) Good c))))) (· = true) ≤ ε T

theorem ClaimCore.claimIn {Good ε} (h : ClaimCore C N Good ε) (M : Reg (TQ C N)) :
    ClaimIn (qrom (TR C N) M) Good ε := h M

end Sylvanite.Final
