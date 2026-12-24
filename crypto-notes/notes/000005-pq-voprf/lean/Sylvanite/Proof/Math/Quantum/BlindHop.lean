import Sylvanite.Proof.Math.Quantum.ViaCores
import Sylvanite.Proof.Math.Leak.HopRom
/-! The step from Blind's seeds to fresh tapes, for any parties, in the quantum model. -/
open ENNReal
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Quantum Seeding Bridge Privacy Function
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec} {Λ : Type}
  {Y : Parties C N Λ} (T : Y.OnTapes W) (Good : P.PkWit → Prop)

/-- The loss for the seeds of `qS` runs of Blind. -/
noncomputable def blindHopErr (C : Consts P) (N : Proofs P C.hashes) (qH qS : ℕ) : ℝ≥0∞ :=
  qS * (2 * (C.seeding N).qBlindErr (qH + (2 * P.blindTries + 1) * qS)
    (qH + (2 * P.blindTries + 1) * qS))

theorem blindHop_qrom (M : Reg (TQ C N)) : T.BlindHop Good (qrom (TR C N) M) (blindHopErr C N) :=
  fun _ lim _ _ _ _ b => by
    simp only [Scheme.withClients, Model.run_map']
    exact (clients_tapes W Good T.retaped lim b.hash b.start).map Prod.fst

end Sylvanite.Final
