import Sylvanite.Proof.Math.Quantum.PrfGuessPot
import Sylvanite.Proof.Math.Quantum.PrfExpAlg
/-! Bounds for every hash function carry over to the experiments as quantum programs. -/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)}
  [DecidableEq QR] [∀ q, Nonempty (RR q)] [∀ q, Fintype (RR q)] (K : Keys S u)

theorem pr_alg_le {c : EProg K RR M Bool} {b : ℝ≥0∞}
    (h : ∀ H, Ex (UF S) (fun F => c.winAt K H (coe' F)) ≤ b) (L) :
    Ex (UF S) (fun F => Exp.pr (c.alg K) (coe' F) L) ≤ b := by
  refine le_of_tendsto' (tendsto_ex (UF S) (fun D F => ex_le_of_le _ fun H _ => ?_)
    fun F => EProg.mean_winAt K c (coe' F) L) fun D => ?_
  · exact ((Eff.wp (Sub.sim (eK_sub K _ _) c []) (Eff.out fun _ => by split_ifs <;> simp)).le
      _).trans nsq_start.le
  · rw [Hidden.ex_comm]
    exact ex_le_of_le _ fun H _ => h _

end Sylvanite.Suite.QPrf
