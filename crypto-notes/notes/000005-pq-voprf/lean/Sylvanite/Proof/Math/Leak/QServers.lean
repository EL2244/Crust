import Sylvanite.Spec.Math.Leak.QServers
import Sylvanite.Proof.Math.Leak.QClients
import Sylvanite.Spec.Leak.RedKey
import Sylvanite.Proof.Math.Quantum.QServers
/-!
Lemma for unforgeability against quantum adversaries that see the leakage: the typed parties with leakage are warm for
`heatT c`.
-/
open ENNReal
namespace Sylvanite.Final
open Bridge Scheme Model Suites Quantum
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Reg Bytes}

variable {c : (C.suite N).cl.Q → ℕ} {cc : ℕ} {L : N.Shows}

theorem warm_leak (hL : L.Ok) (hv : ∀ st K π, ((C.suite N).cl.verify st K π).Cost c cc)
    (hc : ∀ q, c q ≤ 4) (W Good) : (typed W (Leak.parties L W) Good).Warm (heatT c) (cc + 4) where
  le := heatT_le hc
  keyGen s := by
    dsimp only [typed]; split
    · exact .pure _ _
    refine Comp.Cost.liftR (.bind' (m := 0) (Leak.cost_keyGenLoad hL (a := 0) (fun _ => le_rfl)
      (heat_keyGen _)) (fun o => ?_) le_rfl)
    rcases o with ⟨l, _ | ⟨i, k⟩⟩
    exacts [.pure _ _, .query _ _ 0 fun _ => .pure _ _]
  upkeep _ := (Comp.Cost.liftR (Leak.cost_upkeep hL (w := heatZ c) (a := 0) (n := 0)
    (fun _ => le_rfl) heat_keyGen)).map _
  blindEval _ _ _ := Comp.Cost.liftR ((heat_evaluate hv ..).map _)
  verify _ _ _ _ := Comp.Cost.liftR (Leak.cost_verify W (a := 0) (fun _ _ => le_rfl) (heat_prf ..))

end Sylvanite.Final
