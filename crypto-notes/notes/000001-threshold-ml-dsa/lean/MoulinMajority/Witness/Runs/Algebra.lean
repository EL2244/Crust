import MoulinMajority.Proof.AlgShift
import MoulinMajority.Witness.Runs.KeyAlgFit3b
import MoulinMajority.Witness.Runs.ReqTop
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem key_req : ∃ (sg : ℕ → Moulin.Fp) (δ : Row → ℕ → Pair), (∀ n, sg n ≠ 0) ∧
    (∀ n, 30720 ≤ n → n < 36616 → sg n = sgTail n) ∧
    (∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support) ∧
    ∀ (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)), (∀ n < 36616, seen (Find.totals mk0 (own' mk0 T δ)) n = sg n) →
      KeyEarly T δ keyR N (fun _ => κ) → ∃ (g : Oracles) (wd : Party (trio 1) → Vals),
      (∀ rho c j k, g (Ora.a rho) c j k = 0) ∧ (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧
      ∀ j c1 c3, fit (trio 1).point mk0.parties mk0.f
        (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 1 j).2 = some c1 →
      fit (trio 1).point mk0.parties mk0.f
        (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 3 j).2 = some c3 →
      KeyReq g mk0 (D mk0 T δ keyR N) c1 c3
        (heardAt g mk0 univ (keepK T δ keyR N (fun _ => κ) wd) (keyQ mk0 (D mk0 T δ keyR N)) 0 j).1 :=
  key_req_zero

theorem key_alg : KeyAlg := by
  obtain ⟨sg, δ, hsg, hgate, hδ, hreq⟩ := key_req
  exact key_alg_req sg hsg hgate δ hδ hreq

theorem key_values' : ∃ g T δ r N κ wd M key, KeyEarly T δ r N κ ∧ KeyLate g T δ r N κ wd M key :=
  key_values_alg planned shifts key_alg

end MoulinMajority.Witness
