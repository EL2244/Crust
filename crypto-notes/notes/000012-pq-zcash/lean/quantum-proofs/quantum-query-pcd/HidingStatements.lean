import Hiding.Final
import Hiding.Declined
/-! Theorem 16.  Definitions used: Att, World, branch and Att.acc for the game; Zk for (H4) and the stages of a prover; Zk.real and
Zk.sim for the two worlds; Zk.Test, Test.Guards and Zk.declining for requests that may fail their test. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcdResults
open QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M : Type} [Fintype M]
/-- Theorem 16, with λ = l + height. A request counts 2ιq + m in n, and √(ιq) + √m in T_q. -/
theorem zero_knowledge (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (m0 : M) {n : ℕ} (hn : P.wsum + P.asks * S.w ≤ n)
    (room : n ≤ S.π.n0) (η0 : 0 ≤ η) (z0 : 0 ≤ ζ0) (z1 : 0 ≤ ζ1) (tested : P.Tested S.good fun _ _ => True) :
    |P.acc S.real True (S.start m0) - P.acc S.sim True (S.start m0)| ≤ P.asks * (ζ0 + ζ1 + (4 * (S.l + S.height : ℕ) + 4) * √(n * η)) +
      4 * (P.tsum + P.asks * (√(S.π.iota * S.q) + √m)) * √(P.asks * η) := S.zero_knowledge P m0 hn room η0 z0 z1 tested
/-- Theorem 16 for requests that are tested in one step and declined if the test fails. The steps count the tests. -/
theorem zero_knowledge_declined (t : S.Test) {r0 f0} (h0 : S.good r0 f0) (P : Att S.π some none (Option X × Θ) (Pf Y D Dig Non m) M)
    (guards : t.Guards P) (m0 : M) {n : ℕ} (hn : P.wsum + P.asks * S.w ≤ n) (room : n ≤ S.π.n0) (η0 : 0 ≤ η) (z0 : 0 ≤ ζ0) (z1 : 0 ≤ ζ1) :
    |P.acc (S.declining r0 f0 h0).real True (S.start m0) - P.acc (S.declining r0 f0 h0).sim True (S.start m0)| ≤
      P.asks * (ζ0 + ζ1 + (4 * (S.l + S.height : ℕ) + 4) * √(n * η)) + 4 * (P.tsum + P.asks * (√(S.π.iota * S.q) + √m)) * √(P.asks * η) :=
  zero_knowledge (S.declining r0 f0 h0) P m0 hn room η0 z0 z1 (guards.tested h0 _)
/-- A request that passes is answered as by S in both worlds. The answer to a declined one does not depend on its trace, and a
tested request counts the weight of its test. -/
theorem declined_form (t : S.Test) {r0 f0} (h0 : S.good r0 f0) (x : X) (θ θ' : Θ) (g g') (u : Zk.St C Cu Y M) (rq : M → X × Θ) (P) :
    let S' := S.declining r0 f0 h0
    (S'.real.pf (some x, θ) g = S.real.pf (x, θ) g ∧ S'.real.op (some x, θ) g u = S.real.op (x, θ) g u) ∧
    (S'.sim.pf (some x, θ) g' = S.sim.pf (x, θ) g' ∧ S'.sim.op (some x, θ) g' u = S.sim.op (x, θ) g' u) ∧
    (S'.real.pf (none, θ) g = S'.real.pf (none, θ') g ∧ S'.real.op (none, θ) g u = S'.real.op (none, θ') g u) ∧
    (t.ask rq P).wsum = t.k + P.wsum ∧ (t.ask rq P).tsum = √t.k + P.tsum ∧ (t.ask rq P).asks = P.asks + 1 :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
/-- The branches of the honest world are the runs of the prover under f, and return its proof. -/
theorem real_proof (r : X × Θ) (n a b v h f) :
    ((S.told r a v h (fun _ => True) f ∧ S.has (S.dat r (n, a, b, v, h)) v n (fun _ => True) f) ↔
      (v = yR S.L (S.prover r) n a b f ∧ h = fun t => S.tb (S.J r t (S.L.rho (yR S.L (S.prover r) n a b f)) a) f)) ∧
    (S.told r a v h (fun _ => True) f ∧ S.has (S.dat r (n, a, b, v, h)) v n (fun _ => True) f →
      S.real.pf r (n, a, b, v, h) = piR S.L (S.prover r) n a b f) :=
  ⟨S.real_iff r n a b v h f, S.real_proof r (n, a, b, v, h) f⟩
/-- In both worlds the two verdicts have probabilities that add up to 1. -/
theorem verdicts (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (m0 : M) :
    P.acc S.real True (S.start m0) + P.acc S.real False (S.start m0) = 1 ∧ P.acc S.sim True (S.start m0) + P.acc S.sim False (S.start m0) = 1 :=
  have : Nonempty (Pf Y D Dig Non m) := ⟨S.L.pf (fun _ => S.L.d0) S.L.n0 0⟩
  ⟨(P.acc_total S.good_real _).trans (S.start_nn m0), (P.acc_total S.good_sim _).trans (S.start_nn m0)⟩
/-- A request is tested if the step before it leads there only under oracles that make it good, or if it is good under all. -/
theorem tested_form {M' : Type} [Fintype M'] (O : (Φ →ₗ[K] Y) → Matrix M' M ℂ) (J T J' T' k rd iso wt) (rq : M' → X × Θ)
    (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) (M' × Pf Y D Dig Non m)) (G H) :
    let Q : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M' := .ask rq P
    (Q.Tested S.good H ↔ (∀ m f, H m f → S.good (rq m) f) ∧ P.Tested S.good fun _ _ => True) ∧
    ((Att.step O J T J' T' k rd iso wt Q).Tested S.good G ↔ Q.Tested S.good fun m' f => ∃ m, O f m' m ≠ 0) :=
  ⟨Iff.rfl, Iff.rfl⟩
/-- The simulator does not read the trace. -/
theorem sim_blind (x : X) (θ θ' : Θ) (g) (u : Zk.St C Cu Y M) :
    S.sim.pf (x, θ) g = S.sim.pf (x, θ') g ∧ S.sim.op (x, θ) g u = S.sim.op (x, θ') g u := ⟨rfl, rfl⟩
end QueryPcdResults
#print axioms QueryPcdResults.zero_knowledge
#print axioms QueryPcdResults.zero_knowledge_declined
#print axioms QueryPcdResults.declined_form
#print axioms QueryPcdResults.real_proof
#print axioms QueryPcdResults.verdicts
#print axioms QueryPcdResults.tested_form
#print axioms QueryPcdResults.sim_blind
