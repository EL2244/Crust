import Graupel.Moves.Statement.Claim
/-! # Graupel under adaptive corruption across resharing: the size of the bound

The figure 2 ^ (-130.91) for the evaluator's error is that of the circuit's noise analysis. The figure 2 ^ (-174.8) for the
failure of ML-KEM-1024 is the heuristic mean of FIPS 203. The spread 2 ^ (-256) is the least that coins of 32 bytes allow, and
no claim shows it for ML-KEM-1024. The static witness on sizes (Witness.BoundSpec) shows that the bound rises with each
term, and gives its floor. -/
noncomputable section
namespace Graupel.Reshare.Moves.Sizes
open Classical Finset
open Graupel.Adaptive.After (Drift)

/-- The terms on failure and spread of the KEM, for this number of slots and at most N capsules in all. A slot is the place of
one capsule toward one member. -/
def rates (slots N : ℕ) (δ γ : ℝ) : ℝ := slots * (δ + N * γ) + N ^ 2 * γ
/-- These terms on a line, where at most n r requests name committee r. Each member of r has n r slots. -/
def onLine (L : Line) (n : L.Place → ℕ) : ℝ → ℝ → ℝ := rates (∑ s : Seat L with s.2.val < L.n s.1, n s.1) (256 * ∑ r, n r)
/-- These terms at the two figures, for the committees 0 to last with 128 members each, and the cap k on each of them. -/
def even (t : ℕ → ℕ) (last k : ℕ) : ℝ := onLine ⟨last, t, fun _ => 128⟩ (fun _ => k) (2 ^ (-174.8 : ℝ)) (1 / 2 ^ 256)
/-- The bound of the claims for qH oracle calls and M other moves, when all advantages are 0 and these terms sum to r. -/
def size (qH M : ℕ) (ε r : ℝ) : ℝ := bound (Adaptive.calls qH M) ε (r + 3 * Adaptive.calls qH M / 2 ^ 257) 0 0
/-- With no request to reshare and 2 ^ 64 other moves, the bound lies between 2 ^ (-125.2) and 2 ^ (-125.1) at 2 ^ 128 oracle
calls. At 2 ^ 84 oracle calls it is at most 2 ^ (-130.8), and 2 ^ (-129.8) for the count in the clear. -/
def Floor : Prop := let ε : ℝ := 2 ^ (-130.91 : ℝ)
  2 ^ (-125.2 : ℝ) ≤ size (2 ^ 128) (2 ^ 64) ε 0 ∧ size (2 ^ 128) (2 ^ 64) ε 0 ≤ 2 ^ (-125.1 : ℝ) ∧
  size (2 ^ 84) (2 ^ 64) ε 0 ≤ 2 ^ (-130.8 : ℝ) ∧ size (2 ^ 84) (2 ^ 64) (2 * ε) 0 ≤ 2 ^ (-129.8 : ℝ)
/-- Let each committee have 128 members and the cap of 2 ^ 32 requests. For two committees, the bound at 2 ^ 84 calls is at most
2 ^ (-130.7). For 32 committees, these terms cost at least 2 ^ (-130.8), and the bound is at most 2 ^ (-129.7). -/
def Failures : Prop := ∀ t, let ε : ℝ := 2 ^ (-130.91 : ℝ)
  size (2 ^ 84) (2 ^ 64) ε (even t 1 (2 ^ 32)) ≤ 2 ^ (-130.7 : ℝ) ∧ 2 ^ (-130.8 : ℝ) ≤ even t 31 (2 ^ 32) ∧
  size (2 ^ 84) (2 ^ 64) ε (even t 31 (2 ^ 32)) ≤ 2 ^ (-129.7 : ℝ)
/-- Take a chain of 2 ^ 22 moves between committees of 128, where each move asks 256 machines once. A committee is the target
of one move and the source of the next, so its cap is 512, and there are about 2 ^ 38 slots. These terms lie between
2 ^ (-136.8) and 2 ^ (-136.7), and the bound at 2 ^ 84 calls is at most 2 ^ (-130.8). The adversary must keep to this cap at
each committee in all runs. -/
def Chain : Prop := ∀ t, 2 ^ (-136.8 : ℝ) ≤ even t (2 ^ 22) 512 ∧ even t (2 ^ 22) 512 ≤ 2 ^ (-136.7 : ℝ) ∧
  size (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) (even t (2 ^ 22) 512) ≤ 2 ^ (-130.8 : ℝ)
/-- The limit of the claims is this size plus the chance of a collision, if the other advantages are 0. -/
def Reads : Prop := ∀ S (D : Drift S) table (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) A rel ε δ γ qH M n,
  let B := central F A
  (∀ s j, kem.cca ((toCca F s j).run (caller F S A)) = 0) →
  table rel B + Adaptive.After.advGenerator rel D B + Adaptive.After.advLock rel D B = 0 → Adaptive.After.advForgery rel D B = 0 →
  limit F A D table rel ε δ γ qH M n = advCollision F A + size qH M ε (onLine L n δ γ)
/-- Controls: the bound says nothing once the calls are enough to guess a key of the PRF, or once the spread is 2 ^ (-80) and the
caps on requests sum to 2 ^ 32. -/
def Empty : Prop := 1 ≤ size (2 ^ 255) 0 0 0 ∧ ∀ L n, ∑ r, n r = 2 ^ 32 → 1 ≤ size 0 0 0 (onLine L n 0 (1 / 2 ^ 80))
def Claims : Prop := Floor ∧ Failures ∧ Chain ∧ Reads ∧ Empty
end Graupel.Reshare.Moves.Sizes
