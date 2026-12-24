import Graupel.Moves.Quantum.Statement.Claim
/-! # Across resharing under adaptive corruption, with calls in superposition: the size of the bound

The figures for the evaluator's error, 2 ^ (-130.91), for the failure of ML-KEM-1024, 2 ^ (-174.8), and for its spread, 2 ^
(-256), are those of the classical witness on sizes (Moves/Witness/SizeSpec), with the same limits. All figures take the
advantages at 0, and the header of Statement/Claim gives the price of the terms on IND-CCA, which lead with a real KEM. At 2
^ 128 calls in superposition and 2 ^ 64 classical ones the three settings below give 2 ^ (-74.4), 2 ^ (-48.5) and 2 ^
(-53.8) at depth 2 ^ 40, and 2 ^ (-50.4), 2 ^ (-24.5) and 2 ^ (-29.8) at depth 2 ^ 64. For a chain of 2 ^ 22 resharings at T = 17, Theorem 3 of proofs/adaptive-quantum-graupel.md gives 2 ^
(-61.5) and 2 ^ (-37.5) at 2 ^ 128 calls, and 2 ^ (-123.1) and 2 ^ (-101.5) at 2 ^ 64 calls (Table 3 there). At 65 of 128 it gives 2 ^ (-61.4) and 2 ^ (-37.4)
at 2 ^ 128 calls (Table 4 there). These further figures are
computed, and no claim proves them. At the cap u = 2 ^ 32 the bound says nothing once depth times calls is 2 ^ 217, which
Spec proves. -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Sizes
open Classical Finset Real
open Graupel.Adaptive.After (Drift)

/-- The bound on the chance of finding the secret of a capsule, for s slots and with no advantage against IND-CCA. -/
def found (s : ℝ) (q d c : ℕ) : ℝ := let η : ℝ := 8 * (q + c) / 2 ^ 256; (s * (s - 1) / 2 ^ 256 + η) / (1 - η * (d + 1))
/-- The bound when no collision is found and all advantages are 0. -/
def size (L : Line) (n : L.Place → ℕ) (u : ℕ) (ε δ γ : ℝ) (q d h M : ℕ) : ℝ :=
  let c : ℝ := h + 2 ^ 24 * (M + 1); let f := found (slots n) q d (h + 2 ^ 10 * ∑ r, n r); let N : ℝ := 256 * ∑ r, n r
  bound (d * q + Adaptive.calls (q + h) M) ε 0 (∑ i, 4 * √(d * q * meets L u i / 2 ^ 256) + 4 * √(d * f))
    (3 * c * (∑ i, meets L u i) / 2 ^ 256 + 2 * f + 3 * (slots n * δ + N ^ 2 * γ) + slots n * N * γ) 0 0
/-- This size at the three figures, for the committees 0 to last with 128 members each, the cap k on the requests that name
each of them, the cap u for each party number, 2 ^ 64 calls in superposition in d layers, 2 ^ 64 classical oracle calls and M
other moves. -/
def even (t : ℕ → ℕ) (last k u d M : ℕ) : ℝ :=
  size ⟨last, t, fun _ => 128⟩ (fun _ => k) u (2 ^ (-130.91 : ℝ)) (2 ^ (-174.8 : ℝ)) (1 / 2 ^ 256) (2 ^ 64) d (2 ^ 64) M
/-- Take two committees and one move between them, which asks 256 machines once. With 2 ^ 64 moves in all, the bound lies
between 2 ^ (-114.6) and 2 ^ (-114.3) at depth 2 ^ 64, where the search for the secrets hk leads. At depth 2 ^ 40 it is at
most 2 ^ (-130.6). -/
def Once : Prop := ∀ t, (2 ^ (-114.6 : ℝ) ≤ even t 1 256 2 (2 ^ 64) (2 ^ 64) ∧ even t 1 256 2 (2 ^ 64) (2 ^ 64) ≤ 2 ^ (-114.3 : ℝ)) ∧
  even t 1 256 2 (2 ^ 40) (2 ^ 64) ≤ 2 ^ (-130.6 : ℝ)
/-- Take two committees with all caps at 2 ^ 32 requests, and 2 ^ 64 moves. The bound lies between 2 ^ (-88.5) and
2 ^ (-88.4) at depth 2 ^ 64, and between 2 ^ (-112.5) and 2 ^ (-112.4) at depth 2 ^ 40. The search for pair keys leads. -/
def Often : Prop := ∀ t,
  (2 ^ (-88.5 : ℝ) ≤ even t 1 (2 ^ 32) (2 ^ 32) (2 ^ 64) (2 ^ 64) ∧ even t 1 (2 ^ 32) (2 ^ 32) (2 ^ 64) (2 ^ 64) ≤ 2 ^ (-88.4 : ℝ)) ∧
  2 ^ (-112.5 : ℝ) ≤ even t 1 (2 ^ 32) (2 ^ 32) (2 ^ 40) (2 ^ 64) ∧ even t 1 (2 ^ 32) (2 ^ 32) (2 ^ 40) (2 ^ 64) ≤ 2 ^ (-112.4 : ℝ)
/-- Take a chain of 2 ^ 22 moves, where each move asks 256 machines once. The cap of each committee is 512, and each party
number gets two requests in each move. With 2 ^ 64 moves in all, the bound lies between 2 ^ (-93.8) and 2 ^ (-93.7) at depth
2 ^ 64, and between 2 ^ (-117.8) and 2 ^ (-117.7) at depth 2 ^ 40. The search for the secrets hk of all machines leads. -/
def Chain : Prop := ∀ t,
  (2 ^ (-93.8 : ℝ) ≤ even t (2 ^ 22) 512 (2 ^ 23) (2 ^ 64) (2 ^ 64) ∧ even t (2 ^ 22) 512 (2 ^ 23) (2 ^ 64) (2 ^ 64) ≤ 2 ^ (-93.7 : ℝ)) ∧
  2 ^ (-117.8 : ℝ) ≤ even t (2 ^ 22) 512 (2 ^ 23) (2 ^ 40) (2 ^ 64) ∧ even t (2 ^ 22) 512 (2 ^ 23) (2 ^ 40) (2 ^ 64) ≤ 2 ^ (-117.7 : ℝ)
/-- The limit of the claims is this size plus the chance of a collision, if the other advantages are 0. -/
def Reads : Prop := ∀ S (D : Drift S) table (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) B rel ε δ γ q d h M n u,
  let A := central F B.shadow
  (∀ back, advSlots σ n back F S B = 0) →
  table rel A + Adaptive.After.advGenerator rel D A + Adaptive.After.advLock rel D A = 0 → Adaptive.After.advForgery rel D A = 0 →
  limit F D table σ B rel ε δ γ q d h M n u = advCollision F B.shadow + size L n u ε δ γ q d h M
/-- The premise on the counts holds up to 2 ^ 64 layers, 2 ^ 188 oracle calls and caps on requests that sum to 2 ^ 170. -/
def Room : Prop := ∀ q d h k : ℕ, d ≤ 2 ^ 64 → q + h ≤ 2 ^ 188 → k ≤ 2 ^ 170 → 8 * (q + (h + 2 ^ 10 * k)) * (d + 1) < 2 ^ 256
/-- Control: whatever the other terms are, the bound says nothing once depth times calls in superposition is 2 ^ 245, and on
the chain above once it is 2 ^ 222. At depth 2 ^ 64 the premise on the counts allows both. -/
def Empty : Prop := ∀ S (D : Drift S) table (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) B rel ε δ γ q d h M n u,
  2 ^ 245 ≤ d * q ∨ 2 ^ 222 ≤ d * q ∧ 2 ^ 22 ≤ L.last ∧ 2 ^ 23 ≤ u → 1 ≤ limit F D table σ B rel ε δ γ q d h M n u
def Claims : Prop := Once ∧ Often ∧ Chain ∧ Reads ∧ Room ∧ Empty
end Graupel.Reshare.Moves.Steady.Sizes
