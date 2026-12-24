import Graupel.Moves.Quantum.Statement.Weak
/-! # Across resharing, by weak tests: the size of the bound

The figures for the evaluator's error, 2 ^ (-130.91), for the failure of ML-KEM-1024, 2 ^ (-174.8), and for its spread, 2 ^
(-256), and the three settings Once, Often and Chain are those of Witness/SizeSpec, with the same limits. The walk takes
steps of length ln 4, with 16 steps at depth 2 ^ 64 and 10 at depth 2 ^ 40. Each figure comes twice: with all advantages at
0, and with each IND-CCA advantage at 4 d q / 2 ^ 256, the price of a search for the coins. This price is the estimate of Table 4 in
proofs/adaptive-quantum-graupel.md, and no claim shows it for ML-KEM. It leaves out the solvers' own work, so the figures at this price
concern a form of the solvers that indexes its records (see Statement/Weak). All figures in the claims below are proved.

These further figures are computed, and no claim proves them. At that price, depth 2 ^ 64 and 2 ^ 64 calls, the bound of
Statement/Claim gives 2 ^ (-42), 2 ^ (-18) and 2 ^ (-20) in the three settings. At 2 ^ 128 calls the first two settings give
2 ^ (-35.0) and 2 ^ (-11.0) here at depth 2 ^ 64, and 2 ^ (-60.3) and 2 ^ (-36.2) at depth 2 ^ 40. At 2 ^ 96 calls the bound
here gives 2 ^ (-67.0), 2 ^ (-43.0) and 2 ^ (-45.0). For the chain at 2 ^ 128 calls Table 4 there gives 2 ^ (-15.5) at
depth 2 ^ 64 and 2 ^ (-40.8) at depth 2 ^ 40, on 2 ^ 37.6 slots where the chain here has 2 ^ 38. With all advantages at 0
and 2 ^ 128 calls the three settings give 2 ^ (-74.4), 2 ^ (-48.5) and 2 ^ (-53.8) at depth 2 ^ 40, and 2 ^ (-50.4), 2 ^
(-24.5) and 2 ^ (-29.8) at depth 2 ^ 64, as in Witness/SizeSpec. On the line of Wide the price gives 2 ^ (-54.0) at depth 2
^ 64 and 2 ^ 64 calls, and the bound says nothing there at 2 ^ 128 calls. -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak.Sizes
open Classical Finset Real
open Adaptive.Tables.Box (reach)
open Graupel.Adaptive.After (Drift)

/-- The bound when no collision is found and all advantages are 0 but those against ML-KEM, which a and a' bound. -/
def size (L : Line) (n : L.Place → ℕ) (u : ℕ) (s : ℝ) (J : ℕ) (a a' ε δ γ : ℝ) (q d h M : ℕ) : ℝ :=
  bound (d * q + Adaptive.calls (q + h) M) ε 0 (beside n u s J a a' q d h) (under n u a a' δ γ q d h M) 0 0
/-- This size at the three figures, for the committees 0 to last with 128 members each, the cap k on the requests that name
each of them, the cap u for each party number, J steps of length ln 4, q calls in superposition in d layers, h classical oracle
calls, 2 ^ 64 other moves, and the advantage p for each slot in each family. -/
def even (t : ℕ → ℕ) (last k u J q d h : ℕ) (p : ℝ) : ℝ := let n : Line.Place ⟨last, t, fun _ => 128⟩ → ℕ := fun _ => k
  size _ n u (log 4) J (slots n * p) (slots n * p) (2 ^ (-130.91 : ℝ)) (2 ^ (-174.8 : ℝ)) (1 / 2 ^ 256) q d h (2 ^ 64)
/-- The number z lies between 2 ^ x and 2 ^ y. -/
def Within (x z y : ℝ) : Prop := 2 ^ x ≤ z ∧ z ≤ 2 ^ y
/-- The price of a search for 32 bytes of coins. -/
def price (q d : ℕ) : ℝ := 4 * d * q / 2 ^ 256
/-- The figures of one setting at 2 ^ 64 calls in superposition and 2 ^ 64 classical calls. The size lies between 2 ^ (x - w) and
2 ^ x. The four values of x are those at depth 2 ^ 64 and at depth 2 ^ 40 with no advantage, and then at both depths with the price. -/
def Figures (last k u : ℕ) (w x₀ x₁ x₂ x₃ : ℝ) : Prop := ∀ t,
  Within (x₀ - w) (even t last k u 16 (2 ^ 64) (2 ^ 64) (2 ^ 64) 0) x₀ ∧ Within (x₁ - w) (even t last k u 10 (2 ^ 64) (2 ^ 40) (2 ^ 64) 0) x₁ ∧
  Within (x₂ - w) (even t last k u 16 (2 ^ 64) (2 ^ 64) (2 ^ 64) (price (2 ^ 64) (2 ^ 64))) x₂ ∧
  Within (x₃ - w) (even t last k u 10 (2 ^ 64) (2 ^ 40) (2 ^ 64) (price (2 ^ 64) (2 ^ 40))) x₃
/-- One walk costs the factor 21.58 on the root of the advantages at depth 2 ^ 64, and 13.87 at depth 2 ^ 40. A full test costs
2 ^ 32 and 2 ^ 20. The search term is at most 4 times the root of d W. -/
def Factor : Prop := ∀ X W : ℝ,
  (21.57 * √X ≤ reach (log 4) 16 (2 ^ 64) X W ∧ reach (log 4) 16 (2 ^ 64) X W ≤ 21.58 * √X + 2 ^ 34 * √W) ∧
  13.86 * √X ≤ reach (log 4) 10 (2 ^ 40) X W ∧ reach (log 4) 10 (2 ^ 40) X W ≤ 13.87 * √X + 2 ^ 22 * √W
/-- Two committees and one move between them, which asks 256 machines once. There are 2 ^ 16 slots. -/
def Once : Prop := Figures 1 256 2 0.2 (-114.3) (-130.6) (-99) (-124)
/-- Two committees with all caps at 2 ^ 32 requests. There are 2 ^ 40 slots. -/
def Often : Prop := Figures 1 (2 ^ 32) (2 ^ 32) 0.1 (-88.4) (-112.4) (-75) (-100.2)
/-- A chain of 2 ^ 22 moves, where each move asks 256 machines once. There are about 2 ^ 38 slots. At 2 ^ 128 calls in
superposition and with the price, the size is near 2 ^ (-13.0) at depth 2 ^ 64 and 2 ^ (-38.2) at depth 2 ^ 40. -/
def Chain : Prop := Figures (2 ^ 22) 512 (2 ^ 23) 0.2 (-93.7) (-117.7) (-77) (-102.2) ∧ ∀ t,
  Within (-13.1) (even t (2 ^ 22) 512 (2 ^ 23) 16 (2 ^ 128) (2 ^ 64) (2 ^ 64) (price (2 ^ 128) (2 ^ 64))) (-13) ∧
  Within (-38.3) (even t (2 ^ 22) 512 (2 ^ 23) 10 (2 ^ 128) (2 ^ 40) (2 ^ 64) (price (2 ^ 128) (2 ^ 40))) (-38.2)
/-- The same line with all caps at 2 ^ 32 requests, so with about 2 ^ 61 slots, and no advantage. The search for pair keys leads at
depth 2 ^ 64. At depth 2 ^ 40 it is of one size with the failures of ML-KEM. The term for equal secrets leads at neither depth. -/
def Wide : Prop := ∀ t, Within (-88.2) (even t (2 ^ 22) (2 ^ 32) (2 ^ 32) 16 (2 ^ 64) (2 ^ 64) (2 ^ 64) 0) (-88.1) ∧
  Within (-110.2) (even t (2 ^ 22) (2 ^ 32) (2 ^ 32) 10 (2 ^ 64) (2 ^ 40) (2 ^ 64) 0) (-110.1)
/-- Two committees, no request to reshare and 2 ^ 128 classical calls, at depth 2 ^ 64. Classical calls do not take the depth. -/
def Quiet : Prop := ∀ t, Within (-114.3) (even t 1 0 0 16 (2 ^ 64) (2 ^ 64) (2 ^ 128) 0) (-114.1)
/-- The limit of the claims is this size plus the chance of a collision, if the other advantages are 0. -/
def Reads : Prop := ∀ S (D : Drift S) table (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) B rel ε δ γ q d h M n u s J a a',
  let A := central F B.shadow
  table rel A + Adaptive.After.advGenerator rel D A + Adaptive.After.advLock rel D A = 0 → Adaptive.After.advForgery rel D A = 0 →
  limit F D table B rel ε (beside n u s J a a' q d h) (under n u a a' δ γ q d h M) q d h M =
    advCollision F B.shadow + size L n u s J a a' ε δ γ q d h M
/-- The premise on the counts holds if depth times calls is at most 2 ^ 252, with up to 2 ^ 254 classical calls and caps that sum
to 2 ^ 243. It also follows from the premise of Statement/Claim. -/
def Room : Prop := ∀ (L : Line) (n : L.Place → ℕ) (q d h : ℕ),
  (d * q ≤ 2 ^ 252 ∧ h ≤ 2 ^ 254 ∧ ∑ r, n r ≤ 2 ^ 243) ∨ 8 * (q + (h + 2 ^ 10 * ∑ r, n r)) * (d + 1) < 2 ^ 256 → 8 * d * q + strings n h < 2 ^ 256
/-- Control: whatever the other terms are, the bound says nothing once depth times calls in superposition is 2 ^ 245, on the chain
above once it is 2 ^ 222, and at the cap u = 2 ^ 32 once it is 2 ^ 217. It says nothing from 2 ^ 249 classical calls on. The premise on
the counts allows all four. -/
def Empty : Prop := ∀ S (D : Drift S) table (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) B rel ε δ γ q d h M
    (n : L.Place → ℕ) u s J a a', 0 < s →
  2 ^ 245 ≤ d * q ∨ (2 ^ 222 ≤ d * q ∧ 2 ^ 22 ≤ L.last ∧ 2 ^ 23 ≤ u) ∨ (2 ^ 217 ≤ d * q ∧ 2 ^ 32 ≤ u) ∨ 2 ^ 249 ≤ h →
  1 ≤ limit F D table B rel ε (beside n u s J a a' q d h) (under n u a a' δ γ q d h M) q d h M
/-- Control: with these walks the limit is at least 1,985 a at depth 2 ^ 64 and 848 a at depth 2 ^ 40. So the step costs at least
2 ^ 10.9 and 2 ^ 9.7 on each slot. Theorem 3 of proofs/adaptive-quantum-graupel.md has 2 ^ 8.9 and 2 ^ 7.6, since it takes one walk (part 1 of Theorem K1 in
proofs/adaptive-quantum-kem.md) where this bound takes two. -/
def Costly : Prop := ∀ S (D : Drift S) table (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) B rel ε δ γ q h M
    (n : L.Place → ℕ) u a a', 0 ≤ ε → 0 ≤ δ → 0 ≤ γ → 0 ≤ a →
  let l (J d : ℕ) := limit F D table B rel ε (beside n u (log 4) J a a' q d h) (under n u a a' δ γ q d h M) q d h M
  1985 * a ≤ l 16 (2 ^ 64) ∧ 848 * a ≤ l 10 (2 ^ 40)
def Claims : Prop := Factor ∧ Once ∧ Often ∧ Chain ∧ Wide ∧ Quiet ∧ Reads ∧ Room ∧ Empty ∧ Costly
end Graupel.Reshare.Moves.Steady.Weak.Sizes
