import RangeKeys.Statement.Few
import RangeKeys.Statement.Terms
/-! # The game with seeds and identity keys, for few sessions among many names

The bounds of `RangeKeys.Statement.Full` with `u`, the sessions that get requests, in place of `U`. They cover each event inside
`Ending.Broken`, a forged signature or a forged card. The quantum bound is `UnforgeableFew` at `Rules.quantum`, and its numbers
are stated for lists alone. -/
noncomputable section
namespace RangeKeys.Full
open Common ShortLived RangeKeys.Lists

/-- Under the rules on oracles. -/
def UnforgeableFew : Prop := ∀ (G : Setting) (X : Dealing G) E w, G.Fit E w → X.Fit → ∀ W eS μ, G.signer.Fit W eS μ →
  ∀ (𝒜 : Adversary G X) n m u (v : Rules) (Ev : Ending G → Prop), (∀ e, Ev e → e.Broken) → Asks 𝒜 n m →
  (∀ i, Names askedFull (𝒜 i) u) → v.Bounds Move.isHash 𝒜 → let c := G.extra w n m
  chance 𝒜 Ev ≤ liftFew v 0 0 (outer (toBase E 𝒜) m + liftFew v c (v.collide 2 c (1 / 2 ^ 512) + v.factor 1 c (2 ^ 512))
    (u * v.set 2 (4 * G.L + 8 * m + 4 + c) G.L (G.L * μ) + latticeFew E (toBase E 𝒜) u W eS))
/-- For classical adversaries with at most `k` calls of the three hashes. -/
def ClassicallyFew : Prop := ∀ (G : Setting) (X : Dealing G) E w, G.Fit E w → X.Fit → ∀ W eS μ, G.signer.Fit W eS μ →
  ∀ (𝒜 : Adversary G X) (k n m u : ℕ) (Ev : Ending G → Prop), (∀ e, Ev e → e.Broken) → Asks 𝒜 n m →
  (∀ i, Names askedFull (𝒜 i) u) → (∀ i, Law.Calls Move.isHash (𝒜 i) k) → let c : ℝ := 2 * k + G.extra w n m
  chance 𝒜 Ev ≤ outer (toBase E 𝒜) m + latticeFew E (toBase E 𝒜) u W eS + c ^ 2 / 2 ^ 512 + 2 * c / q ^ 17
    + u * G.L * (c + 4 * G.L + 8 * m + 4) * μ
/-- With numbers, on ideal channels, up to `2^40` sessions with requests and `2^130` calls in all, with the adversary's counted twice. -/
def AtRowsFew : Prop := ∀ (G : Setting) (X : Dealing G) E w, G.Fit E w → X.Fit → ∀ row, G.OnRow row →
  ∀ (𝒜 : Adversary G X) (k n m u : ℕ) (Ev : Ending G → Prop), (∀ e, Ev e → e.Broken) → Asks 𝒜 n m →
  (∀ i, Names askedFull (𝒜 i) u) → (∀ i, Law.Calls Move.isHash (𝒜 i) k) → u ≤ 2 ^ 40 → 2 * k + G.extra w n m ≤ 2 ^ 130 →
  chance 𝒜 Ev ≤ outer (toBase E 𝒜) m + 1.004 * stockFew E (toBase E 𝒜) u row.widths + 1 / 2 ^ 249
open Solver in
/-- Around a quantum adversary the solvers of MLWE and SelfTargetMSIS for each rank are quantum programs, as in `Solvers`, which
also covers the forger of an identity key and the solver of MSIS. The cut changes nothing. -/
def SolversFew : Prop := ∀ (G : Setting) (X : Dealing G) E w, G.Fit E w → ∀ (W : Widths) (m j : ℕ),
  (∀ (𝒜 : Adversary G X) n, Asks 𝒜 n m → ShortLived.cut m (toRank E (toBase E 𝒜) j) = toRank E (toBase E 𝒜) j) ∧
  SolvesAfter E X (fun _ : Bytes => true)
    (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey W (ShortLived.cut m (toRank E 𝒜 j)) i.1 i.2)
    (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G w + 2 * (G.L + 7 * m + 2)) 3 ∧
  SolvesAfter E X (fun _ : Bytes => true)
    (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis W (ShortLived.cut m (toRank E 𝒜 j)) i.1 i.2)
    (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G w + 2 * (G.L + 3 * m + 2)) 3
end RangeKeys.Full
