import Pingo.Statement.Engine
import Pingo.Statement.Stock
import Pingo.Statement.Numbers

/-! # Pingo: forgery against the protocol with its engine

The claims on forgery, for the scheme `whole`, in which the signers compute the coins themselves. Each joins `WithEngine` to a claim on
`scheme`: the forger runs inside `relay`, the counts are those of `Budget.relayed`, and the loss `Budget.engine` is added.

**Cost.** Beside the calls that the counts hold, the solvers read the bits of groups with a corrupt member: 13 bits for each set,
attempt and active signer of a pool, each time a signer starts on it. That is up to `2^{38.4}` bits for one start at 17 signers, as many
as the signer itself reads in each round. These reads call no oracle, and no count holds them. -/
noncomputable section
namespace Pingo
open Classical Finset
open Common Common.Threshold Coin
open Bound (Printed lines)

/-- **Forgery against the protocol with its engine reduces to key-only forgery.** -/
def WholeToKeyOnly : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t α α' : ℝ) (A : Adversary (whole κ) (Forgery (types Γ)))
  (N : Budget) (L : ℕ), Γ.Proper C h (given deal pass) → κ.Fit → (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Covers A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  ∀ x, JointTest.keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forger C h some (relay C A) N.relayed L) ≤ x →
  κ.forgery C A ≤ N.relayed.bound Γ.row R Z t α α' L x + N.engine κ C

/-- **Under a key of stock pieces it reduces to the two problems of ML-DSA-65.** -/
def WholeStock : Prop := ∀ (ρ : Row) (h : ρ.T < prime) (tw : Twists) (K : Pieces ρ.N) (C : Finset (Fin ρ.N)) (x : K.ι)
  (some : 0 < ρ.active) (R Z t α α' : ℝ) (N : Budget) (L : ℕ),
  ρ ∈ rows → #C ≤ ρ.f → tw.Fit → (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) → Disjoint (K.holders x) C →
  (K.deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h tw Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  let B := forger C (ownParts Γ C ()) some (relay C A) N.relayed L
  κ.forgery C A ≤ N.relayed.bound ρ R Z t α α' L (World.rom.mlwe65 (planting K C x (JointTest.accepting B)) +
    World.rom.stmsis65 (JointTest.solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B)) + N.engine κ C

/-- **The loss at the caps** of `Statement/Numbers` is at most `2^{-122}`. -/
def EngineAtCaps : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (N : Budget), κ.Fit → N.q + N.m ≤ 2 ^ 128 →
  N.n ≤ 17 * 2 ^ 62 → N.engine κ C ≤ 1 / 2 ^ 122

/-- **In numbers**, at any bound `y` on key-only forgery from `2⁻¹⁹²` on. The cap on calls of oracles holds `q + m`. -/
def WholeInNumbers : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t : ℝ) (A : Adversary (whole κ) (Forgery (types Γ)))
  (N : Budget) (x : Printed), (Γ.row, x) ∈ lines → Γ.Proper C h (given deal pass) → κ.Fit →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Covers A → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  ∀ y, JointTest.keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forger C h some (relay C A) N.relayed (2 ^ 18)) ≤ y →
  1 / 2 ^ 192 ≤ y →
  (N.relayed.OnLine (Γ.row, x) Z t → κ.forgery C A ≤ 2 ^ (-91.6 : ℝ) + 1 / 2 ^ 122 + 2 ^ (0.588 : ℝ) * R * y) ∧
  (N.relayed.Wide (Γ.row, x) Z t → κ.forgery C A ≤ 2 ^ (-90.8 : ℝ) + 1 / 2 ^ 122 + 2 ^ (0.688 : ℝ) * R * y)
/-- **The calls of FIPS 204's hash by the key-only forger `forger`**, whose tilted draw is one step, with a pick loop of `2¹⁸` rounds. At the caps
they pass the bound on the adversary's calls by at most `2^{96.1}`. `Statement/Solvers` has the other forgers and the solvers around them. -/
def SolverCalls : Prop := (∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
    (A : Adversary (whole κ) (Forgery (types Γ))) (N : Budget), Γ.row ∈ rows → N.Covers A → ∀ o key,
    Law.Calls (fun _ => true) (forger C h some (relay C A) N.relayed (2 ^ 18) o key)
      (N.relayed.calls + (64 * (2 ^ 18 + 1) + 2) * N.a)) ∧
  ∀ N : Budget, N.m ≤ 2 ^ 80 → N.w ≤ 2 ^ 77 → N.a ≤ 2 ^ 72 →
    14 * (N.relayed.calls + (64 * (2 ^ 18 + 1) + 2) * N.a) ≤ 14 * N.q + 15 * 2 ^ 96
end Pingo
