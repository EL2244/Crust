import Quantum.Lift.Statement.Recipe
import Common.KeyOnly.Statement.Together
/-! # The recipe under a matrix that the seed fixes

`RecipeQuantum` compares the signer's key with a uniform matrix that is drawn apart from its seed. A key whose matrix is a fixed
function of the seed, as in the standard, lies within no useful factor of that distribution (`SeedFixes`). Here seed and matrix
have any joint distribution `seeds`. The solvers are the same circuits, and the two lattice terms are assumptions on that
distribution beside a random `H`, as in `Common.KeyOnly.AnyMatrix`. The share of bad keys is a premise on it too. The hash `H`
is the adversary's only oracle, so the adversary computes the matrix itself. The notions that count released signatures and the endings at a widened key have no such form here. -/
noncomputable section
namespace Quantum
open Classical Common Common.Ladder Common.KeyOnly Function
/-- The lattice terms for the key-only forger `B`, with seed and matrix drawn from `seeds`. -/
def latticeOn (seeds : PMF (Rho × Mat)) (χ : PMF Pair) (B : KeyOnly .rom) : ℝ :=
  (romOn seeds).mlwe χ (id (α := _ → _ → Prog Bytes (fun _ => Out) _) (toMlwe .rom true 55 B)) +
    (romOn seeds).stmsis65 (id (α := _ → _ → Prog Bytes (fun _ => Out) _) (toStmsis .rom true B))
/-- `RecipeQuantum` under such a key. -/
def RecipeOnSeeds : Prop := ∀ (F : Signer) (C : Caps) seeds (χ : PMF Pair) good (stages : List Stage) (κ y : ℝ)
  (A : Attacker Unit (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) (Bytes × Sig)) enc (q d h N w : ℕ),
  Light F w → Sends Sum.isLeft A.shadow N → A.Usual Sum.isLeft enc q d h → let B := toNma F (A.shadow ())
  SolversQuantum A (fun x => enc (.inl x)) q d (4 * w * N + h) (toNma F) ∧
  ((∀ s ∈ stages, s.Ok) → Close F C good (chain stages) → 0 ≤ κ → RatioLe (.ofReal κ) F.key (idealOn seeds χ) → 0 ≤ C.ε → 0 < y →
    κ * (latticeOn seeds χ B + (sharp q d h).collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512) ≤ y →
    let e : ℝ := (q + ((((C.m + 2) * w + 7) * (N + 2) : ℕ) + h)) * C.Q * C.ε
    √(Pr (game F C (A.shadow ()))) ≤ √(chain stages y + spoilt F good + e) + √e)
/-- If the seed fixes the matrix, the factor to a uniform matrix is at least the number of matrices. -/
def SeedFixes : Prop := ∀ (expandA : Rho → Mat) (key : PMF Key) (χ : PMF Pair) κ, (∀ k ∈ key.support, k.1.2 = expandA k.1.1) →
  RatioLe κ key (ideal χ) → Fintype.card Mat ≤ κ
end Quantum
