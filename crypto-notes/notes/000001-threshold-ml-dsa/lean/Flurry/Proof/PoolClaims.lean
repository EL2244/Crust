import Flurry.Statement.Vectors
import Common.MLDSA
import Common.Prog
import Common.Basic
import Common.Oracle
/-! # The first and last worlds of the pool, and one turn of deferral

Starts and Ends name the first and the last world of the pool. Defers is one turn, at a Gaussian secret of any width. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
namespace Pool
variable {I : Type} (row : I → Row)
/-- Each call draws a nonce. The state holds the sum of each session's nonces so far. -/
def drawn (A : Mat) : (x : Call I) → (I → Pair) → PMF (x.Reply × (I → Pair))
  | .early i, s => (fun x => (image A x, update s i (s i + x))) <$> (row i).wide 1
  | .last i, s => (fun x => (x + s i, update s i 0)) <$> (row i).wide 1
/-- Each early call shows a uniform vector, and last draws the whole sum. The state counts the early calls. -/
def deferred : (x : Call I) → (I → ℕ) → PMF (x.Reply × (I → ℕ))
  | .early i, s => (·, update s i (s i + 1)) <$> unif _
  | .last i, s => (·, update s i 0) <$> (row i).wide (s i + 1)
def isEarly : Bytes ⊕ Call I → Bool | .inr (.early _) => true | _ => false
/-- Decision MLWE on a 6 by 5 matrix with discrete Gaussian secrets of widths a1 and a2. -/
def mlweW (a1 a2 : ℝ) := gap (fun A => image A <$> gauss₂ a1 a2) fun _ => unif (Vec 6 Fq)
/-- Each turn costs one sample of MLWE at half the least width of a nonce, and a factor for rounding. -/
def Defers : Prop := ∀ (I : Type) (row : I → Row) (a1 a2 : ℝ), 3 ≤ a1 → 3 ≤ a2 →
  (∀ i, 2 * a1 ≤ (row i).σ1 ∧ 2 * a2 ≤ (row i).σ2) → ∀ (D : Player I) (ν : ℕ),
  chance row ν D ≤ Real.exp (1 / 2 ^ 98) * (chance row (ν + 1) D + mlweW a1 a2 (solver row a1 a2 D ν))
def Starts : Prop := ∀ (I : Type) (row : I → Row) (D : Player I),
  chance row 0 D = Pr do let A ← sample (unif Mat); beside (drawn row A) (D A) 0
def Ends : Prop := ∀ (I : Type) (row : I → Row) (D : Player I) (V : ℕ), (∀ A, Law.Calls isEarly (D A) V) →
  chance row V D = Pr do let A ← sample (unif Mat); beside (deferred row) (D A) 0
end Pool
end Flurry
