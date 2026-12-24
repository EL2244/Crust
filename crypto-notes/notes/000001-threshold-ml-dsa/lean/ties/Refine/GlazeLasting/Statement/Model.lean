import Refine.GlazeLasting.Statement.ModelLane
import Refine.GlazeLasting.Statement.Store
import Glaze.Lasting.Statement.Sums
/-! # Keys, column tests and marks of the text are those of the model Glaze.Lasting

These claims are on single functions of the text. They take keys of the form digit × value - tag, which no claim gives toward a cheating grower, and they
do not show a test of a session to be an instance. No game or bound of the model reaches the code. -/
noncomputable section
namespace Refine.GlazeLasting.Model
open Classical Finset
open Common (Bytes)
open Trees (Prover Verifier Fresh)
open _root_.Glaze.Lasting (passing State Test step)

/-- The verifier holds the trees of the prover, each without the leaf of its digit: its path lists the nodes beside the way to that leaf. -/
def Punctures (P : Prover) (V : Verifier) : Prop := V.names = P.names ∧ V.depth = P.depth ∧ ∀ c < 31, V.digits[c]! < 2 ^ P.depth ∧
  ∀ l < P.depth, ((V.paths.drop (32 * P.depth * c)).drop (32 * l)).take 32 =
    Trees.node P.names c ((P.roots.drop (32 * c)).take 32) (l + 1) (V.digits[c]! / 2 ^ (P.depth - (l + 1)) ^^^ 1)
/-- key = digit × value - tag, at each place and column. -/
def Keyed (V : Verifier) (F : Fresh) (K : List Cols) : Prop :=
  K.length = F.values.length ∧ ∀ p < K.length, K[p]! = V.digit * F.values[p]! - F.tags[p]!
/-- **Honest ends agree.** The sums over leaves meet the rule, and so do rows and covers with their differences. -/
def Keys : Prop := ∀ V : Verifier,
  (∀ P label n, Punctures P V → Keyed V (Trees.text.drawn P label n) (Trees.text.keyed V label n)) ∧ ∀ F K, Keyed V F K →
    (∀ first R, first + R.length ≤ K.length → Keyed V (F.putRows first R).1 (V.takeRows K first (F.putRows first R).2)) ∧
    ∀ place t, place < K.length → Keyed V (F.putCover place t).1 (V.takeCover K place (F.putCover place t).2)

/-- A digit of 11 bits as a residue. -/
def digit (x : Fin (2 ^ 11)) : ZQ := x.val
/-- **A passed test fixes the sum** (the model's claim at 12 points, 31 columns and 8 known ones). U and tag are the vectors and tags under the keys,
R the 23 handed values, w the weights and y the list under the sent hash. The test of the text passes just if each digit lies in the model's
set. If it passes and J holds the known columns, the sum of R is the weighted sum of fixed values, which are the true ones on true rows. -/
def Fixes : Prop := (∀ (V : Verifier) (Δ : Fin 31 → Fin (2 ^ 11)) (R U tag y : Cols), (∀ c, V.digit c = digit (Δ c)) →
    (V.expected R (V.digit * U - tag) = y ↔ ∀ c, Δ c ∈ passing digit (R c) (U c) (tag c) (y c))) ∧
  ∀ J : Finset (Fin 31), J.card ≤ 8 → ∃ (val : Cols → ℕ → ZQ) (cov : Cols → ZQ),
    (∀ U v, (∀ c ∉ J, U c = Code.atCols (Code.through 1 12 v) c) → ∀ p < 12, val U p = v.getD p 0) ∧
    (∀ U v, (∀ c ∉ J, U c = Code.extend v c) → cov U = Code.total v) ∧
    ∀ (V : Verifier) (Δ : Fin 31 → Fin (2 ^ 11)) (G : Fin 31 → Finset (Fin (2 ^ 11))) (w R : List ZQ) (U tag : List Cols) (U₀ tag₀ y : Cols),
      let sum := Code.dot (Code.encode w) U 0 + U₀; let tags := Code.dot (Code.encode w) tag 0 + tag₀
      (∀ c, V.digit c = digit (Δ c) ∧ Δ c ∈ G c) → V.expected (Code.extend R) (V.digit * sum - tags) = y →
      (∀ c, (G c ∩ passing digit (Code.extend R c) (sum c) (tags c) (y c)).card = 1 → c ∈ J) →
      Code.total R = ∑ r ∈ range ((w.length + 11) / 12), ∑ p ∈ range 12, w.getD (12 * r + p) 0 * val U[r]! p + cov U₀

/-- **Marks follow the model's step.** Let the marks of a load with no write owed be the marked provers of a state. A test on prover j is refused
just if j is marked, and else the marks after the verdict are those of the next state. -/
def Marking : Prop := ∀ (σ : List Bool → Test ℕ (Fin 31) (Fin (2 ^ 11))) Δ (s : State ℕ (Fin 31) (Fin (2 ^ 11))) (l : Loaded),
  let t := σ s.verdicts
  ¬ l.owed → t.pair < l.store.n → (∀ i, i ∈ s.marked ↔ l.marks.testBit i) →
  (l.admits l.load [t.pair] = if t.pair ∈ s.marked then .error .Marked else .ok ()) ∧ (t.pair ∉ s.marked →
    ∀ i, i ∈ (step σ Δ s).marked ↔ (l.mark [t.pair] [decide ¬ ∀ c, Δ t.pair c ∈ t.pass c]).2.marks.testBit i)

def Claim : Prop := Keys ∧ Fixes ∧ Marking ∧ Equation
end Refine.GlazeLasting.Model
