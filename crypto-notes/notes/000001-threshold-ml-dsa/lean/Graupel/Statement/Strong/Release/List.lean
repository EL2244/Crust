import Graupel.Statement.Strong.Release.Claim
/-! # Graupel: the strong form for a list of signatures, counted at a true release

The adversary lists distinct valid signatures on one message, and it need not say which of them is new. It wins if one has
a hash that no released attempt on the message picked, if there are more than released attempts, or if two have one point
μ ‖ w₁. The bound is the one-more bound of Claim, with the same reductions. It has no term on two inputs of the hash of
FIPS 204 with equal first 48 bytes and no factor for the length of the list. The term on collisions of the parties' own
hash stays. With one signature this is the first goal of the strong game, so the term n ^ 2 / 2 ^ 387 there concerns the
second goal alone. The game holds the one-more game. ListForms in Witness/Strong/Release/PointSpec shows both facts. Two
signatures with one hash at two points win here only by one of the first two cases.

The list holds decoded triples, each of which has one string (Fips204.Main.canonical). All of them must be valid and
distinct. Points, in this folder, allows other entries at 4 more calls for each, and no claim adds that step here. The
premises, the floor and the limits are those of Claim, and the first parts of Costs, Named, Lifted and Few count the
calls of the reductions. InClear covers this goal too, and Seeded, in this folder, writes out its bounds in the clear and
with standard problems. For direct draws these follow by Carries and CarriesQuantum in Witness/Strong/Release/SeededSpec. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Graupel.OneMore (packed advMsis)
namespace Release.Marks
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
/-- Distinct valid signatures under a protected key that meet one of the three cases. -/
def listGoal (l : List Mark) : Goal (scheme F T N) Many := fun (h, msg, L) g => do
  let ok ← L.mapM ((scheme F T N).verify g.log.pub h.key msg)
  let z ← L.mapM fun s => (fun r => r.1 ++ w1Encode r.2.1) <$> recompute (fun y => call (Oracle.H y)) h.key msg s
  pure ((∀ v ∈ ok, v) ∧ L.Nodup ∧ (model F T N).Protects g.log true h ∧
    ((∃ s ∈ L, ¬ Excused F T N l g.log h msg s.ct) ∨ released F T N l g.log h msg < L.length ∨ ¬ z.Nodup))
/-- The chance of such a list. -/
def forgeList := success F T N (listGoal F T N)
end Release.Marks
open Release.Marks

/-- Against a classical adversary that lists at most n signatures. -/
def ListUnforgeableAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : ManyAdversary F T N) (qH M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
  let A' := packed F T N n A
  forgeList F T N C A ≤ advMsis F T N C n A + bound (calls (qH + 7 * n) M) ε
    (Release.Marks.advPrf F T N C A' + advCollision F T N C A') (machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Release.Marks.advForgery F T N C A')
/-- The same in the quantum random oracle model. The terms are those of the adversary's classical shadow. -/
def QuantumListUnforgeableAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumManyAdversary F T N) (q d h M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  let A : ManyAdversary F T N := B.shadow; let A' := packed F T N n A
  forgeList F T N C A ≤ advMsis F T N C n A + quantumBound (d * q + calls (q + (h + 7 * n)) M) ε
    (Release.Marks.advPrf F T N C A' + advCollision F T N C A') (machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Release.Marks.advForgery F T N C A')
end Graupel
