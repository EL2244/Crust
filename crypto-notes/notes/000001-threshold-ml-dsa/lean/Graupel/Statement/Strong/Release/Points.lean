import Graupel.Statement.Strong.Release.Claim
/-! # Graupel: the strong form by points, counted at a true release

This is the notion of Theorem 1 in proofs/graupel-strong.md, for a dealer with direct draws, with v
and b read from ciphertexts and with a coarser bound. That theorem reads v and b in the clear at one ε, and ClearBounds has
a count in the clear at 2 ε.

The point of a valid signature is the string μ ‖ w₁ that verification hashes, and the picked point of an attempt is the
ranked point at which its least honest signer reads the commitment hash in step W2. The adversary lists signatures on one
message. It wins if the list holds a valid signature at a point that no released attempt on the message picked, or two
different valid signatures at one point. The list may hold invalid and repeated signatures, and the adversary need not say
which one wins. A release does not fix which signature comes out.

The bound is the advantage against MSIS plus the bound of the claim at a true release, at 11 more calls of the hash for
each listed signature, of which 4 check it once in the layer sifting. It has no term on two inputs of the hash of FIPS 204
with equal first 48 bytes. The term on collisions of the parties' own hash stays, as in the bound of Theorem 1. For lists of up
to 2 ^ 61 signatures the figures are those of the one-more bound in Claim (computed by code/calc/graupel/lean_bounds.py), so they are coarser than those of
Theorem 1. The notion of proofs/graupel-strong.md lists byte strings, and the game lists decoded triples, each of which has one string
(Fips204.Main.canonical). Seeded, in this folder, adds the key from a seed. Tamper.Strong.Claim has this form
after a tampered key generation. No claim derives the one-more form from this one. By reading, that step needs one more term,
since two batches with one name count as one released attempt and can pick two points.

The premises, the floor and the limits are those of Claim. The last parts of Costs, Named, Lifted and Few count the calls
of the reductions, and FromStandard has the bound with standard problems. The controls are in
Witness/Strong/Release/PointSpec. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Graupel.OneMore (packed advMsis)
namespace Release.Marks
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- Under a protected key, the list holds a valid signature at a point that no released attempt picked, or two different
valid signatures at one point. -/
def pointGoal (l : List Mark) : Goal (scheme F T N) Many := fun (h, msg, L) g => do
  let m ← L.mapM fun s => do
    let ok ← (scheme F T N).verify g.log.pub h.key msg s
    let r ← recompute (fun y => call (Oracle.H y)) h.key msg s
    pure (s, ok, r.1 ++ w1Encode r.2.1)
  let p ← picked F T N l g.log h msg
  pure ((model F T N).Protects g.log true h ∧
    ((∃ e ∈ m, e.2.1 ∧ e.2.2 ∉ p) ∨ ∃ e ∈ m, ∃ e' ∈ m, e.2.1 ∧ e'.2.1 ∧ e.1 ≠ e'.1 ∧ e.2.2 = e'.2.2))
/-- The chance of such a list. -/
def forgePoints := success F T N (pointGoal F T N)
end Release.Marks
open Release.Marks

/-- Against a classical adversary that lists at most n signatures. -/
def UnforgeableByPoints : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : ManyAdversary F T N) (qH M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
  let A₁ := sifted F T N n A; let A' := packed F T N n A₁
  forgePoints F T N C A ≤ advMsis F T N C n A₁ + bound (calls (qH + 11 * n) M) ε
    (Release.Marks.advPrf F T N C A' + advCollision F T N C A') (machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Release.Marks.advForgery F T N C A')
/-- The same in the quantum random oracle model. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableByPoints : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumManyAdversary F T N) (q d h M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  let A : ManyAdversary F T N := B.shadow; let A₁ := sifted F T N n A; let A' := packed F T N n A₁
  forgePoints F T N C A ≤ advMsis F T N C n A₁ + quantumBound (d * q + calls (q + (h + 11 * n)) M) ε
    (Release.Marks.advPrf F T N C A' + advCollision F T N C A') (machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Release.Marks.advForgery F T N C A')
end Graupel
