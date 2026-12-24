import Graupel.Statement.IdealKeygen.Seeds
import Graupel.Witness.CorrectSpec
import Graupel.Witness.Release.Spec
/-! # Graupel after the ideal key generation: the premise can be met, and the game can be played and won

An evaluator that runs the circuit meets the premise, and some law of seed values gives keys that pass the test on errors.
The forger with unbounded time of Witness.RunSpec wins after a choice and a change, and a release excuses its message.

The choice and the change are fixed ones, which read neither the view nor the halves c0. The control on a release uses
evaluators with fixed ciphertexts, which exist for either bit (Control.MetRelease). They are wrong on each key, so no claim
shows a release under the premise, and none gives a rate of release. No claim shows that an honest run gives a signature,
and no evaluator is written out as a program. No witness has builds that differ. No control covers the bound on the seed values, the bound 12,230 on Γ or a
forgery in a game without the test. -/
noncomputable section
namespace Graupel.IdealKeygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Player breaker stopped Honestly Constant)
open Graupel.Tamper (Change Near Short)
open Graupel.Tamper.Release (Opens)

/-! ## The premise -/
/-- An evaluator that runs the circuit, with builds that are alike, meets the premise at 2 ^ (-131). -/
def Circuit : Prop := ∀ E : Evaluator, E.RunsCircuit → E.Alike → Correct E (2 ^ (-131 : ℝ))
/-- Some evaluator runs the circuit, passes one block or more on each table, and meets the premise. -/
def Met : Prop := ∃ E : Evaluator, E.RunsCircuit ∧ E.Alike ∧ E.Passes ∧ Correct E (2 ^ (-131 : ℝ))
/-- Some such evaluator does not read the seed of the table. -/
def MetBlind : Prop := ∃ E : Evaluator, E.RunsCircuit ∧ E.Alike ∧ E.Passes ∧ Blind E ∧ Correct E (2 ^ (-131 : ℝ))
/-- Some evaluator passes every block and meets the premise. It is no program: it finds the keys of a table by search. -/
def EveryBlock : Prop := ∃ E : Evaluator, (∀ b, E.passes b) ∧ E.Alike ∧ Correct E (2 ^ (-990 : ℝ))
/-- The premise gives that of the claims after a tampered key generation. -/
def Wider : Prop := ∀ (E : Evaluator) ε, Correct E ε → Tamper.Correct E ε
/-- An evaluator that passes a block on each table misses the premise without the test, at each ε under 1. This is no control
on the game: it shows only that one table cannot be right for two names of Γ. -/
def Needed : Prop := ∀ E : Evaluator, E.Passes → ∀ ε < 1, ¬ keyGenDist.toOuterMeasure {κ | ∃ b Γ w,
  ∑ k, (Γ k - gammaCentre κ.s k) ^ 2 ≤ 12230 ^ 2 ∧ ¬ E.Right { κ with table := fill b κ.table, Γ, sk := (κ.sk.1, w) }} ≤ .ofReal ε
/-- For each coset of Γ there is a choice, and its keys fail the test on errors with chance at most 2 ^ (-993). -/
def Drawable : Prop := ∀ centre, ∃ c : Choice, c.centre = centre ∧
  ∀ κ, (c.draw κ).toOuterMeasure {κ' | ¬ Short κ'} ≤ .ofReal (2 ^ (-993 : ℝ))
/-- Each sampler of proofs/graupel-keygen.md, which takes a uniform seed and gives the rests, is a choice. -/
def Samplers : Prop := ∀ centre (rep : GeneratorSeed → Fin 3 → Parts), (∀ K, seedOf (0, rep K) = K) →
  ∀ rest : GeneratorSeed → PMF (Fin 3 → Parts), ∃ c : Choice, c.centre = centre ∧
    c.seeds = (unif GeneratorSeed).bind fun K => (rest K).map fun r b => rep K b + partsMul tp (r b)
/-- The abort of proofs/graupel-keygen.md: for each choice, seed values within 5,735 fail the test with chance at most 2 ^ (-993). -/
def Within : Prop := ∀ (c : Choice) κ,
  (c.draw κ).toOuterMeasure {κ' | (∀ b a k, |κ'.sk.2 b a k| ≤ 5735) ∧ ¬ Short κ'} ≤ .ofReal (2 ^ (-993 : ℝ))
/-- A move x of the centre and a later move m whose sum has norm at most 11,894 split into a coset and a move of the game. -/
def Fits : Prop := ∀ (x : Fin 128 → ℝ) (m : Gamma), ∑ k, (x k + m k) ^ 2 ≤ (11894 : ℝ) ^ 2 →
  ∃ (c : Coset) (n : Gamma) (d : Near), (∀ k, x k = c.1 k + n k) ∧ d.1 = n + m

/-! ## The game -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
/-- Makes the choice c and the change d, and then runs p. -/
def after (c : Choice) (d : Change) (p : Player F T N α) : Prog (Call F T N) (Reply F T N) α :=
  .ask (.inr c) fun _ => .ask (.inl (.inr d)) fun _ => p.via fun x => call (Sum.inl (Sum.inl x))
/-- The chance that the keys pass the test on errors after the choice c and the change d. -/
def passes (c : Choice) (d : Change) : ℝ := ((keyGenDist.bind c.draw).toOuterMeasure {κ | Short (d.moved κ)}).toReal
/-- At each count, the forger wins exactly if the keys pass the test, with four calls of the hash and two messages. -/
def Won : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) test c d msg, #C < T →
  let A : Adversary F T N := fun y => after F T N c d (breaker F T N y.1.pk msg)
  (∀ x, Law.Calls (isOracle F T N) (A x) 4 ∧ Law.Calls (!isOracle F T N ·) (A x) 2) ∧ forge F T N C test A = passes c d
/-- The same forger wins the game with random functions at least as often. -/
def RandomWon : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) c d msg, #C < T →
  passes c d ≤ (prf F false).chance fun _ => (toPrf F T N C).run (fun y => after F T N c d (breaker F T N y.1.pk msg)) ()
/-- For each coset, some choice lets each move of Γ within its bound pass the test outside a chance of 2 ^ (-993). In the proof
the change adds no error and moves no seed. The test reads no share, key of a pair or handle. -/
def Often : Prop := ∀ centre, ∃ c : Choice, c.centre = centre ∧ ∀ g : Near, ∃ d : Change, d.gamma = g ∧ 1 - 2 ^ (-993 : ℝ) ≤ passes c d
/-- All builds form (x, 0) for v and (y, 0) for 1 - b, and the coordinator reports v' on each attempt to all signers. If x does
not hold v' or y holds a bit that rejects, the forger's signature counts whenever the keys pass. Otherwise an attempt with
a good challenge is released, and the forger's chance is smaller. -/
def Excused : Prop := Honestly fun E F T N C t I msg => (∀ table streams, E.passes (E.eval table streams)) →
  ∀ x y, Constant E x y → ∀ (v' : Fin P4) c d,
  let chance := forge F T N C Opens fun i => after F T N c d do
    let _ ← stopped F T N (fun _ => v') i.1.pk t I msg t.signers; breaker F T N i.1.pk msg
  if Release.nearest P4 (coefficients x 0) = v' ∧ Release.nearest P (coefficients y 0) = 0 then 0 < passes c d → chance < passes c d
  else chance = passes c d
def Witnesses : Prop := Circuit ∧ Met ∧ MetBlind ∧ EveryBlock ∧ Wider ∧ Needed ∧ Drawable ∧ Samplers ∧ Within ∧ Fits ∧ Won ∧ RandomWon ∧ Often ∧ Excused
end Graupel.IdealKeygen.Control
