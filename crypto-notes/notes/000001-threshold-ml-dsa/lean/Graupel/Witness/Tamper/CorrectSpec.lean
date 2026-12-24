import Graupel.Statement.Tamper.Game
import Graupel.Witness.Builds.RoundingSpec
/-! # Graupel after a tampered key generation: the premise on the evaluator can be met, and which changes pass the test

An evaluator that runs the circuit meets the wider premise at the same chance as the premise for the dealer's own keys,
and so do builds that form their products in another way. Some evaluator, which is no program, passes all blocks and meets
it. The dealer's keys pass the test, and so do changes that add errors to the rows and move the seed values and Γ.

As in Witness.CorrectSpec, no evaluator is written out as a program, and no claim says how often the blocks of the circuit
pass on a changed table. The claim NoModel says why the premise names the test, and it is no control on security. LongSpec
has a control on a value that is really added to a row. -/
noncomputable section
namespace Graupel.Tamper.Premise
open Common
open Graupel.Builds (EachRuns Multiplies rough)

/-! ## Evaluators -/
/-- An evaluator that runs the circuit, with builds that are alike, meets the premise at 2 ^ (-130.91). -/
def Circuit : Prop := ∀ E : Evaluator, E.RunsCircuit → E.Alike → Correct E (2 ^ (-130.91 : ℝ))
/-- Some evaluator runs the circuit, passes one block or more on each table, and meets the premise. -/
def Met : Prop := ∃ E : Evaluator, E.RunsCircuit ∧ E.Alike ∧ E.Passes ∧ Correct E (2 ^ (-130.91 : ℝ))
/-- Let each build run the circuit, with products within 2 ^ (-108) of the true ones after each change that passes, on all
keys but a set of chance δ. Then the evaluator meets the premise. Parties that take other digits and another rounding in
their products meet this with δ = 0. -/
def Builds : Prop := ∀ E : Evaluator, EachRuns E → (∀ δ, 0 ≤ δ → keyGenDist.toOuterMeasure
    {κ | ∃ d : Change, Short (d.moved κ) ∧ ¬ Multiplies E (2 ^ (-108 : ℝ)) (d.moved κ)} ≤ .ofReal δ →
    Correct E (2 ^ (-130.91 : ℝ) + δ)) ∧ ∀ D, Correct (rough E D) (2 ^ (-130.91 : ℝ))
/-- Some evaluator passes all blocks and meets the premise. In the proof it finds the secrets of the table by search. -/
def Every : Prop := ∃ E : Evaluator, (∀ b, E.passes b) ∧ E.Alike ∧ Correct E (2 ^ (-990 : ℝ))
/-- The premise gives that of the claims on a dealt key, up to the chance that the dealer's keys fail the test. -/
def Wider : Prop := ∀ (E : Evaluator) ε, 0 ≤ ε → Correct E ε → E.Correct (ε + 2 ^ (-993 : ℝ))
/-- With the test cut from the premise, no evaluator that passes a block on each table meets it at any ε under 1. The
change in the proof moves the name of Γ and no row, so it reaches no party. The claim shows only that one table cannot be
right for two names of Γ. -/
def NoModel : Prop := ∀ E : Evaluator, E.Passes → ∀ ε < 1,
  ¬ keyGenDist.toOuterMeasure {κ | ∃ d : Change, ¬ E.Right (d.moved κ)} ≤ .ofReal ε
def Evaluators : Prop := Circuit ∧ Met ∧ Builds ∧ Wider ∧ NoModel

/-! ## Changes that pass -/
/-- The dealer's own keys fail the test with chance at most 2 ^ (-993). -/
def Dealt : Prop := keyGenDist.toOuterMeasure {κ | ¬ Short κ} ≤ .ofReal (2 ^ (-993 : ℝ))
/-- The change adds to each row the payload of its moves and an error of norm at most 39,900 (0 on a seed row), and it moves each seed value
by norm at most 2,500,000. -/
def Mild (d : Change) : Prop := ShortRows _ (d.sk - payloadSk (0, d.seed) 0 d.gamma) 39900 ∧ (∀ b, NormLe 2500000 (d.seed b)) ∧
  ShortRows _ d.ok.1 39900 ∧ ShortBy ringElement d.ok.2.1 39900 ∧ (∀ j, ShortBy ringElement (d.ok.2.2.1 j) 39900) ∧
  ∀ r, ShortBy LockRing.element (d.ok.2.2.2 r) 39900
/-- All such changes pass the test, outside a set of keys of chance 2 ^ (-993). -/
def Adds : Prop := keyGenDist.toOuterMeasure {κ | ∃ d, Mild d ∧ ¬ Short (d.moved κ)} ≤ .ofReal (2 ^ (-993 : ℝ))
/-- A change that adds the payloads of its moves and no error passes on all keys that pass and whose moved seed values
are short. -/
def Moves : Prop := ∀ κ (d : Change), d.sk = payloadSk (0, d.seed) 0 d.gamma → d.ok = 0 → Short κ →
  (∀ b, NormLe 2665796 (κ.sk.2 b + d.seed b)) → Short (d.moved κ)
/-- m is the centred product of tp and the values x on the seed rows. This is the move of proofs/graupel.md. -/
def Centred (x : rowsSk.R) (m : Fin 3 → Parts) : Prop := ∀ (i : Fin rowsUnderSk.length) b, rowsUnderSk[i].kind = .seed b →
  RingSk.reduce _ Proof.Rows.tp * x i = RingSk.reduce _ (RingSk.element (m b)) ∧ ∀ a k, 2 * |m b a k| < rowsUnderSk[i].Q
/-- On keys that pass the test, the two rules for the seed pass the same changes. A seed row passes the written test, that of proofs/graupel.md, if tp times its phase has short
integer coefficients w. Each added value has a centred product. If the change passes the test of the game, the named move
is that product, and each seed row passes the written test. If the named move is that product and a seed row passes the
written test, then w is the moved seed value, and the row has no other error. -/
def SeedRule : Prop := (∀ x, ∃ m, Centred x m) ∧ ∀ κ (d : Change), Short κ → let κ' := d.moved κ
  let phase := κ'.table.bodiesSk + κ'.table.halvesSk * rowsSk.into κ'.sk
  let Written (i : Fin rowsUnderSk.length) (w : Parts) :=
    NormLe 2665796 w ∧ RingSk.reduce _ Proof.Rows.tp * phase i = RingSk.reduce _ (RingSk.element w)
  (Short κ' → Centred d.sk d.seed ∧ ∀ i b, rowsUnderSk[i].kind = .seed b → Written i (κ'.sk.2 b)) ∧
  (Centred d.sk d.seed → ∀ i b w, rowsUnderSk[i].kind = .seed b → Written i w → w = κ'.sk.2 b ∧ phase i = payloadSk κ'.sk κ'.s κ'.Γ i)
/-- The test needs no search. In each of the three rings, a value has short coefficients exactly if the centred
coefficients of any preimage are short. -/
def NoSearch : Prop := ∀ b,
  (∀ (M : ℕ) [NeZero M] v, (∃ w, NormLe b w ∧ RingSk.reduce M (RingSk.element v) = RingSk.reduce M (RingSk.element w)) ↔
    NormLe b fun a k => (v a k : ZMod M).valMinAbs) ∧
  (∀ v, ShortBy ringElement (ringElement v) b ↔ ∑ k, (v k : ZQ).valMinAbs ^ 2 ≤ b ^ 2) ∧
  ∀ v, ShortBy LockRing.element (LockRing.element v) b ↔ ∑ k, (v k : ZMod lockModulus).valMinAbs ^ 2 ≤ b ^ 2
def Changes : Prop := Dealt ∧ Adds ∧ Moves ∧ SeedRule ∧ NoSearch
end Graupel.Tamper.Premise
