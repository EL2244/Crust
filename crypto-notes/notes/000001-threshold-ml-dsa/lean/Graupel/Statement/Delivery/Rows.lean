import Graupel.Statement.Delivery.Attempt
/-! # Graupel: tests that read the table's rows, and the reductions on the table

An evaluator may read the table, which holds the generator's seed under encryption. Two reductions, to ring-LWE under
the opening key and to circular security, replace the rows by uniform ones, which do not depend on the seed. -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live

/-! ## Tests on the rows -/
/-- The rows under sk and the rows under ok, each as the halves c1 and c0. -/
abbrev TableRows := (rowsSk.R × rowsSk.R) × rowsOk.R × rowsOk.R
def rowsOf (T : Table) : TableRows := ((T.halvesSk, T.bodiesSk), T.halvesOk, T.bodiesOk)
/-- An experiment on the generator's seed, the signing key, Γ and the rows. -/
abbrev Trial := GeneratorSeed → Pair → Gamma → TableRows → PMF Bool
/-- Its chance on the dealer's draws. -/
def onDealt (φ : Trial) : ℝ := (keyGenDist.bind (fun κ => φ (seedOf κ.sk) κ.s κ.Γ (rowsOf κ.table)) true).toReal
/-- Its chance when the seed and the rows are uniform. -/
def onUniform (φ : Trial) : ℝ := ((do
  let s ← testedKey; let Γ ← roundedGamma (gammaCentre s); let K ← unif GeneratorSeed; let R ← unif TableRows
  φ K s Γ R : PMF Bool) true).toReal

/-! ## The reductions on the table -/
/-- The reduction to ring-LWE under the opening key draws sk and its rows, and adds the payloads to the samples, as
toOpening does. Then it runs the experiment. -/
def toOpeningOn (φ : Trial) : Prog Unit (fun _ : Unit => openingRows.R × openingRows.R) Bool := do
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let rows ← sample (rowsSk.samples true sk (payloadSk sk s Γ))
  let y ← call (R := fun _ : Unit => openingRows.R × openingRows.R) ()
  sample (φ (seedOf sk) s Γ
    (rows, arrangeOk y.1 + payloadOkMoved g, arrangeOk y.2 + (payloadOkKey sk s.1 + payloadOkLock g)))
/-- The reduction to circular security draws the part v of the seed values, adds the payloads that read no sk, and draws
uniform rows under ok, as toCircular does. Then it runs the experiment. -/
def toCircularOn (φ : Trial) : Prog Unit (fun _ : Unit => circularRows.R × circularRows.R) Bool := do
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let v ← sample seedRest
  let y ← call (R := fun _ : Unit => circularRows.R × circularRows.R) ()
  let rows ← sample (unif (rowsOk.R × rowsOk.R))
  sample (φ (seedOf (0, v)) s Γ ((y.1, y.2 + payloadSk (0, v) s Γ), rows))
/-- The sum of the two advantages. -/
def advTable (φ : Trial) : ℝ := advantage openingLwe (toOpeningOn φ) + advantage circular (toCircularOn φ)

/-! ## Two experiments -/
variable (Q : TableRows → Streams → Prop) (t : Task) (a : Attempt)
/-- All blocks of the batch meet Q, on uniform streams. -/
def batchTrial : Trial := fun _ _ _ R =>
  (unif (Fin 8 → Streams)).map fun α => decide (∀ k : Fin 8, k.val ≤ t.extra.val → Q R (α k))
/-- One attempt in the clear, on the generator's block: all blocks of the batch meet Q, a challenge is good, the
rejection test accepts at attempt a, and the response in the clear meets the three tests. -/
def attemptTrial : Trial := fun K s Γ R => do
  let A ← unif Mat; let α ← unif (Fin 8 → Streams)
  let u ← unif (Party → Use.Coins .wideNoise); let u' ← unif (Party → Use.Coins .narrowNoise)
  let v ← unif (Party → Vec 6 Fq); let pick ← challengeDraw
  let b := generate K (α ⟨a.val / 7, by omega⟩); let y := sharesClear t.signers (nonce b a.position) u u'
  pure (decide ((∀ k : Fin 8, k.val ≤ t.extra.val → Q R (α k)) ∧ ∃ jc ∈ pick,
    (let r := rejectionTest b a.position jc.2 s Γ; r.2 (rangeOf r.1)) ∧ (responseClear t.signers A s y v jc.1 jc.2).Fits))

/-! ## The hop -/
/-- The chances of an experiment on the dealer's draws, and on a uniform seed with uniform rows, differ by at most the two
advantages and 2 ^ (-124). -/
def TableHop : Prop := ∀ φ, |onDealt φ - onUniform φ| ≤ advTable φ + 2 ^ (-124 : ℝ)

/-! ## The evaluator's own test -/
/-- Whether a block passes depends on the rows and the streams alone. -/
def ReadsRows (E : Evaluator) : Prop := ∀ T T' α, rowsOf T = rowsOf T' → E.passes (E.eval T α) → E.passes (E.eval T' α)
/-- The evaluator's test, on a table with the rows R. -/
def ownTest (E : Evaluator) (R : TableRows) (α : Streams) : Prop := E.passes (E.eval
  { anyTable with halvesSk := R.1.1, bodiesSk := R.1.2, halvesOk := R.2.1, bodiesOk := R.2.2 } α)
/-- The chance, over the dealer's keys and uniform streams, that the evaluator passes all blocks of the batch. -/
def batchPasses (E : Evaluator) (t : Task) : ℝ := (keyGenDist.bind (fun κ => (unif (Fin 8 → Streams)).map fun α =>
  decide (∀ k : Fin 8, k.val ≤ t.extra.val → E.passes (E.eval κ.table (α k)))) true).toReal
end Graupel.Luck
