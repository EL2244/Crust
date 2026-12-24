import Graupel.Statement.Delivery.Attempt
/-! # Graupel: the bounds on delivery need no assumption on the generator

The proofs replace the residues of one block by uniform ones. The reduction below reads the residues of one block, and it reads the streams only through a test that it
applies apart from them. Each output and index of a block reads its own 384 values of the streams, through a matrix of 60
rows and 768 columns modulo 769 that the seed fills. So for such a program the residues are close to uniform with no
assumption. The claims say nothing on a program that reads the streams and the residues together. -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Common Graupel.Live

/-- The reduction asks for eight blocks, and draws the key, Γ, the matrix, the challenge with its rank, the signers'
noise and their pads, with nearly the distribution that they have in a run. It says whether the streams of the batch meet the test P, a challenge is good, the
rejection test accepts at attempt a, and the response in the clear meets the three tests. -/
def toGeneratorOn (P : Streams → Prop) (t : Task) (a : Attempt) : Prog Unit (fun _ : Unit => Streams × PlainBlock) Bool := do
  let blocks ← each 8 fun _ => call (R := fun _ : Unit => Streams × PlainBlock) ()
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let A ← sample (unif Mat)
  let pick ← sample challengeDraw
  let u ← sample (unif (Party → Use.Coins .wideNoise)); let u' ← sample (unif (Party → Use.Coins .narrowNoise))
  let v ← sample (unif (Party → Vec 6 Fq))
  let b := (blocks ⟨a.val / 7, by omega⟩).2; let y := sharesClear t.signers (nonce b a.position) u u'
  pure (decide ((∀ k : Fin 8, k.val ≤ t.extra.val → P (blocks k).1) ∧ ∃ jc ∈ pick,
    (let r := rejectionTest b a.position jc.2 s Γ; r.2 (rangeOf r.1)) ∧ (responseClear t.signers A s y v jc.1 jc.2).Fits))
/-- The advantage of the reduction to the generator. -/
def advGeneratorOn (P : Streams → Prop) (t : Task) (a : Attempt) : ℝ := advantage generator (toGeneratorOn P t a)
/-- For each test on the streams, whatever time it takes. -/
def OneBlock : Prop := ∀ P t a, advGeneratorOn P t a ≤ 2 ^ (-3100 : ℝ)
/-- The same for a reduction that first draws a value, and lets it choose the test. -/
def OneBlockDrawn : Prop := ∀ (X : Type) (ρ : PMF X) (Q : X → Streams → Prop) t a,
  advantage generator (sample ρ >>= fun x => toGeneratorOn (Q x) t a) ≤ 2 ^ (-3100 : ℝ)
end Graupel.Luck
