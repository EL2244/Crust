import Graupel.Proof.Delivery.Plan
open Common
/-! # Graupel: the generator's ideal game, in parts

In the ideal game the generator's blocks come from uniform residues. The chance that the reduction to the generator
says yes splits into the chance that the blocks of the batch pass, which reads the streams alone, and the chance that one
more block, drawn with the key, Γ, the matrix, the challenge, the noise and the pads, is good. The second chance is at
least 0.4 times the chance of a good challenge, less the tails of z and of the second part in the clear, and less the
chance of a heavy hint. -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live

/-- The outputs of the step maps on residues. -/
def plainBlock (φ : Residues) : PlainBlock := fun j t π => stepMaps π (φ j t π)
/-- One draw of the second part. -/
structure Draw where
  (φ : Residues) (s : Pair) (Γ : Gamma) (A : Mat) (pick : Option (Fin 16 × Challenge))
  (u : Party → Use.Coins .wideNoise) (u' : Party → Use.Coins .narrowNoise) (P : Party → Vec 6 Fq)
/-- The law of the draw, as the reduction draws it, with uniform residues. -/
def drawLaw : PMF Draw := do
  let φ ← unif Residues; let s ← testedKey; let Γ ← roundedGamma (gammaCentre s); let A ← unif Mat
  let pick ← challengeDraw; let u ← unif (Party → Use.Coins .wideNoise); let u' ← unif (Party → Use.Coins .narrowNoise)
  let P ← unif (Party → Vec 6 Fq)
  pure ⟨φ, s, Γ, A, pick, u, u', P⟩
/-- The response of the draw, for the challenge of rank j. -/
def Draw.response (S : Finset Party) (k : Fin 7) (d : Draw) (j : Fin 16) (c : Challenge) : Response :=
  responseClear S d.A d.s (sharesClear S (nonce (plainBlock d.φ) k) d.u d.u') d.P j c
/-- The test accepts at position k with the challenge c. -/
def Draw.Accepted (k : Fin 7) (d : Draw) (c : Challenge) : Prop :=
  let r := rejectionTest (plainBlock d.φ) k c d.s d.Γ; r.2 (rangeOf r.1)
/-- A challenge is good, the test accepts at position k, and the response meets the tests of FIPS 204. -/
def Good (S : Finset Party) (k : Fin 7) (d : Draw) : Prop := ∃ jc ∈ d.pick, d.Accepted k jc.2 ∧ (d.response S k jc.1 jc.2).Fits
/-- The chance of an event under a law, as a real number. -/
def chance {α : Type} (p : PMF α) (P : α → Prop) : ℝ := (p.toOuterMeasure {x | P x}).toReal

/-! ## z and the second part in the clear -/
/-- The first part of z in the clear: the scaled nonce with the signers' noise, before rounding. -/
def zClear (S : Finset Party) (x : Pair) (u : Party → Use.Coins .wideNoise) (i : Fin (5 * 256)) : ℝ :=
  (scaledNonce x).1 i + ∑ j ∈ S, (Noise.wide.value (u j i) : ℝ) / 2 ^ Noise.wide.bits
/-- The second part y2 + c s2 - c t0 in the clear, for the key s and t = A s1 + s2. -/
def narrowClear (S : Finset Party) (x : Pair) (u : Party → Use.Coins .narrowNoise) (c : Challenge) (s : Pair)
    (t : Vec 6 Fq) (i : Fin (6 * 256)) : ℝ :=
  (scaledNonce x).2 i + ∑ j ∈ S, (Noise.narrow.value (u j i) : ℝ) / 2 ^ Noise.narrow.bits +
    (centred (scale c (modq s.2) - scale c (t - fun k => ((high t k).val * 2 ^ 13 : Fq))) i : ℝ)
/-- The room for these values in the clear: the bounds of FIPS 204 less the challenge times the key (at most 196), the
offset and the rounding of 128 shares, with some room to spare. -/
def zRoom : ℝ := 523250
def narrowRoom : ℝ := 227900

/-! ## The parts -/
/-- The blocks of the batch pass independently, each with chance at least p, and the second part is independent of them. -/
def Splits : Prop := ∀ (E : Evaluator) (t : Task) p a, t.Has a → Streamed E p →
  p ^ (t.extra.val + 1) * chance drawLaw (Good t.signers a.position) ≤ genIdeal E t a
/-- Within their room in the clear, z and the second part meet their tests after rounding. -/
def Rounds : Prop := ∀ (S : Finset Party) k (d : Draw) (jc : Fin 16 × Challenge), S.Nonempty → #S ≤ 128 → d.s ∈ testedKey.support →
  GoodChallenge jc.2 →
  (∀ i, |zClear S (nonce (plainBlock d.φ) k) d.u i| ≤ zRoom) →
  (∀ i, |narrowClear S (nonce (plainBlock d.φ) k) d.u' jc.2 d.s (_root_.Common.image d.A d.s) i| ≤ narrowRoom) →
  size (centred (d.response S k jc.1 jc.2).z) < 524288 - 196 ∧ size (centred (d.response S k jc.1 jc.2).narrow) ≤ 228000
/-- The tail of z in the clear, over uniform residues and the signers' noise, for at most n signers. -/
def ZTail (n : ℕ) (δ : ℝ) : Prop := ∀ (S : Finset Party) (k : Fin 7), #S ≤ n →
  chance (do let φ ← unif Residues; let u ← unif (Party → Use.Coins .wideNoise); pure (φ, u))
    (fun x => ∃ i, zRoom < |zClear S (nonce (plainBlock x.1) k) x.2 i|) ≤ δ
/-- The tail of the second part, over uniform residues, the challenge and the signers' noise, for each key that the
dealer can draw and each matrix. -/
def NarrowTail (n : ℕ) (δ : ℝ) : Prop := ∀ (S : Finset Party) (k : Fin 7) s A, #S ≤ n → s ∈ testedKey.support →
  chance (do let φ ← unif Residues; let c ← challengeDraw; let u ← unif (Party → Use.Coins .narrowNoise); pure (φ, c, u))
    (fun x => ∃ jc ∈ x.2.1, ∃ i, narrowRoom < |narrowClear S (nonce (plainBlock x.1) k) x.2.2 jc.2 s (_root_.Common.image A s) i|) ≤ δ
/-- The chance of a heavy hint under the law of the draw is heavy. -/
def Heavy : Prop := ∀ S k, chance drawLaw (fun d => ∃ jc ∈ d.pick, 55 < weight (d.response S k jc.1 jc.2).h) = heavy S k
end Graupel.Luck.Ideal
