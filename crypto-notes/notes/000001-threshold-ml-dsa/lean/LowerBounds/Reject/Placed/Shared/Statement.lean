import LowerBounds.Reject.Placed.Statement
/-! # Rime's test at 3 of 5, where signers share pieces

With five parties of whom three sign, Rime's key is a sum of ten pieces, one for each pair of parties, held by the three
parties outside the pair. Each signer alone holds one piece, its key part in the model. Six more pieces are held by two
signers each and one by all three, and the holders split a piece evenly. So a signer's *share* is its key part, half of
each of four shared pieces and a third of the last one. Any two signers know all seven shared pieces, so these belong to
the public data.

The test runs on the whole share. A signer keeps its state with the ratio of the Gaussian weight of `y + c · share` to that of
`y`, over a constant `m` and cut at 1. The model shows `y + c u` for the key part `u`, which differs from `y + c · share` by a value
of the data.

* `TestInClass`: for any distribution of challenges that pass Rime's filter, the test is key-free with error `2^-64` under
  free inputs. It passes at least once in 11.7 attempts at the stock row, and once in 6.38 at the row with Gaussian pieces.
* `NoTestBelow`: at the same total widths, however they are split, no test with such a proof passes more often than once
  in 2.19 and 2.45 attempts. This is the bound for three signers of three, which asks nothing of the shared pieces.
* `KeyPartAlone`: the test on the key part alone lies in the class too, and passes once in 4.92 and 3.21 attempts. So the
  best test of the class lies between these pairs of figures. The step from there to 11.7 and 6.38 pays for a share whose
  mean squared length is `1 + 4/4 + 1/9 = 19/9` pieces, and for constants `m` that are set for smaller errors.

What lies outside, as in `LowerBounds.Reject.Placed`. The challenge is independent of the states and of the shared pieces,
while Rime picks one of eight by a rule that reads the commitment and the public key. Keys are not screened, the test
is exact, and the model has no verifier and shows no rejected attempt. Other sizes with `T < N` are not treated.

Both corrupt parties sign, which holds for 3 of the 10 pairs. The other pairs lack one shared piece, which Rime hides by the
test on the share and by masks, and the claims say nothing of them. The shared pieces are drawn honestly and the error is a
mean over them, while in Rime corrupt holders may supply them, subject to the check of the key. All eleven polynomials
of a response are shown exactly, while Rime shows the second block through an opened commitment. -/
noncomputable section
namespace LowerBounds.Reject.Placed.Shared
open MeasureTheory Real Common LowerBounds.Reject.Discrete
open scoped ENNReal

variable {C : Type}

/-- The seven pieces that two or three signers share. -/
abbrev Pieces := Fin 7 → Vec 11 256

/-- The shared pieces are independent, and each is drawn like a key part. -/
def piecesDist (keys : Fin 11 → PMF ℤ) : Measure Pieces :=
  Measure.pi fun _ => Measure.pi fun rk : Fin 11 × Fin 256 => (keys rk.1).toMeasure

/-- The part of shared piece `k` that signer `j` takes. Pieces `2 a` and `2 a + 1` are held by the two signers other than `a`, and
piece 6 by all three. -/
def part (j : Fin 3) (k : Fin 7) : ℝ := if k.val = 6 then 1 / 3 else if k.val / 2 = j.val then 0 else 1 / 2

/-- The share of signer `j` with key part `u`. -/
def share (j : Fin 3) (p : Pieces) (u : Vec 11 256) (i : Fin 11 × Fin 256) : ℝ := u i + ∑ k, part j k * p k i

/-- The Gaussian weight of a real vector, at width `s r` on polynomial `r`. -/
def weight (s : Fin 11 → ℝ) (x : Fin 11 × Fin 256 → ℝ) : ℝ := exp (-∑ i, x i ^ 2 / (2 * s i.1 ^ 2))

/-- The data are a value `c` that fixes the challenge and, independent of it, the shared pieces. -/
def Dealt (keys : Fin 11 → PMF ℤ) (M : Model 3 11 256 (C × Pieces)) : Prop :=
  (∃ χ : PMF C, ∀ c p, M.data (c, p) = χ c * piecesDist keys {p}) ∧ ∀ c p p', M.chal (c, p) = M.chal (c, p')

/-- Rime's test: all nonce pieces have the variances `32 V` and `V`, and signer `j` keeps its state `(u, y)` with chance
`min(1, w(y + c · share) / (m w(y)))`. The attempt passes if all keep theirs. -/
def SharedTest (V m : ℝ) (M : Model 3 11 256 (C × Pieces)) : Prop :=
  (∀ j, M.piece j = fun r => if r.val < 5 then √(32 * V) else √V) ∧
    ∀ d x, M.acc d x = ∏ j, min 1 (1 / m *
      (weight (M.piece j) (fun i => (x j).2 i + ∑ b, M.chal d i.2 b * share j d.2 (x j).1 (i.1, b)) /
        weight (M.piece j) fun i => (x j).2 i))

/-- At the row `(V, keys, m)` the test meets the premises of the bound and passes at least once in `n` attempts. The simulation in
the proof gives `y + c · share` the nonce's Gaussian weight, times `1/m` and the chance that the other signers keep theirs. -/
def InClass (V : ℝ) (keys : Fin 11 → PMF ℤ) (m n : ℝ) : Prop :=
  ∀ (C : Type) (M : Model 3 11 256 (C × Pieces)), Row V keys M → Filtered M → Dealt keys M → SharedTest V m M →
    M.TestOk ∧ M.PiecesOk ∧ M.KeyFree (1 / 2 ^ 64) ∧ ENNReal.ofReal (1 / n) ≤ M.passHonest

/-- **Rime's test lies in the class at 3 of 5**, at its stock row and at its row with Gaussian pieces. The constants are those of
Rime's parameter tables, with each `m` rounded to four decimals. -/
def TestInClass : Prop :=
  InClass 170700000 stock 2.2670 11.7 ∧ InClass 161800000 (gaussian (16377 / 256) (599 / 256)) 1.8543 6.38

/-- **What the bound asks at these rows.** -/
def NoTestBelow : Prop :=
  AtLeast 3 170700000 stock 2.19 ∧ AtLeast 3 161800000 (gaussian (16377 / 256) (599 / 256)) 2.45

/-- **The test on the key part alone** lies in the class at the same widths. -/
def KeyPartAlone : Prop :=
  Placed.InClass 3 170700000 stock 1.70 4.92 ∧ Placed.InClass 3 161800000 (gaussian (16377 / 256) (599 / 256)) 1.475 3.21

end LowerBounds.Reject.Placed.Shared
