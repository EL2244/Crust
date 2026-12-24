import Graupel.Statement.LockHides
import Graupel.Statement.Problems
import Common.Hops.Statement.Reduction
/-! # Graupel: the lock's claims at Graupel's own choice and at the capped problem

`Graupel.Statement.LockHides` states the lock's claims for any `Setting`. This file names the setting that Graupel's
signers give when they choose a challenge, run in the clear, and states what ties the claims to it and to the capped
problem `Graupel.lockLwe`:

* the setting meets the premises of the claims, and its choice calls `H` 16 times;
* at this setting each reduction is a reduction in the sense of `Common.Hop.Reduction`, so its private oracles are
  uniform, and a solver cannot hide unbounded work in them; a control setting, whose private oracle always answers
  `true`, meets the premises and admits no such reduction;
* a program that asks for at most `2 ^ 60 * 768 * 64` samples has the same advantage against `problem` at the grid
  `2 ^ -400` as against `lockLwe`, so at this setting the five advantages of the claims are advantages against
  `lockLwe`.

Two further facts bear on how the claims are read. Each reduction draws 17 families of 3,077 matrices for each attempt
and keeps 16 of them, which at `2 ^ 60` attempts is more than `2 ^ 91` values modulo 769. And the ratio in
`ErrorIsGaussian` holds for one value: raised to the number of scalar samples it passes `2 ^ 6291456`, so it does not
move the whole problem to Gaussian errors.

This setting is the choice in the clear. The protocol's proof also has to show that the protocol meets the premises
that the games take as given (see `Graupel.Statement.LockHides`), and none of that is stated here. -/
noncomputable section
namespace Graupel.Lock
open Classical Finset Function Common Common.Hop

/-! ## Graupel's own choice -/
/-- The choice of the challenge that Graupel's signers make, run in the clear. An attempt is named by a batch and its
place in the batch. The data are the block in the clear, the attempt's position in its block, the signing key and `Γ`.
The 16 fresh values stand for the answers of `H` at the 16 best offsets; the game draws them, where the protocol's proof
programs `H`. The first 48 bytes of a value are its commitment hash. Candidate `j` is SampleInBall of the answer of `H`
at that hash, the first good candidate is chosen, and the rejection test on the block gives `v` and the verdicts. The
other oracle is `H`, with uniform answers of 256 bytes. The cap is `2 ^ 60` attempts and the grid is `2 ^ -400`. -/
def pick : Setting where
  Attempt := Dig × Fin 56
  Data := PlainBlock × Fin 7 × Pair × Gamma
  Value := Out
  Other := Bytes
  Ans _ := Out
  law _ := unif Out
  fresh := unif Out
  hash o i := o (i.castLE (by decide))
  select x w := do
    let c ← each 16 fun j => sampleInBall <$> call (take 48 (w j))
    pure ((firstGood c).map fun j =>
      ⟨j, (rejectionTest x.1 x.2.1 (c j) x.2.2.1 x.2.2.2).1, (rejectionTest x.1 x.2.1 (c j) x.2.2.1 x.2.2.2).2⟩)
  cap := 2 ^ 60
  bits := 400

/-! ## Claims -/
/-- The setting meets the premises of the claims, and a choice calls `H` at most 16 times. -/
def PickFits : Prop := pick.Fits ∧ ∀ x w, Law.Calls (fun _ => true) (pick.select x w) 16
/-- At Graupel's setting each reduction is the run of its layer, answers an oracle call from its programmed matrices or
by one call, makes at most 16 calls in each step, keeps at most 16 families for each attempt, and has private oracles
that are uniform on the answers of `H` or on matrices. `Common.Hop.Reduction` then gives it as a quantum algorithm of the
usual model. -/
def IsReduction : Prop := ∀ m : Fin 5, Reduction (reduction pick m) Call.isOracle (fun _ => false)
  (reduction pick m).run (·.2.2) (fun T => {k | T k ≠ none}.encard ≤ (16 * pick.cap : ℕ)) (answering pick)
  [Out, LockMatrix] 1 16 2
/-- A control for `IsReduction`: a setting like Graupel's whose other oracle always answers `true`. -/
def pointMass : Setting where
  Attempt := Dig × Fin 56
  Data := Unit
  Value := Out
  Other := Unit
  Ans _ := Bool
  law _ := pure true
  fresh := unif Out
  hash o i := o (i.castLE (by decide))
  select _ _ := pure none
  cap := 2 ^ 60
  bits := 400
/-- The control meets `Fits`, and no reduction at it has the form of `Common.Hop.Reduction`, since its private oracle is not
uniform. So that form excludes what `Fits` allows. -/
def PointMassFails : Prop := pointMass.Fits ∧ ∀ (m : Fin 5) (fits : Written pointMass → Prop) (kinds : List Type) (k w c : ℕ),
  ¬ Reduction (reduction pointMass m) Call.isOracle (fun _ => false) (reduction pointMass m).run (·.2.2) fits
    (answering pointMass) kinds k w c
set_option exponentiation.threshold 600 in
/-- A program that asks for at most `2 ^ 60 * 768 * 64` samples has the same advantage against `problem` at the grid
`2 ^ -400` as against the capped problem `lockLwe`. -/
def Capped : Prop := ∀ D : Prog Unit (fun _ => LockSample) Bool, Law.Calls (fun _ => true) D (2 ^ 60 * 768 * 64) →
  advantage (2 ^ 400) D = Graupel.advantage lockLwe D
set_option exponentiation.threshold 600 in
/-- At Graupel's setting the five advantages of the claims are advantages against `lockLwe`. -/
def AtLockLwe : Prop := ∀ A : Caller (Call.Reply pick),
  advantages pick A = ∑ m, Graupel.advantage lockLwe ((reduction pick m).run A ())
/-- A family holds 3,077 matrices, and 16 families for each of `2 ^ 60` attempts hold more than `2 ^ 91` values. -/
def Sizes : Prop := Fintype.card LockTag = 3077 ∧ (2 ^ 91 : ℕ) < 2 ^ 60 * (16 * 3077 * (64 * 4 * 256))
/-- The ratio `1 + 2 ^ -61` of `ErrorIsGaussian`, raised to the `2 ^ 60 * 768 * 64 * 256` scalar samples of `Cost`, is at
least `2 ^ 6291456`. -/
def RatioPerValue : Prop := (2 : ℝ) ^ 6291456 ≤ (1 + 1 / 2 ^ 61 : ℝ) ^ (2 ^ 60 * (768 * 64) * 256 : ℕ)
end Graupel.Lock
