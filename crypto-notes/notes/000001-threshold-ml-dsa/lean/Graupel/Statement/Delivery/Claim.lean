import Graupel.Statement.Costs
import Graupel.Statement.Delivery.Kept
import Graupel.Statement.Delivery.Rows
import Graupel.Statement.OneMore.Game
/-! # Graupel: how often an honest run gives a signature

An honest coordinator runs one batch and one request with honest signers, while the corrupt parties are silent. The
model is that of the game: random oracles, an ideal dealer, and ML-DSA-65's internal verifier on the formatted message.
The claims bound from below the chance that the coordinator gets a valid signature.

The chance is a mean over the dealer's keys. It is for the first batch and request on fresh state, and for a message that
is fixed before the key. It counts one attempt of the request. So it does not say that each key signs, and it gives no
bound for repeated tries.

There are two forms, which differ in how they treat blocks that the evaluator refuses. If its test reads the table's rows
and the streams alone, the chance that the batch passes is a factor, at the price of the two problems on the table, ring-LWE
and circular security. For any evaluator, refusals are a term, and the PRF is the one problem. No form has a term on the generator, since
one block needs no assumption on it.

Nothing here ties the forms to the circuit. No claim bounds the chance that it refuses a block, and none shows that an
evaluator which runs it reads the rows and the streams alone. All builds form the same ciphertexts, with the
specification's products (`Evaluator.Alike`), so other builds lie outside these claims. An evaluator can
run the circuit, be right and have a test that reads more, and another can run it and read the rows and the streams alone
(`Graupel/Witness/Delivery/CircuitSpec`). Those that run it are shown to pass one block a table.

At the rates in numbers (`Figures`), the second form needs η below 1 / 1,800 for one block and 8 signers, down to
1 / 360,000 for eight blocks and 128. The measured runs, with no refusal in 21,320 blocks on 256 keys, give about
1 / 7,100 at 95% if blocks are independent, which leaves room for one block at up to 64 signers, and 0.012 if refusal goes
with the key, which leaves none. If all blocks pass, the rates in
numbers give 1 / 1,870 to 1 / 46,700 less the terms, which is 940 to 20,000 times below the computed rates of 0.504 to
0.435 an attempt. A mean this small allows that most keys never sign. -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Common Graupel.Control Graupel.Live

/-- A bound for committees of at most n signers, at a rate less a loss that may depend on the signers and the position
of the attempt. -/
abbrev Bound := ℕ → ℝ → (Finset Party → Fin 7 → ℝ) → Prop
/-- For an evaluator whose test reads the rows and the streams alone. The factor 0.965 stands for the sums of noise that
decide v, the lock and z, and 2 ^ (-34) for the rounding of the shares, the dealer's seed and repeated inputs of the
oracles. The last term is that of Live.Delivers, which leads from a lucky attempt to a valid signature. -/
def RowTest : Bound := fun n rate loss => Honestly fun E F T N C t I msg =>
  ∀ ε a, N ≤ 128 → #t.signers ≤ n → a ∈ I → 0 ≤ ε → E.Correct ε → E.Alike → ReadsRows E →
    0.965 * ((rate - loss t.signers a.position) * batchPasses E t - ε - 2 ^ (-34 : ℝ) -
        advTable (attemptTrial (ownTest E) t a) - advTable (batchTrial (ownTest E) t)) -
      advPrf (ignoring F) T N C t I msg a - (ε + 2 ^ (-193 : ℝ)) ≤ delivery F T N C t I msg
/-- For any evaluator, where b is the number of blocks in the batch. With the test P that always holds, p is 1 and η is
the chance that the evaluator refuses a block. The bound is then positive only if b η lies below the rate. -/
def AnyTest : Bound := fun n rate loss => Honestly fun E F T N C t I msg =>
  ∀ ε P p η a, N ≤ 128 → #t.signers ≤ n → a ∈ I → 0 ≤ ε → E.Correct ε → E.Alike → Passing E P p η →
    let b := t.extra.val + 1
    0.965 * ((rate - loss t.signers a.position) * p ^ b - b * η - ε - 2 ^ (-34 : ℝ)) -
      advPrf (ignoring F) T N C t I msg a - (ε + 2 ^ (-193 : ℝ)) ≤ delivery F T N C t I msg

/-! ## Rates -/
/-- With the chance of a heavy hint as the loss. found is the chance that one of 16 challenges is good. The factors lie
below 0.453, a lower bound on the chance that the rejection test accepts, where the computed chance is 0.505. No claim
shows that the rate exceeds the loss. -/
def UpToHint (B : Bound) : Prop := let found := 1 - (1 - filterRate) ^ 16
  B 32 (0.4527 * found - 3e-6) heavy ∧ B 64 (0.4506 * found - 8e-6) heavy ∧ B 96 (0.4403 * found - 2.1e-5) heavy ∧
    B 128 (0.4063 * found - 5.3e-5) heavy
/-- With no loss, the rate is smaller. It counts the challenge of the best offset alone, and it uses a loose bound on the
chance of a light hint. -/
def Outright (B : Bound) : Prop := B 8 (0.016 * filterRate - 1e-7) 0 ∧ B 32 (0.0113 * filterRate - 2e-7) 0 ∧
  B 64 (0.0049 * filterRate - 5e-7) 0 ∧ B 96 (0.0025 * filterRate - 2e-6) 0 ∧ B 128 (0.00078 * filterRate - 4e-6) 0
/-- The same in numbers, from the bound 0.035 on the share of good challenges (Graupel.Filter.Rate). Sampling gives about
0.69 for that share. -/
def Figures (B : Bound) : Prop :=
  B 8 (1 / 1800) 0 ∧ B 32 (1 / 2600) 0 ∧ B 64 (1 / 6000) 0 ∧ B 96 (1 / 12000) 0 ∧ B 128 (1 / 45000) 0
def AtRates (B : Bound) : Prop := UpToHint B ∧ Outright B ∧ Figures B
def Claims : Prop := AtRates RowTest ∧ AtRates AnyTest

/-! ## Costs -/
/-- The reduction to the PRF asks for at most 2 ^ 21 values, in the game with one key for each pair of parties and each
party. Each reduction on the table makes one call. Lean counts calls, and no time or memory. The reductions take the time
of the dealer, the evaluator, the hash and one honest run, or one attempt in the clear. So a problem's hardness bounds an
advantage only where the evaluator, its test and the hash are programs. The count of one call says nothing on the work of
the experiment φ, and the reduction to the PRF ends in a search as it is written (see `toPrf`). -/
def Costs : Prop := (∀ (E : Evaluator) (F : Primitives E) T N C t I msg a,
    Asks ((toPrf F T N C t a).run (fun y => firstRounds F T N y.1.pk t I msg) ()) (2 ^ 21)) ∧
  ∀ φ, Asks (toOpeningOn φ) 1 ∧ Asks (toCircularOn φ) 1
end Graupel.Luck
