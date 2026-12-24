import Graupel.Statement.Delivery.Claim
/-! # Graupel: the rates, stated on luck

The bounds on delivery pass through `Live.luck`, the chance that some attempt is lucky: the rejection test in the clear
accepts, the signers' noise stays within the margins of decoding, and the response meets the verifier's bounds. The same
rates are stated here on that chance, for uses that start from it.

`Live.luck` takes the test on any streams that give the attempt's block. The rates are stated at the evaluator that keeps
its streams, where these are the streams of the batch (`Named`), and `KeptLuck` carries them to the evaluator itself. No
converse of `KeptLuck` is stated. On a right key the phases fix the verdict, so the two chances should differ by ε at
most (by hand). No evaluator and PRF are shown for which a left side is positive.

All limits of `Graupel/Statement/Delivery/Claim` apply. Luck is no signature: `Live.Delivers` costs ε + 2 ^ (-193) more.
Both rates ask for alike builds, since the clauses of luck on v and on the lock read the common ciphertexts.
The left side counts the one attempt a, while luck unites all attempts, so a use cannot add the bounds of several attempts.
At the rates in numbers the PRF's term must lie below 2 ^ (-10.9) to 2 ^ (-15.5), and the second form needs η below
1 / 1,800 to 1 / 360,000. No claim bounds the heavy hint.

The PRF's term is that of the claims on delivery, at the evaluator that keeps its streams, and `Costs` counts its calls. As
written, that reduction ends in a search over values that the parties' state fixes, and no claim writes out the program
that reads them. The PRF's security bounds the term only where the evaluator, its test and the hash are programs. -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Common Graupel.Control Graupel.Live

/-- The form of `RowTest`, on luck. -/
def RowTestLuck : Bound := fun n rate loss => Honestly fun E F T N C t I msg =>
  ∀ ε a, N ≤ 128 → #t.signers ≤ n → a ∈ I → 0 ≤ ε → E.Correct ε → E.Alike → ReadsRows E →
    0.965 * ((rate - loss t.signers a.position) * batchPasses E t - ε - 2 ^ (-34 : ℝ) -
        advTable (attemptTrial (ownTest E) t a) - advTable (batchTrial (ownTest E) t)) -
      advPrf (ignoring F) T N C t I msg a ≤ luck (ignoring F) T N C t I msg
/-- The form of `AnyTest`, on luck. -/
def AnyTestLuck : Bound := fun n rate loss => Honestly fun E F T N C t I msg =>
  ∀ ε P p η a, N ≤ 128 → #t.signers ≤ n → a ∈ I → 0 ≤ ε → E.Correct ε → E.Alike → Passing E P p η →
    let b := t.extra.val + 1
    0.965 * ((rate - loss t.signers a.position) * p ^ b - b * η - ε - 2 ^ (-34 : ℝ)) -
      advPrf (ignoring F) T N C t I msg a ≤ luck (ignoring F) T N C t I msg
def OnLuck : Prop := AtRates RowTestLuck ∧ AtRates AnyTestLuck
/-- Keeping the streams, under a hash that ignores them, does not raise luck. This stands beside `Unchanged`, which covers
the chance of a signature. -/
def KeptLuck : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C t I msg,
  luck (ignoring F) T N C t I msg ≤ luck F T N C t I msg
end Graupel.Luck
