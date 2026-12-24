import Refine.Graupel.Statement.Delivers
import Graupel.Statement.Delivery.Claim
/-! # How often a run on the crate's calls signs

The rates of Graupel.delivery_rate, for the run of Statement/Delivers, with the limits of that file and of
Graupel/Statement/Delivery/Claim. The chance is a mean over the tables of the oracles and the dealer's keys, for one
attempt of one batch and a message that is fixed before the key, so most keys may never sign. The last call is replaced
by one that reads each table, which the crate's own call does not. No claim gives the crate's circuit Correct or
ReadsRows, or bounds how often it refuses a block. If all blocks pass, ε is at most 2 ^ (-33) and no advantage is left, the
rates in numbers are 1 / 1,866 for 8 signers down to 1 / 46,633 for 128. -/
noncomputable section
namespace Refine.Graupel
open Common _root_.Graupel Graupel.Luck Graupel.Live Finset MeasureTheory

/-- The mean chance of a signature is at least x. The chance need not be measurable in the table, so it lies above a
measurable g at each table, and g has a mean of x or more. -/
def Deployment.SignsAt (D : Deployment) (t : Task) (C : Finset Party) (I : Finset Attempt) (msg : Bytes) (x : ℝ) : Prop :=
  ∃ g : Table' → ℝ, Integrable g tables ∧ (∀ O, g O ≤ D.signsAt t C I msg O) ∧ (∀ O, 0 ≤ g O) ∧ Measurable g ∧
    x ≤ ∫ O, g O ∂tables
/-- The premises on the run, and on the last call at each table. -/
def Deployment.Runs (D : Deployment) (t : Task) (C : Finset Party) (I : Finset Attempt) (msg : Bytes) : Prop :=
  D.Honest t C I msg ∧ ∀ O (pk : PK), pk.A = O (.expandA pk.rho) → Stocks (D.X O) O pk msg
/-- For an evaluator whose test reads the rows and the streams alone. -/
def RowTestOnCode : Bound := fun n rate loss => ∀ (D : Deployment) t C I msg ε a, D.Runs t C I msg → #t.signers ≤ n →
  a ∈ I → 0 ≤ ε → D.E.Correct ε → ReadsRows D.E → D.SignsAt t C I msg
    (0.965 * ((rate - loss t.signers a.position) * batchPasses D.E t - ε - 2 ^ (-34 : ℝ) -
        advTable (attemptTrial (ownTest D.E) t a) - advTable (batchTrial (ownTest D.E) t)) -
      advPrf (ignoring D.F) D.T D.N C t I msg a - (ε + 2 ^ (-193 : ℝ)))
/-- For any evaluator, with refusals as a term. -/
def AnyTestOnCode : Bound := fun n rate loss => ∀ (D : Deployment) t C I msg ε P p η a, D.Runs t C I msg →
  #t.signers ≤ n → a ∈ I → 0 ≤ ε → D.E.Correct ε → Passing D.E P p η → let b := t.extra.val + 1
  D.SignsAt t C I msg (0.965 * ((rate - loss t.signers a.position) * p ^ b - b * η - ε - 2 ^ (-34 : ℝ)) -
    advPrf (ignoring D.F) D.T D.N C t I msg a - (ε + 2 ^ (-193 : ℝ)))
/-- Both forms, at each rate of the model. -/
def Rate : Prop := AtRates RowTestOnCode ∧ AtRates AnyTestOnCode
end Refine.Graupel
