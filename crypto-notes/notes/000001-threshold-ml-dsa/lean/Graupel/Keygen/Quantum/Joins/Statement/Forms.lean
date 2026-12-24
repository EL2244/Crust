import Graupel.Keygen.Quantum.Joins.Statement.Claim
import Graupel.Keygen.Joins.Statement.Signing
/-! # Graupel with no dealer, against quantum adversaries: plain forgery and lists of signatures, at both counts

These are plain forgery and forms (i) and (ii) of Theorem 2 in proofs/graupel-strong.md, as Theorem 2 in proofs/graupel-quantum.md names them,
for one committee and no resharing, in a coarser form. The one-more form comes with them. The games, the two counts and the limits are those of
Graupel.Keygen.Joins.Statement.Staged and Signing, but for calls in superposition. So the form runs on the first key that is stored, and its
whole bound stands under the power 639 / 640 and in the sum over the sessions. The terms of key generation are those of Claim in this folder.
*Size* (computed, in the setting of Claim in the folder above). One session of 128 honest parties gives the five rows of that file, -123.6,
-122.5, -91.5, -83.5 and -59.6, and 17 honest parties give -126.3 and -123.3 in the first two. The count at a release needs T ≥ 2 honest parties,
so the rows for one honest party do not serve it. 2 ^ 10 sessions cost 10 bits. At 2 ^ 128 classical calls the bound is 2 ^ (-117.8). It says
nothing from d q = 2 ^ 249.1, from q = 2 ^ 208.7 or from 2 ^ 167.4 classical calls. A search among challenges (an estimate) voids a bound on forgery once sessions times depth times quantum calls near 2^225 (2^113 calls at full depth for one session). SelfTargetMSIS is the form with two calls, and LWE modulo 769
has 2 ^ 75 samples. As in the signing claim, one refused command to reshare can make the key count as lost, and no forgery counts after it.
The response on request, tokens and the flat form are not covered. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Common Common.Threshold _root_.Graupel.Keygen.Joins
open Turns.Keys (terms Player outer machinery core)
open Turns.Keys.Strong (Plain.limit)
open IdealKeygen (Correct)
section
variable {E : Evaluator} (T N : ℕ) (C : Finset Party) {Aux Mark O X Y α : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO}
  (P : Keygen.Joins.Form E S X Y α) (c : Count)
/-- The steps of Form.staged. -/
def staging (D : Type) : Layer Table (Keygen.Joins.Ideal.Call.Ans (P.later T N C c D)) α (Turns.Keys.View S)
    (Turns.Keys.Reply .ideal (Move.Reply (S := S)) X) α :=
  hosted pure (fun y => IdealKeygen.seeded (spread y.1.ρ y.1.seed) y.1) (fun y => P.relay T N C c (spread y.1.ρ y.1.seed) y.1.seed) (.choosing, ∅)
    fun r => P.out r.1
/-- The form meets the premise of Carries, and the step to its game with stages is a named layer that passes each call on. -/
def Suits : Prop := ∀ D, Answers (P.signing T N C c D) P.oracles ∧
  Is (staging T N C P c D) P.staged (Keygen.Joins.Ideal.isOracle _) (Turns.Keys.isOracle .ideal) 0 0 1
/-- After all rounds of key generation on real messages, the chance of a win lies under the terms of key generation around b. -/
def Secure (b : Player .ideal S X α → ℕ → ℕ → ℕ → ℕ → ℝ) : Prop := ∀ R (J : Links.Joint (Program.setup T N C R)) loads,
  Within J loads (P.signing T N C c J.late.Hist) P.oracles fun B => b (P.staged B)
end
/-- **Plain forgery.** -/
def Unforgeable : Prop := Signing.Always fun c E F T N C => ∀ x ∈ generatorTerms, ∀ y ∈ Graupel.keyTerms, ∀ ε : ℝ, 0 ≤ ε → Correct E ε →
  Secure T N C (plain F T N C) c fun A q d h M =>
    quantumBound (d * q + calls (q + h) M) ε (outer F T N C .ideal A) (machinery F T N C x .ideal A) (core F T N C y .ideal A)
/-- **Lists by points and by one more.** -/
def Lists : Prop := Signing.Always fun c E F T N C => ∀ x ∈ generatorTerms, ∀ y ∈ Graupel.keyTerms, ∀ ε : ℝ, 0 ≤ ε → Correct E ε → ∀ form n,
  Secure T N C (lists F T N C form n) c fun A q d h M =>
    Plain.limit F T N .ideal C form n x y (quantumBound (d * q + calls (q + (h + form.calls * n)) M) ε) A
/-- **The forms suit the claims on layers.** The goal by points runs the parties' picks again from the log, at 8,960 calls for
each step. -/
def Staged : Prop := ∀ (c : Count) (E : Evaluator) (F : Primitives E) T N C, Suits T N C (plain F T N C) c ∧
  (∀ form n, Suits T N C (lists F T N C form n) c) ∧ ∀ D, Paced ((plain F T N C).signing T N C c D) .alone 8960 4 ∧
    ∀ form n, Paced ((lists F T N C form n).signing T N C c D) .alone 8960 (7 * n + 2)
end Graupel.Keygen.Quantum.Joins
