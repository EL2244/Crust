import LowerBounds.Reject.AnyLaw.Covariance.Statement
/-! # Local nonces of any density: many challenges for one nonce

The model and its limits are those of `LowerBounds.Reject.AnyLaw`, but for the single challenge. One nonce meets `J` challenges,
and each passing transcript of a plain protocol names one. The protocol `P k` has challenge `k` and passes on the
transcripts that name `k`. The proof is statistical and key-free for each party against all the others, and its error is
summed over the challenges.

* `PlainTests`: the bound for plain tests holds for the sums over the challenges, at the same error.
* `Attempts`: so under the premises of `Covariance.AttemptsPlain` an attempt passes with chance at most `J / 61`,
  `J / 1,280` and `J / 44,000` at 9, 13 and 17 parties. These say nothing once `J` reaches the count. The limits of
  `LowerBounds.Reject.AnyLaw.Covariance` hold for them: the widths are a premise that leaves out the uniform nonce of FIPS 204,
  the hardness of key parts is a heuristic, and offsets that read the public key are outside.

The reason: put a uniform index into the data, and pass only on it. The claims ask only that the `P k` share the measure
on the group, the data, the key parts and the coins. The sum of their passes is the chance of a pass if they also share
pieces and messages, and no run passes in two of them. The number `J` counts each challenge that a transcript can name, and not the mean number that a run
opens. The challenges are in the data, so they are independent of the states. Tests on checked or free inputs with many
challenges, calls to ideal functionalities and talk across attempts are not covered. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Many
open LowerBounds.Reject.Gauss (Vec)
open LowerBounds.Reject.AnyLaw.Covariance (Mldsa65 Narrow)
open scoped ENNReal

variable {T J : ℕ} {D U G Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]
  [MeasurableSpace Ω]

/-- The protocols have one measure on the group, and the same data, key parts and coins. -/
def Alike (P : Fin J → Plain T D U G Ω Msg) : Prop :=
  ∀ k k', (P k).vol = (P k').vol ∧ (P k).data = (P k').data ∧ (P k).key = (P k').key ∧ (P k).coins = (P k').coins

/-- A key-free proof whose error, summed over the challenges, is at most `ε` times the chance of a pass. -/
def KeyFree (P : Fin J → Plain T D U G Ω Msg) (ε : ℝ) : Prop :=
  ∀ j, ∃ S : Fin J → List Msg → _, (∀ k tr, Measurable (S k tr)) ∧ ∑ k, (P k).simError j (S k) ≤ ENNReal.ofReal ε * ∑ k, (P k).pass

/-- **Plain tests with many challenges.** Put `x = gain ε δ`, with `T x < 1`. -/
def PlainTests : Prop :=
  ∀ (T J : ℕ) (D U G Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSpace Ω] [Countable Msg] (P : Fin J → Plain T D U G Ω Msg) (ε δ : ℝ),
    (∀ k, (P k).Ok) → Alike P → 0 < ε → KeyFree P ε → 0 < δ → δ ≤ 1 → T * gain ε δ < 1 →
    ENNReal.ofReal ((1 - T * gain ε δ) * (1 - gain ε δ) ^ T) * ∑ k, (P k).pass ≤
      ∑ k, (P k).kept fun d z => ∏ j, (P k).low δ j d (z j)

/-- **ML-DSA-65's numbers**, with an opened commitment, the reference widths and an error of `2^-64`. -/
def Attempts : Prop :=
  ∀ (T N J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Fin J → Plain T D (Vec 11 256) (Vec 11 256) Ω Msg) (C : Fin J → D → Matrix (Fin 256) (Fin 256) ℝ),
    (T, N) ∈ [(9, 61), (13, 1280), (17, 44000)] → (∀ k, (P k).Ok ∧ Mldsa65 (P k).toParties (C k) ∧ Narrow (P k).toParties) →
    Alike P → KeyFree P (1 / 2 ^ 64) → ∑ k, (P k).pass ≤ J / N

end LowerBounds.Reject.AnyLaw.Many
