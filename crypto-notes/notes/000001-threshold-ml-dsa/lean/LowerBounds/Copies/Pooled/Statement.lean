import LowerBounds.Copies.Statement.Budget
/-! # The count is pooled at every cap

`Budget` measures the shared budget against the count at which an estimate from the responses returns the key. A design
stops far earlier, at the count that its proof allows. The pooling does not depend on that count: whatever the honest
processes would each give alone, the attacker gets in sum under one key. So in the model of `Budget`, a key that never shows `Q`
responses divides `Q` among its honest processes, for any `Q`. No size of key or nonce and no estimate enters.
Each response counts as one, so a budget that is kept in weights is not covered. -/
noncomputable section
namespace LowerBounds.Copies.Pooled
open Classical Finset Common LowerBounds.Leak
open scoped ENNReal

/-- **Sure counts.** The run of all worlds shows fewer than `∑ X i` responses only if some process gives fewer than `X i`,
which is as likely as in its lone run. -/
def Sure : Prop :=
  ∀ (Ω K ι W St In Out : Type) [Fintype ι] (ℓ n : ℕ) (S : Capped Ω K ι St In Out ℓ) (π : Worlds ι W)
    (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In) (X : ι → ℕ),
    (S.together π A n).toOuterMeasure {z | (samples z.2).length < ∑ i, X i} ≤
      ∑ i, (S.lone π A quiet n i).toOuterMeasure {x | x < X i}

/-- **Mean counts.** If the run of all worlds never shows `Q` responses, the mean lone counts, each cut
at any `c`, sum to at most `Q`. A cut at `c = n` cuts nothing. -/
def Mean : Prop :=
  ∀ (Ω K ι W St In Out : Type) [Fintype ι] (ℓ n Q c : ℕ) (S : Capped Ω K ι St In Out ℓ) (π : Worlds ι W)
    (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In),
    (∀ z ∈ (S.together π A n).support, (samples z.2).length < Q) →
    ∑ i, mean (S.lone π A quiet n i) (fun x => (min x c : ℕ)) ≤ Q

/-- **Mean counts under a cap that can fail.** For any rule, the mean lone counts, each cut at `c`, sum to at most `Q` and a
term for the chance that the run of all worlds shows `Q` responses: the number of processes times `c` times that chance. -/
def MeanBut : Prop :=
  ∀ (Ω K ι W St In Out : Type) [Fintype ι] (ℓ n Q c : ℕ) (S : Capped Ω K ι St In Out ℓ) (π : Worlds ι W)
    (A : K → W → List (Option (Seen Out ℓ)) → In) (quiet : In),
    ∑ i, mean (S.lone π A quiet n i) (fun x => (min x c : ℕ)) ≤
      Q + Fintype.card ι * c * (S.together π A n).toOuterMeasure {z | Q ≤ (samples z.2).length}

end LowerBounds.Copies.Pooled
