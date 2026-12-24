import LowerBounds.Copies.Statement.Weighted
/-! # Rules that read only the sizes of sessions, and means over uniform sets

A key serves any `T` of `N` parties and signs with no rejection test. The attacker holds `T - 1` parties, so `m = N - T + 1`
are honest. A session with `h` honest signers has `s = T - 1 + h` signers in all and the weight `s / (T h)`, and responses of
total weight `Q` give the key (`WeightedRecovery`). The first claim bounds what a set of signers can get from the key if each
party decides from the sizes of its earlier sessions and nothing else. The other two carry the shared budget of disjoint
groups over to the mean of a uniform set. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Finset Common LowerBounds.Leak
open scoped ENNReal NNReal
variable {Ω K St Out : Type} {ℓ m : ℕ}

/-- What the honest parties remember: for each, the sizes of the sessions that it has answered, oldest first. -/
abbrev Sizes (m : ℕ) := Fin m → List ℕ

/-- A rule that reads sizes: whether party `i`, with its record, answers one more session of a given size. -/
abbrev SizeRule (m : ℕ) := Fin m → List ℕ → ℕ → Prop

/-- The records after a session of size `s` with the honest signers `G`. Each signer whose rule accepts notes the size. -/
def noted (rule : SizeRule m) (s : ℕ) (G : Finset (Fin m)) (seen : Sizes m) : Sizes m :=
  fun i => if i ∈ G ∧ rule i (seen i) s then seen i ++ [s] else seen i

/-- The number of sessions in a list that all their honest signers answer, each session having size `s`. -/
def completed (rule : SizeRule m) (s : ℕ) : List (Finset (Fin m)) → Sizes m → ℕ
  | [], _ => 0
  | G :: rest, seen => (if ∀ i ∈ G, rule i (seen i) s then 1 else 0) + completed rule s rest (noted rule s G seen)

/-- The honest parties, taken together as one process whose step is one session. The attacker names the honest signers of
the session. The state holds the records `sizes`, and whatever else the parties keep. In a session with `h` honest signers the
records change as the rule says, and if all these signers accept, a response of weight `s / (T h)` is shown. -/
structure Capped.ReadsSizes (S : Capped Ω K Unit St (Finset (Fin m)) Out ℓ) (w : Out → ℝ≥0) (rule : SizeRule m)
    (sizes : St → Sizes m) (T h : ℕ) : Prop where
  empty : ∀ ω, sizes (S.first ω ()) = fun _ => []
  note : ∀ t st G, #G = h → ∀ r ∈ (S.code.act t st G).support, sizes r.1 = noted rule (T - 1 + h) G (sizes st)
  keep : ∀ st c, sizes (S.code.learn st c) = sizes st
  respond : ∀ t st G, #G = h → (∀ i ∈ G, rule i (sizes st i) (T - 1 + h)) →
    ∀ r ∈ (S.code.act t st G).support, r.2.2.isSome ∧ w r.2.1 = (T - 1 + h : ℕ) / (T * h)

/-- **Rules that read sizes.** Let each group of `h` honest parties complete `X` sessions when it signs alone with the
coalition. If `X ≥ Q (T / s) h² / m + 1`, then a plan of `⌊m X / h⌋` sessions, fixed in advance, gives the key to the weighted
mean but for the chance `bound`. So a key that survives has `X < Q (T / s) h² / m + 1`. -/
def SizeRules : Prop :=
  ∀ (Ω K St Out : Type) (ℓ τ Q η B m T h X : ℕ) (v : ℝ≥0) (S : Capped Ω K Unit St (Finset (Fin m)) Out ℓ)
    (w : Out → ℝ≥0) (rule : SizeRule m) (sizes : St → Sizes m),
    S.Weighted w τ v η B → S.ReadsSizes w rule sizes T h → 0 < Q → 0 < T → 0 < h → h ≤ m →
    (∀ G, #G = h → completed rule (T - 1 + h) (List.replicate X G) (fun _ => []) = X) →
    (Q : ℝ) * (T / (T - 1 + h : ℕ)) * h ^ 2 / m + 1 ≤ X →
    ∃ plan : ℕ → Finset (Fin m), (S.play (fun _ seen => plan seen.length) (m * X / h)).toOuterMeasure
      {z | weightedMean τ (weighed w z.2) ≠ z.1} ≤ .ofReal (bound ℓ τ Q v η B)

/-- Let `F C G` be the fraction of the budget that the honest group `G` surely spends alone with the coalition `C`. The budget is
shared if, for each coalition of `c` parties, groups apart from it and from each other have fractions that sum below 1.
For a key that survives, `GroupShares` gives this. -/
def SharedBudget (N c : ℕ) (F : Finset (Fin N) → Finset (Fin N) → ℝ) : Prop :=
  ∀ (k : ℕ) (C : Finset (Fin N)) (G : Fin k → Finset (Fin N)), #C = c → (∀ j, (G j).Nonempty ∧ Disjoint C (G j)) →
    Pairwise (fun i j => Disjoint (G i) (G j)) → ∑ j, F C (G j) < 1

/-- The mean fraction `χ(h)`, over all coalitions of `c` parties and all groups of `h` parties apart from them. -/
def meanShare (N c : ℕ) (F : Finset (Fin N) → Finset (Fin N) → ℝ) (h : ℕ) : ℝ :=
  (∑ C ∈ powersetCard c (univ : Finset (Fin N)), ∑ G ∈ powersetCard h (univ \ C), F C G) /
    (N.choose c * (N - c).choose h)

/-- **Means over uniform sets.** Under a shared budget, with `m = N - c` honest parties, the mean fractions of any sizes that
sum to at most `m` add up to less than 1. So `⌊m / h⌋ χ(h) < 1`, and `χ(h) + (m - h) χ(1) < 1`. -/
def UniformSets : Prop :=
  ∀ (N c : ℕ) (F : Finset (Fin N) → Finset (Fin N) → ℝ), c ≤ N → SharedBudget N c F →
    (∀ (k : ℕ) (h : Fin k → ℕ), (∀ j, 0 < h j) → ∑ j, h j ≤ N - c → ∑ j, meanShare N c F (h j) < 1) ∧
    ∀ h, 0 < h → h ≤ N - c →
      ((N - c) / h : ℕ) * meanShare N c F h < 1 ∧ meanShare N c F h + (N - c - h : ℕ) * meanShare N c F 1 < 1

/-- **A session of a part of the live set weighs no less on average.** Let `T - 1 + h` parties be live, and let a part `P` of
at least `T` of them sign. Over a uniform coalition `C` of `T - 1` live parties, the weight `#P / (T · #(P \ C))` has mean at
least `(T - 1 + h) / (T h)`, the weight of a session of all live parties. -/
def PartWeight : Prop :=
  ∀ (N T h : ℕ) (L P : Finset (Fin N)), 0 < T → #L = T - 1 + h → P ⊆ L → T ≤ #P →
    ((T - 1 + h : ℕ) : ℝ) / (T * h) ≤ (∑ C ∈ powersetCard (T - 1) L, (#P : ℝ) / (T * #(P \ C))) / (#L).choose (T - 1)
end LowerBounds.Copies
