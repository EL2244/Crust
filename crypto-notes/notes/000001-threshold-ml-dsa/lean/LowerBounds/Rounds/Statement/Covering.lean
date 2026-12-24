import LowerBounds.Rounds.Statement.SameHopLast
/-! # Schönheim's bound, and the counts of Table 3 of proofs/lower-bounds/rounds.md

A certificate that survives every set of `j` parties silent from tick 2 needs, for each such set, a point whose owners
avoid it. The complements of the owner sets then cover all `j`-sets of parties, each with at most `f` parties, and
[Schönheim, 1964](https://doi.org/10.2140/pjm.1964.14.1405) bounds the number of sets of such a cover from below. Each
point is answered by `n - f - 1` owners other than the assembler, which gives a count at the busiest party. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset

/-- Schönheim's bound $\lceil \frac{v}{k} \lceil \frac{v-1}{k-1} \cdots \lceil \frac{v-t+1}{k-t+1} \rceil \cdots \rceil \rceil$
on the number of sets of at most `k` of `v` points that cover all `t`-sets. -/
def schonheim : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 1
  | v, k, t + 1 => (v * schonheim (v - 1) (k - 1) t + k - 1) / k

/-- **Schönheim's bound.** A family of subsets of `U`, each with at most `k` elements, that covers every `t`-subset of
`U` has at least `schonheim |U| k t` sets. -/
def Schonheim : Prop :=
  ∀ (α : Type) [DecidableEq α] (t : ℕ) (U : Finset α) (k : ℕ) (F : Finset (Finset α)),
    (∀ B ∈ F, B ⊆ U ∧ B.card ≤ k) → (∀ S ∈ U.powersetCard t, ∃ B ∈ F, S ⊆ B) → schonheim U.card k t ≤ F.card

/-- **Surviving every silent set, sharp.** Under the premises of `EverySilent`, at least `schonheim n f j` points are each
queried by `n - f - 1` parties up to tick 2 in the run with nobody silent, and the busiest party makes at least
$(n - f - 1)\,\mathrm{schonheim}(n, f, j) / n$ queries. -/
def EverySilentSharp : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype W] (N : Network n Ω Key St Msg M W Y C Z)
    (own : Key → W → Finset (Fin n)) (f j K : ℕ) (μ : M) (ω : Ω) (R : W → Y), N.Busiest μ K → f < n →
    (∀ B₁ ∈ powersetCard j (univ : Finset (Fin n)), ∃ a w, N.Forms own f μ ∅ B₁ ω R a w ∧
      Disjoint (own (N.key ω) w) B₁ ∧ ∀ h ∈ own (N.key ω) w, h ≠ a → (w, h) ∈ (N.hop μ ω ∅ B₁ a).tr R) →
    schonheim n f j ≤ #{w | n - f - 1 ≤ #{h | (w, h) ∈ (N.upTo μ (Speaks ∅ ∅) (N.init ω) 3).tr R}} ∧
      (n - f - 1) * schonheim n f j ≤ n * K

/-- **The counts of Table 3.** At 100 parties with `f = 33` and `j = 1, .., 6` silent from tick 2, the cover has at least
4, 13, 40, 125, 394 and 1,370 sets, and the busiest party makes at least 3, 9, 27, 83, 261 and 905 queries. -/
def LastNumbers : Prop :=
  (List.range 6).map (fun i => schonheim 100 33 (i + 1)) = [4, 13, 40, 125, 394, 1370] ∧
    ∀ K : ℕ, ∀ i < 6, 66 * schonheim 100 33 (i + 1) ≤ 100 * K → [3, 9, 27, 83, 261, 905].getD i 0 ≤ K

end LowerBounds.Rounds
