import Common.Dist
/-!
# A moving reader against short shares

A key is shared afresh in each epoch, by any rule. In each epoch a reader draws a set of parties at random and computes
a real vector from their states. If these vectors average, over the sets, to a known multiple of the key, the reader
finds the key by taking the mean over epochs and rounding.
-/
noncomputable section
namespace Adaptive.Refresh
open Classical Finset Common
open scoped ENNReal

/-- A refresh protocol as a reader meets it. A state holds all that any party or dealer keeps. `deal` makes the sharing of
the next epoch, `view σ k` is the vector that the set `k` computes from the sharing in force, and `note` lets the later
sharings depend on the set that was read. -/
structure Scheme (St K ι : Type) where
  deal : St → PMF St
  view : St → K → ι → ℝ
  note : St → K → St

variable {St K ι : Type} [Fintype K] [Nonempty K]

/-- The sum of the reader's vectors over `E` epochs. The set is drawn after the sharing of its epoch is made. -/
def Scheme.total (P : Scheme St K ι) : ℕ → St → PMF (ι → ℝ)
  | 0, _ => PMF.pure 0
  | E + 1, σ => (P.deal σ).bind fun σ' => (unif K).bind fun k =>
      (P.total E (P.note σ' k)).map fun r => P.view σ' k + r

/-- In each sharing the vectors of the sets average to `κ` times the key. -/
def Scheme.Balanced (P : Scheme St K ι) (κ : ℝ) (s : ι → ℤ) : Prop :=
  ∀ σ x, ∑ k, P.view σ k x = Fintype.card K * (κ * s x)

/-- The squared error of one view, averaged over the sets and summed over the coordinates in `X`. -/
def Scheme.spread (P : Scheme St K ι) (κ : ℝ) (s : ι → ℤ) (X : Finset ι) (σ : St) : ℝ :=
  ∑ x ∈ X, (∑ k, (P.view σ k x - κ * s x) ^ 2) / Fintype.card K

/-- The chance that the rounded mean misses the key at some coordinate in `X`. -/
def Scheme.miss (P : Scheme St K ι) (κ : ℝ) (s : ι → ℤ) (X : Finset ι) (E : ℕ) (σ : St) : ℝ≥0∞ :=
  (P.total E σ).toOuterMeasure {r | ∃ x ∈ X, round (r x / (κ * E)) ≠ s x}

/-- **From a mean square.** If a new sharing has, from any state, an expected squared error of at most `v` for each
coordinate on average, the reader misses with chance at most `4 |X| v / (κ² E)`. -/
def MeanSquare : Prop :=
  ∀ (St K ι : Type) [Fintype K] [Nonempty K] (P : Scheme St K ι) (κ v : ℝ) (s : ι → ℤ) (X : Finset ι) (E : ℕ) (σ : St),
    0 < κ → 0 ≤ v → 0 < E → P.Balanced κ s →
    (∀ σ, mean (P.deal σ) (fun σ' => ENNReal.ofReal (P.spread κ s X σ')) ≤ ENNReal.ofReal (X.card * v)) →
    P.miss κ s X E σ ≤ ENNReal.ofReal (4 * X.card * v / (κ ^ 2 * E))

/-- **From a range.** If in each sharing the views of a coordinate lie in an interval of length `W`, the reader misses
with chance at most `2 |X| exp(-κ² E / (2 W²))`. -/
def Range : Prop :=
  ∀ (St K ι : Type) [Fintype K] [Nonempty K] (P : Scheme St K ι) (κ W : ℝ) (s : ι → ℤ) (X : Finset ι) (E : ℕ) (σ : St),
    0 < κ → 0 < W → 0 < E → P.Balanced κ s →
    (∀ σ, ∀ x ∈ X, ∃ a, ∀ k, P.view σ k x ∈ Set.Icc a (a + W)) →
    P.miss κ s X E σ ≤ ENNReal.ofReal (2 * X.card * Real.exp (-(κ ^ 2 * E) / (2 * W ^ 2)))

/-- Pieces that sum to the key, where the set `k` holds all pieces but piece `k`. -/
def pieces {n : ℕ} (deal : St → PMF St) (piece : St → Fin n → ι → ℤ) (note : St → Fin n → St) : Scheme St (Fin n) ι :=
  ⟨deal, fun σ k x => ∑ j ∈ univ.erase k, (piece σ j x : ℝ), note⟩

/-- **Ten pieces in `[-4, 4]`, as at 3 of 5.** Under any refresh, 1,350 epochs give all 1,280 coefficients of the first
part of the key with chance at least one half. -/
def TenPieces : Prop :=
  ∀ (St : Type) (deal : St → PMF St) (piece : St → Fin 10 → Fin 1280 → ℤ) (note : St → Fin 10 → St)
    (s : Fin 1280 → ℤ) (σ : St), (∀ σ x, ∑ j, piece σ j x = s x) → (∀ σ j x, |piece σ j x| ≤ 4) →
    (pieces deal piece note).miss (9 / 10) s univ 1350 σ ≤ 1 / 2

end Adaptive.Refresh
