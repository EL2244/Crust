import LowerBounds.Copies.Statement.Robust
/-! # Guessing the coalition

Two bounds draw the coalition of `f` corrupt parties uniformly before the set-up and let it follow the protocol. The run
then does not depend on the coalition, so the coalition stands in the right place with a chance that counting gives. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common Finset
open scoped ENNReal

/-! ## The tie -/

/-- A schedule that starts batches of prepared nonces, one after the other, while all parties follow the protocol. A state
holds all public data at the start of a batch, and `can` names the sets of parties that can finish that batch. Nothing
here reads the coalition. The number `twin C s E E'` is the chance, given the public data `s`, that the coalition `C` finds
the key when it runs once beside the honest parties `E` and once beside `E'`. -/
structure Batches (N : ℕ) (S : Type) where
  start : PMF S
  next : S → PMF S
  can : S → Set (Finset (Fin N))
  twin : Finset (Fin N) → S → Finset (Fin N) → Finset (Fin N) → ℝ≥0∞

namespace Batches
variable {N : ℕ} {S : Type} (B : Batches N S)

/-- The coalition `C` can finish the batch beside each of two groups of other parties that share no party. To find such
groups it tests itself joined with each of the `2^(N - f)` sets of other parties. -/
def Splits (C : Finset (Fin N)) (s : S) (E : Finset (Fin N) × Finset (Fin N)) : Prop :=
  E.1 ⊆ Cᶜ ∧ E.2 ⊆ Cᶜ ∧ Disjoint E.1 E.2 ∧ C ∪ E.1 ∈ B.can s ∧ C ∪ E.2 ∈ B.can s

/-- The class: a set that holds a finishing set can finish too, and twin runs give the key with chance at least `κ`. -/
structure Twinned (f : ℕ) (κ : ℝ≥0∞) : Prop where
  larger : ∀ s F F', F ∈ B.can s → F ⊆ F' → F' ∈ B.can s
  twin : ∀ C s E, #C = f → B.Splits C s E → κ ≤ B.twin C s E.1 E.2

/-- The chance that one of the next `n` batches is not tied: two sets that can finish it share at most `f` parties. -/
def untied (f : ℕ) : ℕ → S → ℝ≥0∞
  | 0, _ => 0
  | n + 1, s => if Tied f 1 (B.can s) then mean (B.next s) (untied f n) else 1

/-- The chance that the static attacker finds the key. Its coalition `C` is fixed before the set-up. It follows the protocol
until a batch splits, and then runs the twins. -/
def static (C : Finset (Fin N)) : ℕ → S → ℝ≥0∞
  | 0, _ => 0
  | n + 1, s => if h : ∃ E, B.Splits C s E then B.twin C s h.choose.1 h.choose.2 else mean (B.next s) (static C n)

/-- The same for the adaptive attacker, which corrupts nobody until some coalition of `f` parties splits a batch. -/
def adaptive (f : ℕ) : ℕ → S → ℝ≥0∞
  | 0, _ => 0
  | n + 1, s => if h : ∃ C, #C = f ∧ ∃ E, B.Splits C s E then B.static h.choose 1 s else mean (B.next s) (adaptive f n)
end Batches

/-- **The tie is forced.** Let `u` be the chance that the schedule reaches a batch that is not tied. If each fixed coalition of
`f` parties finds the key with chance at most `ε`, then `u ≤ C(N, f) ε / κ`. The adaptive attacker finds it with chance `κ u`,
with no such factor. So does one fixed coalition at the first batch, if every set of `T` parties can finish it and
`2 T ≤ f + N`. -/
def TieForced : Prop :=
  ∀ (N f n : ℕ) (S : Type) (B : Batches N S) (κ : ℝ≥0∞), f ≤ N → B.Twinned f κ →
    (∀ ε, (∀ C, #C = f → mean B.start (B.static C n) ≤ ε) → κ * mean B.start (B.untied f n) ≤ N.choose f * ε) ∧
    κ * mean B.start (B.untied f n) ≤ mean B.start (B.adaptive f n) ∧
    ∀ T, T ≤ N → 2 * T ≤ f + N → (∀ s ∈ B.start.support, ∀ F, #F = T → F ∈ B.can s) →
      ∀ C, #C = f → κ ≤ mean B.start (B.static C 1)

/-- The processes that run on message `b`: the honest parties `E`, and one that holds what is fresh on that message. -/
def beside {N : ℕ} (E : Finset (Fin N)) (b : Bool) : Set (Fin N ⊕ Bool) :=
  {p | match p with | .inl x => x ∈ E | .inr b' => b' = b}

/-- **The chance `κ` from twin runs.** Given the public data `s`, let the parties outside `C` be the network `net C s`, and let `twin` be
the chance of its merged attacker. Let each group that can finish beside `C` sign on the prepared nonce with chance at least
`φ ω`, one function for all such groups and both messages, of mean at least `p`. Let equal challenges have chance at most `δ`. Then `κ = p² - δ` serves. -/
def TwinsGiveKey : Prop :=
  ∀ (N f ℓ n : ℕ) (S Ω K St In Out : Type) (B : Batches N S)
    (net : Finset (Fin N) → S → Prepared Ω K (Fin N ⊕ Bool) St In Out ℓ)
    (β : Finset (Fin N) → S → Finset (Fin N) → Bool → K → List (Option Out) → In) (quiet : In)
    (φ : Finset (Fin N) → S → Ω → ℝ≥0∞) (p δ : ℝ≥0∞),
    let worlds := fun E E' => Prepared.sets (beside E false) (beside E' true)
    let play := fun C s E E' k (w : Option Bool) => if w = some false then β C s E false k else β C s E' true k
    (∀ s F F', F ∈ B.can s → F ⊆ F' → F' ∈ B.can s) → (∀ C s ω, size ((net C s).key ω) ≤ 42757) →
    (∀ C s E E', B.twin C s E E' = (net C s).win (worlds E E') (play C s E E') n (.inr false) (.inr true)) →
    (∀ C s E b, #C = f → E ⊆ Cᶜ → C ∪ E ∈ B.can s → (net C s).Serves (beside E b) (β C s E b) quiet n (.inr b) (φ C s)) →
    (∀ C s, p ≤ mean (net C s).start (φ C s)) →
    (∀ C s E E', (net C s).clash (worlds E E') (play C s E E') quiet n (.inr false) (.inr true) ≤ δ) →
    B.Twinned f (p ^ 2 - δ)

/-! ## Majorities -/

/-- **An engine with an honest majority needs `2 f + 1` parties.** A run has the outcome `ω`, which does not depend on the
coalition, and the parties `ran ω` take part in it. A coalition `C` forges with chance `forge C ω`, which is 1 if it holds half
of these parties or more. Let each coalition of `f` parties forge with chance below one half. Then `2 f < N`, however the
parties are chosen, and a set that surely runs has more than `2 f` parties. At `f = T - 1` the first says `2 T ≤ N + 1`. -/
def MajorityForced : Prop :=
  ∀ (N f : ℕ) (Ω : Type) (run : PMF Ω) (ran : Ω → Finset (Fin N)) (forge : Finset (Fin N) → Ω → ℝ≥0∞), f ≤ N →
    (∀ C ω, #C = f → #(ran ω) ≤ 2 * #(C ∩ ran ω) → 1 ≤ forge C ω) → (∀ C, #C = f → mean run (forge C) < 1 / 2) →
    2 * f < N ∧ ∀ F, (∀ ω ∈ run.support, ran ω = F) → 2 * f < #F
end LowerBounds.Copies
