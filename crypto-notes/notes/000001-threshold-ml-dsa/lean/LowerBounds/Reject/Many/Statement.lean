import LowerBounds.Reject.Statement
/-! # When one nonce meets many challenges

A scheme may let one nonce meet `K` challenges and let the test choose the challenge with which it passes, in secret or
by any rule that reads the states. A pass shows the chosen index and each party's response under that challenge alone.
The passes with one fixed index form a test of the single-challenge class, whose simulation is part of the whole one.

* `ManyExact`: under exact simulation the pass rate `p` is at most the sum over the challenges of the bounds of
  `LocalIsBest`. `BoxManyExact`: for boxes whose key parts can be 0 the sum is not needed, and further challenges gain nothing.
* `ManyFreeInputs`: with an error `ε` under free inputs, `FreeInputs` holds for `p/K` at error `K ε`.
* `OneOfMany`: if the error is counted against the honest pass rate, some index gives a `Game` that passes at rate `p/K`
  or more and is key-free within `K ε`. So each claim with the premise `Game.KeyFreeWithin`, that is `FreeInputs`, those of
  `LowerBounds.Reject.Check` and `Widths.BoxErrorEqualWidths`, holds for `p/K`. The Gaussian models have claims of their own, in
  `LowerBounds.Reject.Many.Gauss`.

The class is that of `LowerBounds.Reject.Statement`. The data are independent of the states, so they hold neither the
commitment nor the public key, and the `K` challenges do not depend on the nonce. `BoxManyExact` tests `z` alone. -/
noncomputable section
namespace LowerBounds.Reject.Many
open Classical Common Function Finset
open scoped ENNReal

variable {U R Z : Type} {T K : ℕ}

/-- One party whose nonce piece meets `K` challenges: a key part, a nonce piece with any coins, and a response for
each challenge. -/
structure Multi (K : ℕ) (U R Z : Type) where
  key : PMF U
  nonce : U → PMF R
  resp : Fin K → U → R → Z

/-- The party under challenge `k` alone. -/
def Multi.at (A : Multi K U R Z) (k : Fin K) : Party U R Z := ⟨A.key, A.nonce, A.resp k⟩

/-- The party's state, which does not depend on the challenge. -/
def Multi.state (A : Multi K U R Z) : PMF (U × R) := A.key.bind fun u => (A.nonce u).map (Prod.mk u)

/-- Every party holds a state that an honest party could hold. -/
def PossibleM (A : Fin T → Multi K U R Z) (x : Fin T → U × R) : Prop := ∀ i, x i ∈ (A i).state.support

/-- Exact key-free simulation: whatever possible states the others hold, the chance that the test passes with
challenge `k` and party `j`'s response at `z` is the same for every possible key part of `j`. -/
def KeyFreeM (A : Fin T → Multi K U R Z) (acc : (Fin T → U × R) → Fin K → ℝ≥0∞) : Prop :=
  ∀ j x, PossibleM A x → ∃ G : Fin K → Z → ℝ≥0∞, ∀ u ∈ (A j).key.support, ∀ k,
    ((A j).at k).shown (fun y => acc (update x j y) k) u = G k

/-- A pass with challenge `k` shows responses in `V`. -/
def LandsM (A : Fin T → Multi K U R Z) (acc : (Fin T → U × R) → Fin K → ℝ≥0∞) (V : Set (Fin T → Z)) : Prop :=
  ∀ x k, PossibleM A x → acc x k ≠ 0 → (fun j => (A j).resp k (x j).1 (x j).2) ∈ V

/-- **Exact simulation.** If the test passes with challenge `k` with chance `acc x k`, these chances sum to at most 1,
the simulation is exact and key-free, and passes land in `V`, then the pass rate is at most the sum over the
challenges of the bound of `LocalIsBest` for that challenge. -/
def ManyExact : Prop :=
  ∀ (U R Z : Type) (T K : ℕ) (A : Fin T → Multi K U R Z) (acc : (Fin T → U × R) → Fin K → ℝ≥0∞)
    (V : Set (Fin T → Z)), (∀ x, ∑ k, acc x k ≤ 1) → KeyFreeM A acc → LandsM A acc V →
    passUnder (fun j => (A j).state) (fun x => ∑ k, acc x k) ≤ ∑ k, ceiling (fun j => (A j).at k) V

/-- A party with a box of half-width `a`, as in `boxParty`, whose nonce piece meets the challenges `c k`. -/
def boxMulti (c : Fin K → Fin 256 → ℤ) (κ : PMF (Vec 5 ℤ)) (a : ℕ) : Multi K (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) where
  key := κ
  nonce _ := boxInt 5 (-(a : ℤ) + 1) (2 * a - 1)
  resp k s y := y + scale (c k) s

/-- **Boxes gain nothing from further challenges.** Under exact simulation, boxes whose passes verify pass with chance at
most `boxFactor` to the power 1,280, as for one challenge, whatever `K` is, if the key part 0 is possible. Under it all `K`
responses equal the nonce piece and share its mass. A part expanded from a short seed is almost never 0, and falls under `ManyExact`. -/
def BoxManyExact : Prop :=
  ∀ (T K : ℕ) (c : Fin K → Fin 256 → ℤ) (κ : Fin T → PMF (Vec 5 ℤ)) (η a : Fin T → ℕ)
    (acc : (Fin T → Vec 5 ℤ × Vec 5 ℤ) → Fin K → ℝ≥0∞), (∀ k, IsChallenge (c k)) → (∀ j, HasSize (κ j) (η j)) →
    (∀ j, 0 ∈ (κ j).support) → (∀ j, 1 ≤ a j) → (∀ x, ∑ k, acc x k ≤ 1) → KeyFreeM (fun j => boxMulti c (κ j) (a j)) acc →
    LandsM (fun j => boxMulti c (κ j) (a j)) acc Verifies →
    passUnder (fun j => (boxMulti c (κ j) (a j)).state) (fun x => ∑ k, acc x k) ≤ boxFactor a η ^ 1280

/-- A game in which each nonce meets `K` challenges: public data, the parties under each value of them, and the
chance `acc d x k` that the test passes with challenge `k`. -/
structure MGame (D U R Z : Type) (T K : ℕ) where
  chal : PMF D
  party : D → Fin T → Multi K U R Z
  acc : D → (Fin T → U × R) → Fin K → ℝ≥0∞
  acc_le : ∀ d x, ∑ k, acc d x k ≤ 1

namespace MGame
variable {D : Type} (g : MGame D U R Z T K)

/-- The game of challenge `k` alone: it passes when the test passes with `k`. -/
def only (k : Fin K) : Game D U R Z T where
  chal := g.chal
  party d j := (g.party d j).at k
  acc d x := g.acc d x k
  acc_le d x := (single_le_sum (fun _ _ => zero_le) (mem_univ k)).trans (g.acc_le d x)

/-- The chance of a pass, with any challenge, when the parties feed states drawn from `σ d`. -/
def passWith (σ : D → Fin T → PMF (U × R)) : ℝ≥0∞ := ∑ k, (g.only k).passWith σ

/-- The chance of a pass, with any challenge, when every party is honest. -/
def pass : ℝ≥0∞ := ∑ k, (g.only k).pass

/-- Key-free simulation under free inputs. Let the other parties feed any possible states, drawn from `σ d`, which
reads the data and not the test's choice. Then party `j`'s simulation of the passes with challenge `k` errs, in the
mean, by at most `bound σ`. A simulation of choice and response together with this error gives one for each `k`, if
leaving out the other challenges does not raise the error, as `L1Restricts` shows for `l1Error`. -/
def ErrsAtMost (E : D → Fin K → Fin T → ErrorMeasure U Z) (bound : (D → Fin T → PMF (U × R)) → ℝ≥0∞) : Prop :=
  ∀ k j σ, (g.only k).Free σ → (∀ d, σ d j = (g.party d j).state) →
    mean g.chal (fun d => mean (each T (σ d)) fun x =>
        (E d k j).err (((g.party d j).at k).shown fun y => g.acc d (update x j y) k)) ≤ bound σ

end MGame

/-- The `L¹` error of the passes with one challenge is at most the `L¹` error over choice and response. -/
def L1Restricts : Prop :=
  ∀ (U Z : Type) (K : ℕ) (κ : PMF U) (F : U → Fin K × Z → ℝ≥0∞) (k : Fin K),
    l1Error κ (fun u z => F u (k, z)) ≤ l1Error κ F

/-- **Free inputs, with many challenges.** Let party `j` obey a one-party bound `(ρ_j, λ_j)` under each challenge and
each value of the data. Let the error be at most `ε` times the chance of a pass with any challenge, counted for honest
play or for the play at hand, whichever is larger, as in `FreeInputs`. Then `p ≤ K ∏ ρ_j / (1 - λ_j K ε)`. -/
def ManyFreeInputs : Prop :=
  ∀ (D U R Z : Type) (T K : ℕ) (g : MGame D U R Z T K) (E : D → Fin K → Fin T → ErrorMeasure U Z)
    (ρ lam : Fin T → ℝ≥0∞) (ε : ℝ≥0∞), (∀ d k j, OneParty ((g.party d j).at k) (E d k j) (ρ j) (lam j)) →
    (∀ j, lam j * (K * ε) < 1) → g.ErrsAtMost E (fun σ => ε * max g.pass (g.passWith σ)) →
    g.pass ≤ K * ∏ j, ρ j / (1 - lam j * (K * ε))

/-- **One of `K` challenges is a game of one challenge.** Let the error be at most `ε` times the honest pass rate `p`,
whatever the others feed. (This asks more than the premise of `ManyFreeInputs`, since corrupt inputs can raise the pass
rate.) Then the game of some challenge `k` passes at rate `p/K` or more and is key-free within `K ε`. -/
def OneOfMany : Prop :=
  ∀ (D U R Z : Type) (T K : ℕ) [NeZero K] (g : MGame D U R Z T K) (E : D → Fin K → Fin T → ErrorMeasure U Z)
    (ε : ℝ≥0∞), g.ErrsAtMost E (fun _ => ε * g.pass) →
    ∃ k, g.pass ≤ K * (g.only k).pass ∧ (g.only k).KeyFreeWithin (fun d => E d k) (K * ε)

end LowerBounds.Reject.Many
