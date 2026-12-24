import Common.KeyOnly.Statement.Released
import Common.Ladder.Statement.Interleave
/-! # How a design meets the premises: stages between hosts

The premises `Close` and `CloseStrict` compare two hosts with no oracle, for every environment. A proof passes from one to
the other through hybrid hosts. The claims here say that such steps stack, that independent units give a step by Rényi
divergence, and that a verdict which stays hidden until the release gives a step with the factor `1/π₀`. A moment of
order `a` is the sum of `p^a p'^(1-a)`, the power `a - 1` of the exponential of the divergence. -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Ladder
open scoped ENNReal
variable {Q α τ τ' : Type} {R : Q → Type}

/-- A host with a start and an event on the result and the last state. -/
structure Run (R : Q → Type) (α : Type) where
  (τ : Type) (host : (x : Q) → τ → PMF (R x × τ)) (start : τ) (event : α × τ → Prop)
/-- The probability of the event beside the environment `D`. -/
def Run.odds (H : Run R α) (D : Prog Q R α) : ℝ := ((lawWith H.host D H.start).toOuterMeasure {r | H.event r}).toReal
/-- For every environment, `Φ` bounds the first run by the second. -/
def Bounded (H H' : Run R α) (Φ : ℝ → ℝ) : Prop := ∀ D, H.odds D ≤ Φ (H'.odds D)
/-- The two premises are such bounds, and bounds by chains of stages stack. -/
def Stacks : Prop :=
  (∀ (F : Signer) C good Φ, Close F C good Φ ↔ ∀ ball k, good k →
    Bounded ⟨_, detached F C ball k, (F.start, 0), fun r => r.1 ∧ F.valid r.2.1⟩
      ⟨_, fun x s => fixed ball (F.sim k.pub x s), F.simStart, fun r => r.1⟩ Φ) ∧
  (∀ (F : Signer) C (X : Sparing F) excused good Φ, CloseStrict C X excused good Φ ↔ ∀ ball k, good k →
    Bounded (α := Prop × Bytes × High)
      ⟨_, detached F C ball k, (F.start, 0), fun r => r.1.1 ∧ F.valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2⟩
      ⟨_, spared C X ball k.pub, (X.start, 0, []), fun r => r.1.1 ∧ r.1.2 ∉ r.2.2.2⟩ Φ) ∧
  ∀ (Q α : Type) (R : Q → Type) (H H' H'' : Run R α) l l', (∀ s ∈ l, Stage.Ok s) →
    Bounded H H' (chain l) → Bounded H' H'' (chain l') → Bounded H H'' (chain (l ++ l'))

/-! ## Independent units -/
section Units
variable {ι ρ : Type} {U σ : ι → Type} {V : (i : ι) → U i → Type}
/-- A public program `route`, with a state of its own, answers each call by calls to independent units. -/
def routed (route : (x : Q) → ρ → Prog (Σ i, U i) (fun y => V y.1 y.2) (R x × ρ))
    (h : (i : ι) → (y : U i) → σ i → PMF (V i y × σ i)) (x : Q) (s : ρ × ((i : ι) → σ i)) : PMF (R x × ρ × ((i : ι) → σ i)) :=
  (lawWith (joint h) (route x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
end Units
/-- **Units give a stage.** Each real unit shows a reply that is not `fine` with probability at most `ε i`, and on fine
replies it lies within the Rényi moment `r i` of its simulation. The event reads the router's state and no unit's. -/
def Units : Prop := ∀ (Q α ι ρ : Type) (R : Q → Type) [Fintype ι] (U σ σ' : ι → Type) (V : (i : ι) → U i → Type)
  (route : (x : Q) → ρ → Prog (Σ i, U i) (fun y => V y.1 y.2) (R x × ρ)) (h : (i : ι) → (y : U i) → σ i → PMF (V i y × σ i))
  (h' : (i : ι) → (y : U i) → σ' i → PMF (V i y × σ' i)) (t : ρ) s s' (E : α × ρ → Prop)
  (fine : (i : ι) → (y : U i) → V i y → Prop) (a : ℝ) (r ε : ι → ℝ), 1 < a → (∀ i, 0 < r i) → (∀ i, 0 ≤ ε i) →
  (∀ i u, NoDraw u → renyiOn {l | ∀ e ∈ l, fine i e.1 e.2} a (transcript (h i) (s i) u) (transcript (h' i) (s' i) u) ≤
    .ofReal (r i)) →
  (∀ i u, (transcript (h i) (s i) u).toOuterMeasure {l | ∃ e ∈ l, ¬ fine i e.1 e.2} ≤ .ofReal (ε i)) →
  let stage : Stage := ⟨(∏ i, r i) ^ (1 / a), 1 - 1 / a, ∑ i, ε i⟩
  stage.Ok ∧ Bounded ⟨_, routed route h, (t, s), fun y => E (y.1, y.2.1)⟩ ⟨_, routed route h', (t, s'), fun y => E (y.1, y.2.1)⟩
    (chain [stage])

/-! ## Hidden verdicts -/
/-- The host `G` draws late what the host `H` draws early. Given the state `u` of `G`, the state of `H` has the distribution
`κ u`. The weights `c` pay for steps where the two views differ by a factor, and are all 1 if they have one law. -/
def Defers {υ : Type} (G : (x : Q) → υ → PMF (R x × υ)) (H : (x : Q) → τ → PMF (R x × τ)) (κ : υ → PMF τ)
    (c : υ → ℝ≥0∞) : Prop := (∀ u, 1 ≤ c u) ∧ ∀ x u (φ : R x × τ → ℝ≥0∞),
  mean (G x u) (fun r => c r.2 * mean (κ r.2) fun t => φ (r.1, t)) ≤ c u * mean (κ u) fun t => mean (H x t) φ
/-- **A hidden verdict gives a stage.** Whenever the first event holds (a win with no release), the second (a win at a
point that was not written) has conditional probability at least `π₀`, off an event `clash` of probability at most `δ`, such
as two attempts at one point. -/
def Hidden : Prop := ∀ (Q α : Type) (R : Q → Type) (G H : Run R α) (κ : G.τ → PMF H.τ) c (clash : G.τ → Prop) (π₀ c₀ δ : ℝ),
  0 < π₀ → 0 < c₀ → 0 ≤ δ → Defers G.host H.host κ c → κ G.start = pure H.start → c G.start ≤ .ofReal c₀ →
  (∀ a u, G.event (a, u) → ¬ clash u → .ofReal π₀ ≤ (κ u).toOuterMeasure {t | H.event (a, t)}) →
  (∀ D : Prog Q R α, (lawWith G.host D G.start).toOuterMeasure {r | clash r.2} ≤ .ofReal δ) →
  let stage : Stage := ⟨c₀ / π₀, 1, δ⟩
  stage.Ok ∧ Bounded G H (chain [stage])
/-- Independent verdicts: if at most one pending attempt sits at the point `e`, then no attempt at `e` passes with
probability at least `π₀`. -/
def Pending : Prop := ∀ (P : Type) (n : ℕ) (point : Fin n → P) (coin : Fin n → PMF Bool) (π₀ : ℝ≥0∞) (e : P), π₀ ≤ 1 →
  (∀ i, π₀ ≤ coin i false) → (∀ i j, point i = e → point j = e → i = j) →
  π₀ ≤ (each n coin).toOuterMeasure {b | ∀ i, b i → point i ≠ e}
end Common.KeyOnly
