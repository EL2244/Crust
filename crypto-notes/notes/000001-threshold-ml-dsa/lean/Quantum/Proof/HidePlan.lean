import Quantum.Proof.BridgeParts
import Quantum.Statement.Rules
import Common.OracleGames.Proof.Mean
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The steps of the proof of one-way to hiding

These statements are tools of the proofs, and no claim names them. Core compares two worlds at a classical host, Names
bounds its two weights by naming programs, and GameHide is the bound for a tree that plays the game Hide. -/
noncomputable section
namespace Quantum.Hiding
open Classical Common Matrix MeasureTheory
open scoped ENNReal
variable {Q X N α β σ : Type} {R : Q → Type} {Y : X → Type} {S : Regs}

/-- The squared norm of the part of ψ on the basis states that meet P. -/
def part (P : S.Basis → Prop) (ψ : S.Basis → ℂ) : ℝ≥0∞ := .ofReal (∑ z, if P z then ‖ψ z‖ ^ 2 else 0)
section
variable (h : (x : Q) → σ → PMF (R x × σ)) (val : σ → Prog Q R S.V → S.V)
/-- The weight of the slots whose routine is hit, summed over layers. -/
def hits (hit : σ → Prog Q R S.V → Prop) : Tree S Q R α → (S.Basis → ℂ) → σ → ℝ≥0∞
  | .ret _, _, _ => 0
  | .draw p k, ψ, s => ∑' b, p b * hits hit (k b) ψ s
  | .ask x k, ψ, s => ∑' r, h x s r * hits hit (k r.1) ψ r.2
  | .act _ op k, ψ, s => ∑ o, hits hit (k o) (op o *ᵥ ψ) s
  | .layer l f k, ψ, s => ∑ u ∈ l, part (fun z => hit s (f (z.1 u))) ψ + hits hit k (shift l (fun x => val s (f x)) ψ) s
/-- The weight of the classical calls that are bad. -/
def lost (bad : σ → Q → Prop) : Tree S Q R α → (S.Basis → ℂ) → σ → ℝ≥0∞
  | .ret _, _, _ => 0
  | .draw p k, ψ, s => ∑' b, p b * lost bad (k b) ψ s
  | .ask x k, ψ, s => (if bad s x then .ofReal (mass ψ) else 0) + ∑' r, h x s r * lost bad (k r.1) ψ r.2
  | .act _ op k, ψ, s => ∑ o, lost bad (k o) (op o *ᵥ ψ) s
  | .layer l f k, ψ, s => lost bad k (shift l (fun x => val s (f x)) ψ) s
end
/-- Two worlds from one vector. Both weights are those of world false. -/
def Core : Prop := ∀ (Q α σ : Type) (R : Q → Type) (S : Regs) (t : Tree S Q R α) o ok q d n
  (H : Bool → (x : Q) → σ → PMF (R x × σ)) (val : Bool → σ → Prog Q R S.V → S.V) (bad : σ → Q → Prop)
  (hit : σ → Prog Q R S.V → Prop) (φ : α × σ → ℝ≥0∞) ψ s (lam : ℝ) (b : Bool), t.Caps o ok q d n → 0 < lam →
  (∀ y, φ y ≤ 1) → (∀ s x, ¬ bad s x → H true x s = H false x s) → (∀ s f, ok f → ¬ hit s f → val true s f = val false s f) →
  t.form (H b) (val b) φ ψ s ≤ .ofReal (1 + lam) * (t.form (H !b) (val !b) φ ψ s + lost (H false) (val false) bad t ψ s) +
    .ofReal (1 + 1 / lam) * (4 * d * hits (H false) (val false) hit t ψ s)

/-- The law of a measured basis state, as an act with the projections on basis states would give it. -/
def measured (ψ : S.Basis → ℂ) : PMF (Option S.Basis) :=
  let w : Option S.Basis → ℝ≥0∞ := fun z => z.elim 0 fun z => .ofReal (‖ψ z‖ ^ 2 / mass ψ)
  if h : ∑ z, w z = 1 then PMF.ofFintype w h else PMF.pure none
/-- Runs the shadow to the layer of the slot number c, measures, and goes on by pick on that slot's routine. -/
def atSlot (pick : Prog Q R S.V → Prog Q R (Option N)) : Tree S Q R α → (S.Basis → ℂ) → ℕ → Prog Q R (Option N)
  | .ret _, _, _ => .ret none
  | .draw p k, ψ, c => .draw p fun b => atSlot pick (k b) ψ c
  | .ask x k, ψ, c => .ask x fun r => atSlot pick (k r) ψ c
  | .act _ op k, ψ, c => .draw (born op ψ) fun o => atSlot pick (k o) (op o *ᵥ ψ) c
  | .layer l f k, ψ, c => if hc : c < l.card then
        .draw (measured ψ) fun z => z.elim (.ret none) fun z => pick (f (z.1 (l.equivFin.symm ⟨c, hc⟩)))
      else every f >>= fun v => atSlot pick k (shift l v ψ) (c - l.card)
/-- Runs the shadow to the classical call number c among those that o marks, and names it. -/
def atCall (o : Q → Bool) (name : Q → Option N) : Tree S Q R α → (S.Basis → ℂ) → ℕ → Prog Q R (Option N)
  | .ret _, _, _ => .ret none
  | .draw p k, ψ, c => .draw p fun b => atCall o name (k b) ψ c
  | .ask x k, ψ, c => if o x ∧ c = 0 then .ret (name x) else .ask x fun r => atCall o name (k r) ψ (c - (o x).toNat)
  | .act _ op k, ψ, c => .draw (born op ψ) fun i => atCall o name (k i) (op i *ᵥ ψ) c
  | .layer l f k, ψ, c => every f >>= fun v => atCall o name k (shift l v ψ) c
/-- Each weight is at most the sum of the means of naming programs, where χ scores a name in a state. -/
def Names : Prop := ∀ (Q N α σ : Type) (R : Q → Type) (S : Regs) (t : Tree S Q R α) o ok q d n
  (h : (x : Q) → σ → PMF (R x × σ)) (val : σ → Prog Q R S.V → S.V) (χ : Option N × σ → ℝ≥0∞) ψ s, t.Caps o ok q d n →
  (∀ f s, ok f → lawWith h f s = .pure (val s f, s)) →
  (∀ (hit : σ → Prog Q R S.V → Prop) (J : ℕ) (pick : ℕ → Prog Q R S.V → Prog Q R (Option N)),
    (∀ s f, ok f → hit s f → 1 ≤ ∑ i ∈ Finset.range J, mean h (pick i f) s χ) →
    hits h val hit t ψ s ≤ ∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J, mean h (atSlot (pick i) t ψ c) s χ * .ofReal (mass ψ)) ∧
  ∀ (bad : σ → Q → Prop) (name : Q → Option N), (∀ s x, bad s x → o x ∧ 1 ≤ χ (name x, s)) →
    lost h val bad t ψ s ≤ ∑ c ∈ Finset.range n, mean h (atCall o name t ψ c) s χ * .ofReal (mass ψ)
/-- Tables drawn as they are read have the law of tables drawn whole, for any types of values. -/
def Tables : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)),
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (val : Ω → (z : Z) → V z),
    (∀ g z, val g z ∈ (ν z).support) ∧ ∀ (α : Type) (p : Prog Z V α) (φ : α → ℝ≥0∞),
      (Measurable fun g => avg (fixed (val g) p) φ) ∧ avg (lazy ν p fun _ => none) φ = ∫⁻ g, avg (fixed (val g) p) φ ∂μ
/-- The routine makes asks alone, and on each path its points have at most j stems outside l. -/
def Few (stem : X → X) : Hide.Player R Y β → List X → ℕ → Prop
  | .ask (.ask p) f, l, j => if stem p ∈ l then ∀ r, Few stem (f r) l j else 0 < j ∧ ∀ r, Few stem (f r) (stem p :: l) (j - 1)
  | .ret _, _, _ => True
  | _, _, _ => False
/-- Near in linear form. It passes to means. -/
def Linear (left right x2 e : ℝ) : Prop := ∀ lam : ℝ, 0 < lam → left ≤ (1 + lam) * (right + e) + (1 + 1 / lam) * x2
def LinearNear : Prop := ∀ left right x2 e : ℝ, 0 ≤ right + e → 0 ≤ x2 → Linear left right x2 e → Near left right √x2 e
/-- The bound for a tree that plays Hide, with J stems a routine and N classical calls of the oracle, both ways. -/
def GameHide : Prop := ∀ (Q X α : Type) (R : Q → Type) (Y : X → Type) (S : Regs)
  (t : Tree S (Hide.Call Q X) (Hide.Call.Reply R Y) α) ψ (stem : X → X) (J q d N : ℕ) (μ : ℝ), mass ψ = 1 →
  t.Caps (fun c => !c matches .send _) (Few stem · [] J) q d N →
  ∀ (Z : Type) (V : Z → Type) (C : Hide.Host R Y V) out, C.Ok → (∀ s p, C.hit s (stem p) = C.hit s p) → Hide.Hidden C μ → ∀ b,
    Linear (Hide.chance C b (t.shadow ψ) out) (Hide.chance C (!b) (t.shadow ψ) out) (4 * (J * d * q * μ)) (N * μ)
/-- The bound for a tree that plays Search at one value w. Routines make at most J calls, none of them a look. -/
def GameSearch : Prop := ∀ (X Z : Type) (Y : X → Type) (V : Z → Type) (Γ : Search.Game Unit V Y) (ε : ℝ) (S : Regs)
  (t : Tree S (Search.Call Z X) (Search.Call.Reply V Y) Unit) ψ (J q d N : ℕ), 0 ≤ ε → mass ψ = 1 →
  Γ.Ok (fun _ => .ofReal ε) → t.Caps (fun c => !c matches .other _) (Law.Plain (fun c => !c matches .look _) · J) q d N →
  Search.chance Γ (fun _ => t.shadow ψ) ≤ .ofReal ((√(N * ε) + 2 * √(J * d * q * ε)) ^ 2)
end Quantum.Hiding
