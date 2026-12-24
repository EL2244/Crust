import Sylvanite.Proof.Math.Passwords.ToolsDefs
/-! The one fact about an effect from which the hiding laws follow. -/
open ENNReal MeasureTheory
namespace Sylvanite.Pw
variable {O : Type} [Fintype O] [Nonempty O] (ef : Effect O) {I α : Type}

/-- Operations and classical queries, each naming the oracle that it reads. -/
abbrev ISig (I : Type) := (ef.E × I) ⊕ (X × I)
abbrev IAns : ISig ef I → Type := SumR (fun e => ef.RE e.1) fun x => RX O x.1

noncomputable def stepJ (Ω : I → ∀ x, RX O x) : ∀ q : ISig ef I, ef.τ → PMF (IAns ef q × ef.τ)
  | .inl e, t => (ef.impl e.1 t).eval (Ω e.2)
  | .inr x, t => PMF.pure (Ω x.2 x.1, t)

/-- The inputs that a call looks at, given those of the operations. -/
noncomputable def looks (peek : ef.E → ef.τ → PMF (List X)) : ISig ef I → ef.τ → PMF (List X)
  | .inl e, t => peek e.1 t
  | .inr x, _ => PMF.pure [x.1]

def ISig.idx : ISig ef I → I := Sum.elim Prod.snd Prod.snd

open Classical in
/-- The expected number of inputs looked at in `S`, along the run under `Ω`. -/
noncomputable def totJ (peek : ef.E → ef.τ → PMF (List X)) (S : I → X → Prop) (Ω : I → ∀ x, RX O x) :
    Comp (ISig ef I) (IAns ef) α → ef.τ → ℝ≥0∞
  | .pure _, _ => 0
  | .query q k, t => Ex (looks ef peek q t) (fun l => (l.countP fun x => S (ISig.idx ef q) x : ℕ)) +
      Ex (stepJ ef Ω q t) fun o => totJ peek S Ω (k o.1) o.2
  | .sample p k, t => Ex p fun b => totJ peek S Ω (k b) t

/-- Oracles that differ only on `S`: `f T τ a` bounds a probability whose value under the other oracles is `a`,
where `τ` is the weight on `S` under `Ω'` and `T` bounds the cost of the calls for which `S` is not empty. -/
def Effect.Peeks (f : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∃ peek : ef.E → ef.τ → PMF (List X), (∀ e t, ∀ l ∈ (peek e t).support, l.length ≤ ef.cost e) ∧
    ∀ {I α : Type} (Ω Ω' : I → ∀ x, RX O x) (S : I → X → Prop) (w : ISig ef I → ℕ)
      (_ : ∀ i x, ¬ S i x → Ω i x = Ω' i x)
      (_ : ∀ q, (∀ x, ¬ S (ISig.idx ef q) x) ∨ Sum.elim (fun e => ef.cost e.1) (fun _ => 1) q ≤ w q)
      (c : Comp (ISig ef I) (IAns ef) α) (T : ℕ) (_ : c.Cost w T) (E : α → Prop),
      let a := Pr (c.run (stepJ ef Ω) ef.t₀) fun o => E o.1
      let a' := Pr (c.run (stepJ ef Ω') ef.t₀) fun o => E o.1
      a ≤ f T (totJ ef peek S Ω' c ef.t₀) a' ∧ a' ≤ f T (totJ ef peek S Ω' c ef.t₀) a

/-- The bound is monotone, its average is at most its value at the averages, and it adds at most `g` to a
probability. -/
structure Concave (f : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (g : ℕ → ℝ≥0∞ → ℝ≥0∞) : Prop where
  mono : ∀ T {τ τ' a a'}, τ ≤ τ' → a ≤ a' → f T τ a ≤ f T τ' a'
  avg : ∀ T {Ω : Type} {_ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {τ a : Ω → ℝ≥0∞}, Measurable τ → Measurable a →
    ∫⁻ ω, f T (τ ω) (a ω) ∂μ ≤ f T (∫⁻ ω, τ ω ∂μ) (∫⁻ ω, a ω ∂μ)
  le : ∀ T τ a, a ≤ 1 → min 1 (f T τ a) ≤ a + g T τ

/-! The search laws when everything but the hash function is fixed. -/

/-- Operations with the values that they read at the points, and queries to the hash function. -/
abbrev HSig := (ef.E × (Final.Uc.Point → O)) ⊕ Final.Bytes
abbrev HAns : HSig ef → Type := SumR (fun e => ef.RE e.1) H

def atPoints (φ : Final.Uc.Point → O) : ∀ x : X, Comp Final.Bytes H (RX O x)
  | .inl s => Comp.ask (R := H) s
  | .inr p => .pure (φ p)

def hlower : ∀ q : HSig ef, ef.τ → Comp Final.Bytes H (HAns ef q × ef.τ)
  | .inl e, t => (ef.impl e.1 t).subst (atPoints e.2)
  | .inr s, t => (·, t) <$> Comp.ask (R := H) s

noncomputable def hrun (c : Comp (HSig ef) (HAns ef) α) : PMF α :=
  out (unif H) (Prod.fst <$> c.sim (hlower ef) ef.t₀) []

def hblk (s : Final.Bytes) : Comp (HSig ef) (HAns ef) Block := Comp.ask (R := HAns ef) (.inr s)

structure HLaws (L : Loss) : Prop where
  coll : ∀ (c : Comp (HSig ef) (HAns ef) (Final.Bytes × Final.Bytes)) (T : ℕ),
    c.Cost (Sum.elim (fun e => ef.cost e.1) fun _ => 1) T →
    hrun ef (do
      let s ← c
      let b ← hblk ef s.1
      let b' ← hblk ef s.2
      pure (decide (s.1 ≠ s.2 ∧ first num(digestBytes) b = first num(digestBytes) b'))) true ≤ L.coll T
  search : ∀ (good : Final.Bytes → Block → Prop) (lam : ℝ≥0∞)
    (_ : ∀ s, Pr (PMF.uniformOfFintype Block) (good s) ≤ lam)
    (c : Comp (HSig ef) (HAns ef) Final.Bytes) (T : ℕ),
    c.Cost (Sum.elim (fun e => ef.cost e.1) fun _ => 1) T →
    Pr (hrun ef (do let s ← c; let b ← hblk ef s; pure (s, b))) (fun o => good o.1 o.2) ≤ L.search T lam

end Sylvanite.Pw
