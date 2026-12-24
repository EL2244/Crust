import LowerBounds.Rounds.Statement.Search
/-! # Many prepared commitments do not help cheaply

A protocol may prepare many commitments before the message and let the request, a later round or anything else pick the
one at which the signature ends. If the coalition holds all `K'` of them in the clear, it draws one at random and lists it
with one call. That gives the birthday search one class and a chance `p / K'` to end on the list. So level 192 needs
`K' / p` above $2^{77.3}$, whatever picks the index and in any number of rounds.

The commitments are a part of the coalition's view, which the forger only reads. The view is any function of the coins,
so the claim has content when the coalition holds each commitment, or computes it from its index by cheap work. A hash that binds a commitment does not
put it there, so commit, then open is outside the claim. As everywhere in the row model of `Statement/Search`, `Q` is a
number that Lean does not tie to the protocol: the claim speaks of protocols whose set-up and session make at most `Q`
calls. The section number is that of `proofs/lower-bounds/rounds.md`. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle
variable {Ω V M W Y C Z : Type} {K' : ℕ}

/-- The scheme beside a uniform index, which the coalition draws and no honest party sees. -/
def Scheme.withIndex (S : Scheme Ω V M W Y C Z) (K' : ℕ) : Scheme (Ω × Fin K') (V × Fin K') M W Y C Z where
  view x := (S.view x.1, x.2)
  fmt v := S.fmt v.1
  session x := S.session x.1

/-- The lister that names the commitment at the drawn index, with one call. -/
def prepared (v : (V × (Fin K' → W)) × Fin K') (_ : M) : Tree Unit W Y (List (W × Y)) :=
  .ask () (v.1.2 v.2) fun y => .ret [(v.1.2 v.2, y)]

/-- The plain conversion with one class: that commitment, which is its own target. -/
def plainAt : Convert ((V × (Fin K' → W)) × Fin K') W C Z Unit where
  cls v w := if w = v.1.2 v.2 then some () else none
  target v _ := v.1.2 v.2
  φ _ _ := Equiv.refl _
  conv _ σ := σ.2

/-- **Many prepared commitments (section 12).** Let the coalition's view hold `K'` commitments, let a session on each
message sign at one of them with chance at least `p`, and let `Q` bound the calls of set-up and session. Then the birthday
forger that lists a uniform one of them costs under $2^{192}$ calls for each success at ML-DSA-65, unless
$(K'/p)^2 \gt 2^{154.6}$. -/
def ManyPrepared : Prop :=
  ∀ (Ω V M W Y C Z : Type) [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W] [Fintype Y] [Nonempty Y] (K' Q : ℕ)
    (S : Scheme Ω (V × (Fin K' → W)) M W Y C Z) (p : ℝ),
    let B := ballSize 49
    let m := requests 1 1 1 B
    let m' := targets 1 1 1 B
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') →
    (∀ v, (S.fmt v).Balanced (0.999 / B) (1.001 / B)) → 0 < K' → Q ≤ 2 ^ 100 → 0 < p →
    (∀ ν, p ≤ pr fun x : Ω × (W → Y) =>
      ∃ i, (S.fmt (S.view x.1)).Lands x.2 (S.session x.1 ν x.2) ((S.view x.1).2 i)) →
    (K' / p) ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) →
    ∃ Λ : Lister (S.withIndex K') 1 1, Λ.prog = prepared ∧
      (Q + m * 1 + m' : ℝ) < 2 ^ 192 * success Λ (plainAt (C := C) (Z := Z)) μ μ'

end LowerBounds.Rounds
