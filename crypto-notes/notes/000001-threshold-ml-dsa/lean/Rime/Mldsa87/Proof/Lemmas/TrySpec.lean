import Rime.Mldsa87.Proof.Lemmas.Spec
/-! # The opening sampler: one try on exact tables

A try draws the first part of a nonce, passes with a chance in proportion to the product of exact tables, and then
draws digits and the second part at each coordinate, given the cell. Rounding and cost are no part of this module. -/
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical
open scoped ENNReal
open Rime.Lemmas.Binding (Ex ind)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF cellLaw)
open Rime.Lemmas.Hybrids (coin cond)
open Rime.Lemmas.GaussianHints (Flat)
open Rime.Lemmas.OneRound.Tok (unif)

/-- The law of the first part with its image, the law of each coordinate of the second part, the gadget's value on the
digits, the cell at each coordinate, a bound top on each table, and a thinning. -/
structure Tables (Ω E Z N V : Type) where
  P₁ : PMF Ω
  img : Ω → N → Z
  P₂ : N → PMF E
  val : E → Z
  gad : N → V → Z
  inCell : N → Z → Prop
  top : N → ℝ
  thin : ℝ
namespace Tables
variable {Ω E Z N V D : Type} [Inhabited E] [AddCommGroup Z] [Fintype N] [DecidableEq N] [Fintype V] [Inhabited V]
  (T : Tables Ω E Z N V)
/-- The digits and the value put y into the cell at coordinate n. -/
def Hits (n : N) (y : Z) (p : V × E) : Prop := T.inCell n (y + T.val p.2 - T.gad n p.1)
/-- The chance of a hit under uniform digits and the law of the second part. -/
def table (n : N) (y : Z) : ℝ≥0∞ := Ex (prodPMF (unif V) (T.P₂ n)) fun p => ind (T.Hits n y p)
/-- One try. -/
def once : PMF (Option ((N → V) × Ω × (N → E))) := T.P₁.bind fun r =>
  (coin (ENNReal.ofReal T.thin * ∏ n, T.table n (T.img r n) / ENNReal.ofReal (T.top n))).bind fun pass =>
    if pass then (piPMF fun n => Hybrids.cond (prodPMF (unif V) (T.P₂ n)) (T.Hits n (T.img r n))).map
      fun p => some (fun n => (p n).1, r, fun n => (p n).2) else PMF.pure none
/-- The thinning is a chance, and each top bounds its table. -/
def Bounded : Prop := 0 ≤ T.thin ∧ T.thin ≤ 1 ∧ ∀ n, 0 < T.top n ∧ ∀ y, T.table n y ≤ ENNReal.ofReal (T.top n)
def whole : PMF (Ω × (N → E)) := prodPMF T.P₁ (piPMF T.P₂)
def image (r : Ω × (N → E)) : N → Z := fun n => T.img r.1 n + T.val (r.2 n)
end Tables
/-- A try succeeds on a triple with a weight in proportion to the law of the nonce on the cell. -/
def Tries : Prop := ∀ (Ω E Z N V : Type) [Inhabited E] [AddCommGroup Z] [Fintype N] [DecidableEq N] [Fintype V]
  [Inhabited V] (T : Tables Ω E Z N V), T.Bounded → ∀ v r, T.once (some (v, r)) =
    ENNReal.ofReal (T.thin / ∏ n, T.top n) *
      (unif (N → V) v * T.whole r * ind (∀ n, T.inCell n (T.image r n - T.gad n (v n))))
/-- The cut on k tries is within ep (1 + 64 k) of the ideal law in total variation, if the images are flat within the
factor exp ep. -/
def Served : Prop := ∀ (Ω E Z N V D : Type) [Inhabited Ω] [Inhabited E] [AddCommGroup Z] [Fintype Z] [Fintype N]
  [DecidableEq N] [Fintype V] [Inhabited V] (T : Tables Ω E Z N V) (Round : (N → Z) → D) (d : D) (φ ep : ℝ) (k : ℕ),
  T.Bounded → (∀ x, Round x = d ↔ ∀ n, T.inCell n (x n)) → Flat T.whole T.image (expo ep) →
  let s₀ := T.thin * (cellLaw Round d).toReal / ∏ n, T.top n
  s₀ ≤ 15 / 16 → (1 - s₀) ^ k ≤ φ → φ ≤ 1 / 2 → 0 ≤ ep → 32 * k * ep ≤ 1 →
  Rime.tv (late T.whole (fun r v => Round fun n => T.image r n - T.gad n (v n)) φ d) (cut T.once (unif _) s₀ φ k) ≤
    ENNReal.ofReal (ep * (1 + 64 * k))
end Rime.Lemmas.OneRound.Lat
