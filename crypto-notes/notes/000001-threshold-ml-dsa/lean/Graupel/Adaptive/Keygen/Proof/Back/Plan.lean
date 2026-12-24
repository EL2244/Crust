import Graupel.Adaptive.Keygen.Statement.Lower
import Graupel.Adaptive.Keygen.Proof.Plan
import Graupel.Adaptive.Keys.Proof.SignEnds
/-! # The way back: the steps below the ideal key generation, and the laws -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Common.Lattice Graupel.Falls Graupel.Proof
open Common (Game)
open Graupel.Keygen.Whole (Made Place Digit Halves Draw Public Tuple Ideal Narrow group prepare bar tuple)
open Graupel.Tamper (Named)
open scoped ENNReal
variable (rel : Bool)

/-! ## Games -/
/-- The simulated game in which r is drawn on the grid and moved by the change. -/
def gridded (X : Sign.Given → Prog _ (Named Sign.InReply IdealKeygen.Drift) Sign.Output) : ℝ :=
  if rel then IdealKeygen.plain.chance X else (After.Opened.plain After.Opened.offset).chance X
/-- The chance in judge for the layer toRows around S. -/
def judged (s : Pair) (a : Halves) (rows : IdealKeygen.Choice → Gamma → PMF Halves) (S : After.Caller After.ideal) : ℝ≥0∞ :=
  .ofReal ((judge rel).chance (fresh ((toRows s a rows).run S)))
/-- Dummy secrets whose key bit is 1. -/
def dummies : PMF Made := do pure ⟨← partsOf sparseTernary, ← coefficientsOf ternary, ← each 5 fun _ => lockSecret, ← keyed⟩
def factor : ℝ := if rel then 2 ^ (1.21 : ℝ) else 1

/-! ## Steps -/
/-- The bound after the ideal key generation holds with each bound on the simulated game in place of the key-only term. -/
def Reaches : Prop := ∀ T N (E : Evaluator) (F : Primitives E) (c : Count) (B : After.Adversary After.ideal F T N) ε qH M core,
  1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → IdealKeygen.Correct E ε → After.Bounded F T N B qH M → let S := After.central F T N B
  gridded c.late ((After.toStatic After.drawn).run (After.freshBlocks After.drawn S)) ≤ core →
  after T N F c B ≤ bound (calls qH M) ε (After.advCollision F T N B + calls qH M / 2 ^ 256)
    (After.Ideal.table c.late S + After.advGenerator c.late After.drawn S + After.advLock c.late After.drawn S) core
/-- Lemma 7: from the grid back to a coset. -/
def Rounds : Prop := ∀ rel (S : After.Caller After.ideal) s,
  .ofReal (gridded rel ((After.toStatic After.drawn).run (After.freshBlocks After.drawn S))) ≤
    .ofReal (2 ^ (-158 : ℝ)) + .ofReal (2 ^ (0.0001 : ℝ)) * mean (unif Halves) fun a => judged rel s a (fun _ _ => unif _) S
/-- The table gets true rows on dummy secrets. -/
def Tables : Prop := ∀ rel (S : After.Caller After.ideal),
  (mean keyed fun s => mean (unif Halves) fun a => judged rel s a (fun _ _ => unif _) S) ≤
    .ofReal (advantage IdealKeygen.circular (toCircular rel S) + advantage IdealKeygen.openingLwe (toOpening rel S)) +
      mean dummies fun κ => mean (unif Halves) fun a => judged rel κ.s a (trueRows κ a) S
/-- A short vector r: entries of at most 64, and a move. -/
def Slight (r : Fin 128 → ℝ) : Prop := ∃ (u : Fin 128 → ℝ) (d : Tamper.Near), (∀ k, |u k| ≤ 64) ∧ r = fun k => u k + d.1 k
/-- The game judge ends in key-only forgery. -/
def Ends : Prop := ∀ rel X (n : ℕ), (∀ i, Law.Calls (onBelow Sign.Call.isOra) (X i) n) → (∀ i, Leaves Key.Hinted (X i)) → n ≤ 2 ^ 256 →
  (∀ i, Law.Calls (Sum.elim (fun _ => false) fun r => decide (¬ Slight r)) (X i) 0) →
  (judge rel).chance X ≤ factor rel * World.rom.nma65 true ((toForger rel).run X) + 2 ^ (-197 : ℝ)
/-- A win beside a norm bit 0. -/
def Long : Prop := ∀ rel (S : After.Caller After.ideal) (n : ℕ), (∀ i, Law.Calls (fun _ => true) (S i) n) →
  (∀ i, Leaves Key.Hinted (S i)) → n ≤ 2 ^ 256 →
  (mean dummies fun κ => ind (κ.bit 0 ≠ 1) * mean (unif Halves) fun a => judged rel κ.s a (trueRows κ a) S) ≤
    .ofReal ((longRate + 2 ^ (-20 : ℝ)) * (factor rel * World.rom.nma65 true (toLong rel S) + 2 ^ (-197 : ℝ)))
/-- At most T - 1 shares are shown, so they may be those of a sharing of any value. -/
def Eager : Prop := ∀ T N (E : Evaluator) (F : Primitives E) (B : After.Adversary After.ideal F T N)
  (Γ : Game (After.Public Graupel.engine) (After.Signing After.ideal) Sign.Output) ok, 1 ≤ T → T ≤ 128 →
  .ofReal (Γ.chance (After.central F T N B)) = mean (sharing T ok) fun x => .ofReal (Γ.chance (central F T N x B))
/-- The tails of the dummy secrets. -/
def Tails : Prop := mean dummies (fun κ => ind (κ.bit 0 = 1 ∧ ¬ (κ.bit = 1 ∧ Keygen.Whole.Bounded κ.value))) ≤ .ofReal (2 ^ (-136 : ℝ)) ∧
  ∀ φ : Made → ℝ≥0∞, mean dummies (fun κ => ind (κ.bit = 1) * φ κ) ≤ mean (given Made.law (·.bit = 1)) φ

/-! ## The two laws, backwards -/
/-- The law ideal of the static proof, with no cut on Γ. -/
def loose (P : Public) (x : Place → ℤ) : PMF Ideal := do
  let p ← prepare P
  let Γ ← each 128 fun k => gauss 2 (bar x k + p.centre k)
  let w ← p.seeds.bind fun v => (each 3 fun _ => partsOf (gauss 3.2)).map fun e b => v b + partsMul tp (e b)
  pure ⟨p, Γ, ← indep fun g : Keygen.Whole.Group => if g.Seed then pure 0 else partsOf (gauss 3.2), w⟩
/-- The digits of the weighted sum on δ, and the draws that give the digit sums on x plus these digits from the values x + δ. -/
def digitsOn (P : Public) (δ : Place → ℤ) (d : Digit) : ℤ :=
  Keygen.Checks.digit (∑ p, d.1.weight P.table P.bits P.weights (.secret p) * δ p).valMinAbs d.2
def lessened (P : Public) (δ : Place → ℤ) (f : Draw) : Draw :=
  { f with n := fun d => f.n d + digitsOn P δ d - ∑ p, P.digits d (.secret p) * δ p }
def Laws : Prop := ∀ P x (δ : Place → ℤ) (φ : Tuple → ℝ≥0∞), Narrow P.bits → Keygen.Whole.Bounded x →
  (∀ p, (∀ i, p ≠ .s2 i) → δ p = 0) → (∀ p, 2 * |δ p| ≤ q) → (∀ X, φ X ≤ 1) →
  mean (loose P x) (fun I => φ I.tuple) ≤ .ofReal (2 ^ (-139 : ℝ)) + .ofReal (Real.exp (2 ^ (-60 : ℝ))) *
    (.ofReal (Real.exp (640 * 2 ^ (-11.7 : ℝ))) * mean Draw.exact fun f => φ (tuple P (x + δ) (lessened P δ f))) ^ (639 / 640 : ℝ)
end Graupel.Adaptive.Keygen.Back
