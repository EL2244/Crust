import Rime.Model.Functions
import Rime.Proof.Lemmas.Gaussian.HintDefs2
/-! # Rime: the laws that the figures of rejection speak of -/
open Common Rime.Lemmas
noncomputable section
namespace Rime.Constants
open Classical Finset
open scoped ENNReal
variable {α : Type}
def moment (a : ℝ) (p q : PMF α) : ℝ≥0∞ := ∑' x, p x ^ a * q x ^ (1 - a)
/-- The probability of the event E under p. -/
def chance (p : PMF α) (E : α → Prop) : ℝ≥0∞ := p.toOuterMeasure {x | E x}
def avg (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' x, p x * f x
def Within (e : ℝ≥0∞) (p q : PMF α) : Prop := ∀ x, p x ≤ e * q x ∧ q x ≤ e * p x
/-- A centre with real coefficients, for both parts of a vector. -/
abbrev RealPair := Vec 5 ℝ × Vec 6 ℝ
/-- The discrete Gaussian with the deviations s₁ and s₂ in the two parts, around the real centre m. -/
def gaussAt (s₁ s₂ : ℝ) (m : RealPair) : PMF Pair :=
  do pure (← each _ fun i => gauss s₁ (m.1 i), ← each _ fun i => gauss s₂ (m.2 i))
/-- The discrete Gaussian around m with the variances 32 h V and h V in the two parts. At h = 1 and m = 0 it is the exact
law of a nonce, and in general it stands for a sum of h nonces. -/
def wide (h V : ℕ) (m : RealPair) : PMF Pair := gaussAt √(h * (32 * V)) √(h * V) m
/-- The law p given that the image under A is w. -/
def onCoset (A : Mat) (p : PMF Pair) (w : Vec 6 Fq) : PMF Pair := given p (Common.image A · = w)
/-- The matrix smooths: at the deviations 1,183 √32 and 1,183 the Gaussian mass of the dual lattice off zero is at most
2^-110. -/
def Good (A : Mat) : Prop := GaussianHints.Good (Ring.Abar (k := 6) (l := 5) A) (Ring.blk 6 5 (√32 * 1183) 1183) (2 ^ (-110 : ℤ))
/-- The answers of FIPS 204's hash at the inputs of 48 bytes. -/
abbrev Table := B 48 → Out
/-- The challenge at a uniform input of 48 bytes. -/
def drawn (g : Table) : PMF Challenge := (unif (B 48)).map fun x => sampleInBall (g x)
/-- The table spreads challenges evenly: no challenge of weight 49 has more than 1 + 2^-74 times the uniform chance, and
the stream runs out with chance at most 2^-74. -/
def EvenTable (g : Table) : Prop := (∀ c : Challenge, #{k | c k ≠ 0} = 49 → drawn g c ≤ .ofReal ((1 + 2 ^ (-74 : ℤ)) / (Nat.choose 256 49 * 2 ^ 49))) ∧
  chance (drawn g) (fun c => #{k | c k ≠ 0} ≠ 49) ≤ .ofReal (2 ^ (-74 : ℤ))
def Picked (c : Challenge) : Prop := (∃ o, c = sampleInBall o) ∧ admissible c
def pickLaw (g : Table) (hidden : ℕ) (t : Vec 6 Fq) (C : Cells) : PMF (Option Challenge) :=
  (unif (Fin 8 → B 48)).map fun x => (choose hidden t C fun j => sampleInBall (g (x j))).map fun j => sampleInBall (g (x j))
/-- A coin that falls true with the probability r, cut to the range from 0 to 1. -/
def coin (r : ℝ) : PMF Bool := Hybrids.coin (.ofReal r)
def after {β : Type} (p : PMF α) (k : α → PMF β) (E : β → Prop) : PMF α :=
  (given (p.bind fun x => (k x).map (x, ·)) (E ·.2)).map (·.1)

def acceptCut (ρ : Row) (c : Challenge) (N x : Pair) (u : Fin 64 → B 8) : Bool :=
  accept ρ.Z ρ.L ρ.lnMZ c N x u && decide (2 * ρ.L * cross c N x + energy c N + ρ.lnMZ < 2 ^ 58)
def flagLaw (ρ : Row) (c : Challenge) (N x : Pair) : PMF Bool := (unif (Fin 64 → B 8)).map (acceptCut ρ c N x)
/-- The shift - c s for the share s with the scaled form N, whose parts are D s₁ and 4 D s₂. -/
def centre (D : ℕ) (c : Challenge) (N : Pair) : RealPair :=
  (fun i => -((scale c N.1 i : ℤ) : ℝ) / D, fun i => -((scale c N.2 i : ℤ) : ℝ) / (4 * D))

def xiLaw : PMF ℤ := do pure (2 ^ 12 * (← gauss √(2 ^ 32 - 16)) + (← gauss √(2 ^ 28)))
def verdictLaw (P : Place) (c : Challenge) (N x : Pair) : PMF Verdict := do
  pure (floorRule P c N x (← xiLaw) (le (← unif (B 8))) (le (← unif (B 8))))
def excused (P : Place) : PMF (B 8) := given (unif (B 8)) (P.Phi ≤ le ·)
def three (a m : ℝ) : PMF Verdict :=
  (coin a).bind fun | true => pure .accept | false => (coin (m / (1 - a))).map fun | true => .mark | false => .excuse
end Rime.Constants
