import Graupel.Keygen.Whole.Statement.Rounds
import Graupel.Statement.IdealKeygen.Game
import Common.Tools.LatticeSplit
/-! # Graupel's key generation: what the reduction draws before its choice

The messages of the least honest party read its secrets, masks and errors through a few integer vectors. The reduction draws
these vectors with no secret, as in Games 6 to 8 of proofs/graupel-keygen.md. It draws each hint on stand-ins, and then the
part of each hinted value that the ideal key generation does not draw, by Klein's sampler. Real numbers are exact here. -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Lattice Matrix
open Checks (Bits Weights Shown)

/-! ## Hints -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ] (σ : ι → ℝ) (τ : κ → ℝ) (B : Matrix κ ι ℝ)
/-- The precision of x, of widths σ, given the hint B x plus noise of widths τ. -/
def precision : Matrix ι ι ℝ := diagP σ + Bᵀ * diagP τ * B
/-- A hint y at the centre B x + g for a stand-in x, and the centre of the hinted value given y. -/
def hinted (g : κ → ℝ) : PMF ((κ → ℤ) × (ι → ℝ)) := do
  let x ← gaussVec σ
  let y ← indep fun k => gauss (τ k) ((B *ᵥ fun i => (x i : ℝ)) k + g k)
  pure (y, (precision σ τ B)⁻¹ *ᵥ (Bᵀ * diagP τ) *ᵥ fun k => y k - g k)
/-- What is left of a value of precision P and centre c once a part of widths h is taken out. -/
def rest (P : Matrix ι ι ℝ) (h c : ι → ℝ) : PMF (ι → ℤ) := klein (P⁻¹ - diagonal fun i => h i ^ 2)⁻¹ c
end

/-! ## Widths -/
def width (i : ℕ) (named : List ℕ) : ℝ := chainDeviation 13.2 ((List.range' 1 i).map chainWeight ++ named)
/-- The masks on secrets and on digit sums, the rounding of Γ, and the masks of K2 and K3. -/
def wide : ℝ := width 12 [5018819977]
def gammaWidth : ℝ := width 19 [650 * 2 ^ 43] / 2 ^ 54
def secondWidth : ℝ := width 9 [5764803]
def thirdWidth : ℝ := width 10 [49407927]
def errorWidth (g : Group) : ℝ := if g.Seed then width 2 [22, 8] else √25.92
/-- The masks of projections, and the parts of them that no hint on the masks reads. The second widths are choices of this proof, a little
under the widths that are left given the hints. -/
def maskWidth (i : Fin 28672) : ℝ := let b := i.val / 512
  if b < 51 then width 3 [60, 6] else if b < 54 then width 5 [4218] else if b = 54 then width 6 [6962] else width 5 [6747]
def maskHard (i : Fin 28672) : ℝ := let b := i.val / 512
  if b < 51 then 965 else if b < 54 then 60700 else if b = 54 then 180000 else 90600
def tieWidth : ℝ := √(180000 ^ 2 + (2 ^ 16 * 90600) ^ 2)

/-! ## The public values -/
/-- The four coins and the oracles' answers on them. -/
structure Public where
  (coin : Fin 4 → Coin) (A : Mat) (halves : Halves) (bits : Bits) (weights : Weights layout) (factors : Form → Moulin.F)
namespace Public
variable (P : Public)
def table : Table := ⟨⟨(P.coin 0).bytes 10, 0, (P.coin 0).bytes 12, 0, 0⟩, P.A, P.halves.1, P.halves.2⟩
/-- The digits of the weights of a digit sum. -/
def digits (d : Digit) (c : Cell) : ℤ := Checks.digit (d.1.weight P.table P.bits P.weights c).valMinAbs d.2
/-- The first n columns of Π, and all columns by the places of a group's errors. -/
def columns (n : ℕ) : Matrix (Fin 512) (Fin n) ℝ := fun r j => entry P.bits r j
def onParts : Matrix (Fin 512) (Fin 4 × Fin 15360) ℝ := fun r j => entry P.bits r (15360 * j.1 + j.2)
/-- The hints on the masks m: the value of K2, and a part of each digit sum. -/
def onMasks : Matrix (Fin 512 ⊕ Digit) (Fin 28672) ℝ := fun | .inl r, i => entry P.bits r i | .inr d, i => P.digits d (.bare (.mask i))
end Public
def maskNoise : Fin 512 ⊕ Digit → ℝ := Sum.elim (fun _ => secondWidth) fun _ => 2 ^ 34
/-- The product by tp on the places of a group. -/
def timesTp : Matrix (Fin 4 × Fin 15360) (Fin 4 × Fin 15360) ℝ :=
  fun x y => if x.2 = y.2 then zeta5Mul tp (Pi.single y.1 1) x.1 else 0
/-- A constant near the vector a. -/
def middle : Fin 128 → ℤ := Pi.single 0 368419

/-! ## The draws -/
/-- The opened secrets less the masks, the projections, the values of K2 and K3 and the digit sums before step 23.2, all on
the values of the least honest party. -/
structure Seen where (opened : Place → ℤ) (shown : Shown layout) (second third : Fin 512 → ℤ) (sums : Digit → ℤ)
/-- These vectors, the rests of the errors, the coset of Γ with the integer vector that joins its move, and the law of the
seed values. -/
structure Prepared extends Seen where (rests : Errors) (centre : Fin 128 → ℝ) (move : Gamma) (seeds : PMF (Fin 3 → Parts))
variable (P : Public)
/-- The precision of a group's errors given their projection. -/
def groupPrecision (g : Group) := precision (fun _ => errorWidth g) (fun _ : Fin 512 => maskHard (.ofNat _ (512 * g.number))) P.onParts
/-- The seed values of one row less tp times their part of width 3.2, for the precision Q and the centre c: a uniform class
modulo tp, and tp times a rest. -/
def seedValues (Q : Matrix (Fin 4 × Fin 15360) (Fin 4 × Fin 15360) ℝ) (c : Fin 4 × Fin 15360 → ℝ) : PMF Parts := do
  let r ← indep fun _ : Fin 15360 => (unif (Fin 769 × Fin 769)).map fun y => (![y.1.val, y.2.val, 0, 0] : Zeta5)
  let u ← rest (timesTpᵀ * Q * timesTp) (fun _ => 3.2) (timesTp⁻¹ *ᵥ fun x => c x - r x.2 x.1)
  pure ((fun a k => r k a) + partsMul tp fun a k => u (a, k))
def prepare : PMF Prepared := do
  let opened ← gaussVec fun _ : Place => wide
  let coin ← indep fun _ : Fin 128 => roundCoin 54
  let d (k : Fin 128) : ℝ := nearGamma (autoOf opened) k - (weight k * opened (.auto k) : ℤ) / 2 ^ 24 + coin k / 2 ^ 54
  let m ← hinted maskWidth maskNoise P.onMasks 0
  let m' ← rest (precision maskWidth maskNoise P.onMasks) maskHard m.2
  let e ← indep fun g : Group => hinted (fun _ => errorWidth g) (fun _ => maskHard (.ofNat _ (512 * g.number))) P.onParts 0
  let e' ← indep fun g : Group => if g.Seed then pure 0 else rest (groupPrecision P g) (fun _ => 3.2) (e g).2
  let B := (2 ^ 24 : ℝ) • P.columns 128
  let t ← hinted (fun _ => gammaWidth) (fun _ => tieWidth) B (B *ᵥ d)
  let t' ← rest (precision (fun _ => gammaWidth) (fun _ => tieWidth) B) (fun _ => 2) 0
  let third ← gaussVec fun _ : Fin 512 => thirdWidth
  let n ← gaussVec fun _ : Digit => √(wide ^ 2 - 2 ^ 68)
  pure {
    opened, third
    shown := fun b r => (group b).elim t.1 (fun g => (e g).1) r + ∑ i, layout.pick b r i * m' i
    second := fun r => m.1 (.inl r)
    sums := fun x => m.1 (.inr x) + n x +
      ∑ k, (P.digits x (.secret (.auto k)) * middle k + P.digits x (.bare (.gamma k)) * nearGamma middle k)
    rests := fun g a k => e' g (a, k)
    centre := fun k => d k + t.2 k - round (d k + t.2 k)
    move := fun k => round (d k + t.2 k) + t' k
    seeds := indep fun b : Fin 3 => (group (51 + b)).elim (pure 0) fun g => seedValues (groupPrecision P g) (e g).2 }
end Graupel.Keygen.Whole
