import Graupel.Keygen.Whole.Statement.Simulator
import Common.Tools.LatticeImage
/-! # Key generation: the comparison of two laws (Games 6 to 8), and the tails

The messages of the least honest party are known offsets of one tuple of integer vectors. This file states the laws of
this tuple from the real draws to those of the reduction, and the steps between them. -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Lattice Matrix
open Checks (Bits Shown P')
open scoped ENNReal

/-! ## The tuple -/
/-- The vectors that messages read, with Γ on the draws of the least honest party and its errors. -/
structure Tuple extends Seen where (gamma : Gamma) (e : Errors)
variable (P : Public) (x : Place → ℤ)
/-- The value of K3, and a digit sum, on the secrets and Γ alone. -/
def thirdOn (Γ : Gamma) (r : Fin 512) : ℤ :=
  ∑ k : Fin 128, entry P.bits r k * (Γ k - rounded k * x (.auto k)) - 116906 * entry P.bits r 0
def sumOn (Γ : Gamma) (d : Digit) : ℤ := ∑ p, P.digits d (.secret p) * x p + ∑ k, P.digits d (.bare (.gamma k)) * Γ k
def tuple (f : Draw) : Tuple :=
  let o := x - f.mask
  let Γ := f.gamma + nearGamma (autoOf o)
  { opened := o, gamma := Γ, e := f.e
    shown := fun b => Projection.image P.bits ((group b).elim (tie Γ (autoOf x)) fun g => flat (f.e g))
      fun r => ∑ i, layout.pick b r i * f.m i
    second := fun r => ∑ i : Fin 28672, entry P.bits r i * f.m i + f.second r
    third := fun r => thirdOn P x Γ r + f.third r
    sums := fun d => sumOn P x Γ d + ∑ i, P.digits d (.bare (.mask i)) * f.m i + f.n d }

/-! ## Bounds -/
/-- The sizes of secrets that pass both tests and the tails. -/
structure Bounded : Prop where
  (sk : ∀ a k, |x (.sk a k)| ≤ 1) (ok : ∀ k, |x (.ok k)| ≤ 1) (lock : ∀ j n, |x (.lock j n)| ≤ 1)
  (s1 : ∀ i, |x (.s1 i)| ≤ 4) (s2 : ∀ i, |x (.s2 i)| ≤ 4)
  (square : ∑ a, ∑ k, x (.square a k) ^ 2 ≤ 15000 ^ 2) (product : ∑ j, ∑ k, x (.product j k) ^ 2 ≤ 52000 ^ 2)
  (low : 257177 ≤ x (.auto 0)) (key : 171500 * x (.auto 0) + ∑ k with k ≠ 0, x (.auto k) ^ 2 ≤ 82261899999)
/-- The first n columns of Π stretch no vector by more than b. -/
def Stretch (bits : Bits) (n : ℕ) (b : ℝ) : Prop :=
  ∀ v : Fin n → ℝ, ∑ r, (∑ j : Fin n, entry bits r j * v j) ^ 2 ≤ b ^ 2 * ∑ j, v j ^ 2
def Narrow (bits : Bits) : Prop := Stretch bits 61440 208 ∧ Stretch bits 128 38
/-- Γ is near w a, as on each draw of the sampler. -/
def Rounds (Γ : Gamma) : Prop := ∀ k, |2 ^ 24 * Γ k - weight k * x (.auto k)| ≤ 61 * 2 ^ 24
/-- What the samplers never pass. -/
def Free (X : Tuple) : Prop := Rounds x X.gamma ∧ ∀ g : Group, g.Seed → ∀ a k, |X.e g a k| ≤ 5735
/-- The centre of Γ in the ideal key generation. -/
def bar (k : Fin 128) : ℝ := gammaFactor * ((if k = 0 then 49 else 2) * x (.auto k) : ℤ)

/-! ## The laws -/
/-- The draws with exact Gaussians. -/
def Draw.exact : PMF Draw := do
  pure ⟨← gaussVec fun _ => wide, ← gaussVec fun _ => 2 ^ 54 * gammaWidth, ← gaussVec maskWidth,
    ← gaussVec fun _ => secondWidth, ← gaussVec fun _ => thirdWidth, ← gaussVec fun _ => wide,
    ← indep fun g => partsOf (gauss (errorWidth g))⟩
/-- The known part of the centre of Γ. -/
def offset (o : Place → ℤ) (coin : Fin 128 → ℤ) (k : Fin 128) : ℝ :=
  nearGamma (autoOf o) k - (weight k * o (.auto k) : ℤ) / 2 ^ 24 + coin k / 2 ^ 54
/-- What reads the masks m, m₂ and n and the errors, with no secret: the projections (for the tie, its mask), the value of
K2, the parts of the digit sums, and the errors. -/
structure Masked where (shown : Shown layout) (second : Fin 512 → ℤ) (sums : Digit → ℤ) (e : Errors)
def Masked.of (m : Fin 28672 → ℤ) (second : Fin 512 → ℤ) (sums : Digit → ℤ) (e : Errors) : Masked :=
  ⟨fun b => Projection.image P.bits ((group b).elim 0 fun g => flat (e g)) fun r => ∑ i, layout.pick b r i * m i, second, sums, e⟩
def errorsExact : PMF Errors := indep fun g => partsOf (gauss (errorWidth g))
/-- On exact Gaussians. -/
def maskedFirst : PMF Masked := do
  let m ← gaussVec maskWidth; let m₂ ← gaussVec fun _ : Fin 512 => secondWidth; let n ← gaussVec fun _ : Digit => wide
  pure (.of P m (fun r => ∑ i : Fin 28672, entry P.bits r i * m i + m₂ r)
    (fun d => ∑ i, P.digits d (.bare (.mask i)) * m i + n d) (← errorsExact))
/-- With the hints on the masks first, and the masks split. -/
def maskedSecond : PMF Masked := do
  let y ← hinted maskWidth maskNoise P.onMasks 0
  let m' ← rest (precision maskWidth maskNoise P.onMasks) maskHard y.2
  let m ← gaussVec maskHard; let n ← gaussVec fun _ : Digit => √(wide ^ 2 - 2 ^ 68)
  pure (.of P (m + m') (fun r => y.1 (.inl r)) (fun d => y.1 (.inr d) + n d) (← errorsExact))
/-- The errors of a group given their projection, with a part of width 3.2 split off. -/
def splitErrors (g : Group) (c : Fin 4 × Fin 15360 → ℝ) : PMF Parts :=
  if g.Seed then do pure ((← seedValues (groupPrecision P g) c) + partsMul tp (← partsOf (gauss 3.2)))
  else do let u ← rest (groupPrecision P g) (fun _ => 3.2) c; pure ((fun a k => u (a, k)) + (← partsOf (gauss 3.2)))
/-- With the projections first, the errors split and the two limbs merged. The centres t and c move the tie's mask and
the digit sums. -/
def maskedThird (t : Fin 512 → ℝ) (c : Digit → ℝ) : PMF Masked := do
  let y ← hinted maskWidth maskNoise P.onMasks 0
  let m' ← rest (precision maskWidth maskNoise P.onMasks) maskHard y.2
  let e ← indep fun g : Group => hinted (fun _ => errorWidth g) (fun _ => maskHard (.ofNat _ (512 * g.number))) P.onParts 0
  let e' ← indep fun g : Group => splitErrors P g (e g).2
  let τ ← indep fun r => gauss tieWidth (t r); let n ← indep fun d => gauss √(wide ^ 2 - 2 ^ 68) (c d)
  pure ⟨fun b r => (group b).elim τ (fun g => (e g).1) r + ∑ i, layout.pick b r i * m' i, fun r => y.1 (.inl r),
    fun d => y.1 (.inr d) + n d, e'⟩
/-- The opened values and Γ, on exact Gaussians and then with the coin of the rounding first. -/
def roundedFirst : PMF ((Place → ℤ) × Gamma) := do
  let a ← gaussVec fun _ : Place => wide; let ν ← gaussVec fun _ : Fin 128 => 2 ^ 54 * gammaWidth
  pure (x - a, (⟨a, ν, 0, 0, 0, 0, 0⟩ : Draw).gamma + nearGamma (autoOf (x - a)))
def roundedAt (u : Place → ℝ) (c : Fin 128 → ℝ) : PMF ((Place → ℤ) × Gamma) := do
  let o ← indep fun p => gauss wide (u p); let coin ← indep fun _ : Fin 128 => roundCoin 54
  pure (o, ← indep fun k => gauss gammaWidth (c k + offset o coin k))
/-- The centre w a of the uploader's rounding. -/
def aim (k : Fin 128) : ℝ := (weight k * x (.auto k) : ℤ) / 2 ^ 24
/-- The tuple from its three independent parts. -/
def joined (p : PMF ((Place → ℤ) × Gamma)) (q : PMF Masked) : PMF Tuple := do
  let y ← p; let m ← q; let z ← gaussVec fun _ : Fin 512 => thirdWidth
  pure { opened := y.1, gamma := y.2, e := m.e, second := m.second, third := fun r => thirdOn P x y.2 r + z r
         shown := fun b => m.shown b + if b = 54 then Projection.image P.bits (tie y.2 (autoOf x)) 0 else 0
         sums := fun d => sumOn P x y.2 d + m.sums d }
/-- The constant at which a digit sum is centred after the shifts. -/
def sumAt (d : Digit) : ℤ :=
  ∑ k, (P.digits d (.secret (.auto k)) * middle k + P.digits d (.bare (.gamma k)) * nearGamma middle k)
/-- Game 6 (new false) and Game 7 (new true). -/
def staged (new : Bool) : PMF Tuple := do
  let c := if new then bar x else aim x
  let y ← roundedAt (if new then 0 else fun p => x p) c
  let m ← maskedThird P (((2 ^ 24 : ℝ) • P.columns 128) *ᵥ fun k => y.2 k - c k)
    fun d => if new then sumAt P d else sumOn P x y.2 d
  let z ← indep fun r => gauss thirdWidth (if new then 0 else thirdOn P x y.2 r)
  pure { opened := y.1, gamma := y.2, e := m.e, second := m.second, third := z, shown := m.shown, sums := m.sums }
/-- The draws of the reduction and of the ideal key generation: Γ, the errors of width 3.2 and the seed values. -/
structure Ideal where (prepared : Prepared) (gamma : Gamma) (hard : Errors) (seeds : Fin 3 → Parts)
def ideal : PMF Ideal := do
  let p ← prepare P
  let Γ ← each 128 fun k => let a := bar x k + p.centre k; given (gauss 2 a) fun z => |z - a| ≤ 28
  let w ← p.seeds.bind fun v => (each 3 fun _ => partsOf (gauss 3.2)).map fun e b => v b + partsMul tp (e b)
  pure ⟨p, Γ, ← indep fun g : Group => if g.Seed then pure 0 else partsOf (gauss 3.2), w⟩
def Ideal.tuple (I : Ideal) : Tuple :=
  { I.prepared.toSeen with
    gamma := I.gamma + I.prepared.move
    e := fun g => if g.Seed then I.seeds (.ofNat _ (g.number - 51)) else I.hard g + I.prepared.rests g }
/-- The ideal Γ lies near its centre. -/
def Ideal.Close (I : Ideal) : Prop := ∑ k, (I.gamma k - (bar x k + I.prepared.centre k)) ^ 2 ≤ 300 ^ 2

/-! ## Three general steps -/
/-- A hint may be drawn first, on a stand-in. -/
def Hints : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (σ d μ : ι → ℝ) (τ g : κ → ℝ) (B : Matrix κ ι ℝ),
  (∀ i, 1 ≤ σ i) → (∀ k, 1 ≤ τ k) → (∀ i, 1 ≤ d i) → Lattice.Below (precision σ τ B) d →
  PD (precision σ τ B) ∧ RatioLe (.ofReal (loss σ * loss τ * loss d))
    (do let z ← indep fun i => gauss (σ i) (μ i)
        pure (z, ← indep fun k => gauss (τ k) ((B *ᵥ fun i => z i - μ i) k + g k)))
    (do let y ← hinted σ τ B g; pure (← gaussMat (precision σ τ B) (μ + y.2), y.1))
/-- A Gaussian of precision Q splits into independent coordinates of widths h and a rest from Klein's sampler. -/
def Splits : Prop := ∀ (ι : Type) [Fintype ι] (Q : Matrix ι ι ℝ) (d h w v c c' : ι → ℝ), Good Q d →
  (∀ i, 1 ≤ h i ∧ 1 ≤ w i ∧ 1 ≤ v i ∧ v i ^ 2 ≤ d i ^ 2 - h i ^ 2 ∧ w i ^ 2 * d i ^ 2 ≤ h i ^ 2 * (d i ^ 2 - h i ^ 2)) →
  RatioLe (.ofReal (loss w * loss v)) (gaussMat Q (c + c')) (conv (indep fun i => gauss (h i) (c i)) (rest Q h c'))
/-- On a seed row the class modulo tp is nearly uniform, and the split is made within the class. -/
def SplitsSeeds : Prop := ∀ (Q : Matrix (Fin 4 × Fin 15360) (Fin 4 × Fin 15360) ℝ) (c : Fin 4 × Fin 15360 → ℝ), PD Q →
  Lattice.Below Q (fun _ => 215.39) → RatioLe (.ofReal (Real.exp (2 ^ (-19.5 : ℝ)))) ((gaussMat Q c).map fun u a k => u (a, k))
    (do pure ((← seedValues Q c) + partsMul tp (← partsOf (gauss 3.2))))

/-! ## The steps -/
def Chains : Prop := RatioLe (.ofReal (Real.exp (2 ^ (-78 : ℝ)))) Draw.law Draw.exact ∧
  ∀ P x, ∀ f ∈ Draw.law.support, Free x (tuple P x f)
def Parts3 : Prop := ∀ P x, Draw.exact.map (tuple P x) = joined P x (roundedFirst x) (maskedFirst P) ∧
  joined P x (roundedAt (fun p => x p) (aim x)) (maskedThird P 0 0) = staged P x false
def Rounding : Prop := ∀ x, RatioLe (.ofReal (Real.exp (2 ^ (-200 : ℝ)))) (roundedFirst x) (roundedAt (fun p => x p) (aim x))
def OnMasks : Prop := ∀ P, Narrow P.bits → RatioLe (.ofReal (Real.exp (2 ^ (-200 : ℝ)))) (maskedFirst P) (maskedSecond P)
def OnErrors : Prop := ∀ P, Narrow P.bits → RatioLe (.ofReal (Real.exp (2 ^ (-13.5 : ℝ)))) (maskedSecond P) (maskedThird P 0 0)
/-- The digit sums move by at most this much in all. -/
def Moves : Prop := ∀ P x Γ, Bounded x → Rounds x Γ → ∑ d, (sumOn P x Γ d - sumAt P d) ^ 2 ≤ 2140 * 10 ^ 15
def Shifts : Prop := ∀ P x (φ : Tuple → ℝ≥0∞), Narrow P.bits → Bounded x → (∀ X, φ X ≤ 1) → (∀ X, φ X ≠ 0 → Rounds x X.gamma) →
  mean (staged P x false) φ ≤ (.ofReal (Real.exp (640 * 2 ^ (-11.89 : ℝ))) * mean (staged P x true) φ) ^ (639 / 640 : ℝ)
def OnTie : Prop := ∀ P x (φ : Tuple → ℝ≥0∞), Narrow P.bits → (∀ X, φ X ≤ 1) →
  mean (staged P x true) φ ≤ .ofReal (Real.exp (2 ^ (-70 : ℝ))) *
    (mean (ideal P x) (fun I => if I.Close x then φ I.tuple else 0) + .ofReal (2 ^ (-133.3 : ℝ)))
/-- **The two laws.** -/
def Laws : Prop := ∀ P x (φ : Tuple → ℝ≥0∞), Narrow P.bits → Bounded x → (∀ X, φ X ≤ 1) →
  mean Draw.law (fun f => φ (tuple P x f)) ≤ .ofReal (Real.exp (2 ^ (-13.4 : ℝ))) * (.ofReal (Real.exp (640 * 2 ^ (-11.88 : ℝ))) *
    (mean (ideal P x) (fun I => if I.Close x ∧ Free x I.tuple then φ I.tuple else 0) + .ofReal (2 ^ (-133.3 : ℝ)))) ^ (639 / 640 : ℝ)
/-- The choice of the reduction is always valid. -/
def Valid : Prop := ∀ P, ∀ p ∈ (prepare P).support,
  (∀ k, |p.centre k| ≤ 1 / 2) ∧ p.seeds.map (fun v => seedOf (0, v)) = unif GeneratorSeed

/-! ## Tails -/
/-- Products with the 60 or 240 basis elements at one power of X stretch the squared norm by at most these sums. -/
def SpreadOk : Prop := ∀ (v : Coefficients) (i : Fin 256), ∑ p : Fin 60, ∑ k,
  invFun RingOk.element (RingOk.basis ⟨256 * p + i, by omega⟩ * RingOk.element v) k ^ 2 ≤ 273 * ∑ k, v k ^ 2
def SpreadSk : Prop := ∀ (v : Parts) (i : Fin 256), ∑ b : Fin 4, ∑ p : Fin 60, ∑ a, ∑ k, invFun RingSk.element
  (RingSk.zeta5 ^ 2 ^ b.val * RingSk.ofOk (RingOk.basis ⟨256 * p + i, by omega⟩) * RingSk.element v) a k ^ 2 ≤ 2457 * ∑ a, ∑ k, v a k ^ 2
def TailSquare : Prop := mean Made.law (fun κ => ind (¬ (0 ≤ κ.tested 0 ∧ κ.tested 0 < P'))) ≤ .ofReal (2 ^ (-200 : ℝ))
def TailProduct : Prop :=
  mean Made.law (fun κ => ind (52000 ^ 2 < ∑ j, ∑ k, κ.value (.product j k) ^ 2)) ≤ .ofReal (2 ^ (-140 : ℝ))
def TailKey : Prop := mean Made.law (fun κ => ind (¬ (257177 ≤ κ.value (.auto 0) ∧ κ.tested 1 < P'))) ≤ .ofReal (2 ^ (-150 : ℝ)) ∧
  ∀ κ : Made, 0 ≤ κ.value (.auto 0) → κ.tested 1 ≤ cap 1 → KeyTest κ.s
def TailMatrix : Prop := mean (unif Bits) (fun u => ind (¬ Narrow u)) ≤ .ofReal (2 ^ (-140 : ℝ))
def Tails : Prop := mean Made.law (fun κ => ind (κ.bit = 1 ∧ ¬ (Bounded κ.value ∧ KeyTest κ.s))) ≤ .ofReal (2 ^ (-139.9 : ℝ))
end Graupel.Keygen.Whole
