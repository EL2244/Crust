import RimeCapped.Statement.Row
/-! # Gaussian rounding to two grids, and the samplers

The second part of a nonce is the noise of a Gaussian rounding: A y is rounded to a coarse grid, and at some places again to a fine
one. The *rounding process* below serves the signer (share e = 0, centre 0, shift 0) and the simulator alike. One draw at a place
gives a point with its exact weight, and fails with the mass that a bound N on the normaliser leaves. This is the joint law of the
proof's chance to keep and its draw. -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Real Common
open scoped ENNReal
variable {α β : Type} {n : ℕ}

/-- The normal density φ of variance v. -/
def dens (v x : ℝ) : ℝ := exp (-x ^ 2 / (2 * v)) / √(2 * π * v)
/-- The value a with mass w a, and none with the mass that is left. It has this meaning if the masses sum to at most 1. -/
def partly (w : α → ℝ≥0∞) : PMF (Option α) :=
  let f : Option α → ℝ≥0∞ := fun o => o.elim (1 - tsum w) w
  if h : tsum f ≠ 0 ∧ tsum f ≠ ⊤ then .normalize f h.1 h.2 else pure none
/-- A coin that shows true with the chance r, for r from 0 to 1. -/
def coin (r : ℝ) : PMF Bool := Option.isSome <$> partly fun _ : Unit => .ofReal r
/-- All values, if none failed. -/
def every [Inhabited β] (v : Fin n → Option β) : Option (Fin n → β) :=
  if ∀ i, (v i).isSome then some fun i => (v i).getD default else none
/-- The value of a draw given that it does not fail. -/
def sure [Inhabited β] (p : PMF (Option β)) : PMF β := (·.getD default) <$> given p (·.isSome)
/-- The first value among at most n draws. -/
def tries (p : PMF (Option β)) : ℕ → PMF (Option β)
  | 0 => pure none
  | n + 1 => do (← p).elim (tries p n) fun a => pure (some a)
/-- Each mass of p lies within the factor k of that of p'. -/
def Within (k : ℝ) (p p' : PMF β) : Prop := RatioLe (.ofReal k) p p' ∧ RatioLe (.ofReal k) p' p

/-- The grid of step d holds the multiples of d below q - 1. -/
def OnGrid (d : ℕ) (t : Fq) : Prop := d ∣ t.val ∧ t.val < q - 1
/-- The sum of φ(g - a) over the integers g that lie on the grid modulo q. -/
def normaliser (d : ℕ) (v a : ℝ) : ℝ := ∑' g : ℤ, if OnGrid d g then dens v (g - a) else 0
/-- An integer x with a + x on the grid, at the mass φ(x - u) / N. -/
def roundTo (d : ℕ) (v N : ℝ) (a : Fq) (u : ℝ) : PMF (Option ℤ) :=
  partly fun x => if OnGrid d (a + x) then .ofReal (dens v (x - u) / N) else 0

namespace Row
variable (ρ : Row) (e N : ℝ) (A : Mat) (t : Vec 6 Fq) (h : Centre)
/-- The variance V'' of a fine draw, when the share e of V_B is taken off. -/
def fineVar : ℝ := (1 - e) * ρ.VB * (ρ.VA - ρ.VB) / (ρ.VA - e * ρ.VB)
/-- One draw of step 1: z, and the noise n that puts A z + n - t on the coarse grid. -/
def coarse : PMF (Option Pair) := do
  let z ← each _ fun i => gauss √((1 - e) * ρ.V1) (h.1 i)
  let x ← each _ fun p => roundTo ρ.dA (ρ.VA - e * ρ.VB) N ((A.app (modq z) - t) p) (h.2 p)
  pure ((every x).map (z, ·))
variable {ρ}
/-- The draw of step 3: the refinement r = n' - n on the set I, or none if the attempt is dropped. -/
def finer (y : Pair) (I : Places ρ.m) : PMF (Option (Vec 6 ℤ)) := every <$> each _ fun p =>
  if p ∈ I.1 then Option.map (· - y.2 p) <$> roundTo ρ.dB (ρ.fineVar e) ρ.NB ((A.app (modq y.1) - t) p)
    (h.2 p + (y.2 p - h.2 p) * ((1 - e) * ρ.VB) / (ρ.VA - e * ρ.VB)) else pure (some 0)
/-- The ideal refinement of the coarse point with the index k. -/
def idealFiner (k : ρ.Index) (I : Places ρ.m) : PMF (Option (Vec 6 ℤ)) := every <$> each _ fun p =>
  if p ∈ I.1 then roundTo ρ.dB (ρ.VA - ρ.VB) ρ.NB (point k p) 0 else pure (some 0)
/-- The discrete Gaussian of covariance Σ(I) - e diag(V₁, V_B) and centre h on the coset of w. -/
def onCoset (I : Places ρ.m) (w : Vec 6 Fq) : PMF Pair :=
  given (indep₂ (fun i => gauss √((1 - e) * ρ.V1) (h.1 i)) fun p => gauss √(var I p - e * ρ.VB) (h.2 p)) (image A · = w)
/-- The exact law of the integer vector 2^10 x: a stock key times 2^10, or a Gaussian on the grid. -/
def piece (ρ : Row) : PMF Pair := if ρ.stock then ((1024 : ℤ) • ·) <$> Stock.key else gauss₂ (1024 * ρ.σ1) (1024 * ρ.σ2)
end Row

/-- The samplers of a party. A piece and a sample of the key check come from a random function at labels of their own. All other
draws are functions of coins that the hash gives under the token of a session: a nonce (with its loop of at most 2^10 draws), a
refinement, and the coin of the test at the exponent θ. short and short' say whether a stream of pads runs out. -/
structure Draws (ρ : Row) where
  (piece : PMF (Option Pair)) (pair : PMF (Option (Places ρ.m × Challenge))) (Coins : Type) (coins : PMF Coins)
  (nonce : Mat → Coins → Option Pair) (finer : Mat → Pair → Places ρ.m → Coins → Option (Vec 6 ℤ)) (accept : ℝ → Coins → Bool)
  (short short' : PMF Bool)
/-- The laws of the draws that read a secret. -/
structure Laws (ρ : Row) where
  (piece : PMF Pair) (nonce : Mat → PMF Pair) (finer : Mat → Pair → Places ρ.m → PMF (Option (Vec 6 ℤ))) (accept : ℝ → PMF Bool)
variable {ρ : Row} (D : Draws ρ)
/-- The laws of the samplers on fresh coins, for a piece and a nonce given that the draw does not fail. -/
def Draws.laws : Laws ρ :=
  ⟨sure D.piece, fun A => sure (D.nonce A <$> D.coins), fun A y I => D.finer A y I <$> D.coins, fun θ => D.accept θ <$> D.coins⟩
/-- The exact laws, with the coin of the test unchanged. -/
def Draws.exact : Laws ρ := ⟨ρ.piece, fun A => sure (ρ.coarse 0 ρ.NA A 0 0), fun A => Row.finer 0 A 0 0, D.laws.accept⟩
/-- The n_c samples of one key check. -/
def Draws.samples : PMF ρ.Samples := each _ fun _ => D.pair
/-- The search for a piece: at most n draws, up to the first that passes the check. It also gives the samples of all its draws. -/
def Draws.search : ℕ → PMF (Option (Pair × List ρ.Samples))
  | 0 => pure none
  | n + 1 => do
    let s ← D.samples
    (← D.piece).elim (pure none) fun x =>
      if ρ.check x s then pure (some (x, [s])) else Option.map (fun r => (r.1, s :: r.2)) <$> search n
/-- The chance p_pass that one draw passes. -/
def Draws.passRate : ℝ := (D.search 1 |>.toOuterMeasure {r | r.isSome}).toReal
end RimeCapped
