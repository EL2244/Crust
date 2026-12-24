import RimeCapped.Levers.Statement.Row
import RimeCapped.Statement.Laws
/-! # Gaussian rounding on three grids, and the samplers

The rounding process reads grid, variance and bound place by place. The share e comes off diag(V₁°, V_B). -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function Real Common
open scoped ENNReal

namespace Row
variable (ρ : Row) (e : ℝ) (N : Place → ℝ) (A : Mat) (t : Vec 6 Fq) (h : Centre)
/-- The bounds on the coarse normalisers, for a signer and for the simulator. -/
def Ns : Place → ℝ := ρ.byRow ρ.NA ρ.NW
def Ns' : Place → ℝ := ρ.byRow ρ.NA' ρ.NW'
def fineVar : ℝ := (1 - e) * ρ.VB * (ρ.VA - ρ.VB) / (ρ.VA - e * ρ.VB)
/-- One draw of step 1. -/
def coarse : PMF (Option Pair) := do
  let z ← each _ fun i => gauss √(ρ.var1 i - e * ρ.V0) (h.1 i)
  let x ← each _ fun p => roundTo (ρ.dA p) (ρ.byRow ρ.VA ρ.VW p - e * ρ.VB) (N p) ((A.app (modq z) - t) p) (h.2 p)
  pure ((every x).map (z, ·))
variable {ρ}
/-- The draw of step 3 on the set I, which lies on scored rows. -/
def finer (y : Pair) (I : ρ.Places) : PMF (Option (Vec 6 ℤ)) := every <$> each _ fun p =>
  if p ∈ I.1 then Option.map (· - y.2 p) <$> roundTo ρ.dB (ρ.fineVar e) ρ.NB ((A.app (modq y.1) - t) p)
    (h.2 p + (y.2 p - h.2 p) * ((1 - e) * ρ.VB) / (ρ.VA - e * ρ.VB)) else pure (some 0)
def idealFiner (k : ρ.Index) (I : ρ.Places) : PMF (Option (Vec 6 ℤ)) := every <$> each _ fun p =>
  if p ∈ I.1 then roundTo ρ.dB (ρ.VA - ρ.VB) ρ.NB (point k p) 0 else pure (some 0)
/-- The discrete Gaussian of covariance Σ(I) - e diag(V₁°, V_B) and centre h on the coset of w. -/
def onCoset (I : ρ.Places) (w : Vec 6 Fq) : PMF Pair :=
  given (indep₂ (fun i => gauss √(ρ.var1 i - e * ρ.V0) (h.1 i)) fun p => gauss √(var I p - e * ρ.VB) (h.2 p)) (image A · = w)
def piece (ρ : Row) : PMF Pair := if ρ.stock then ((1024 : ℤ) • ·) <$> Stock.key else gauss₂ (1024 * ρ.σ1) (1024 * ρ.σ2)
end Row

/-- 64 uniform bytes, read as a number modulo k. -/
def residue (k : ℕ+) : PMF (Fin k) := (fun d : Dig => Fin.ofNat k (∑ i, (d i).val * 256 ^ i.val)) <$> unif Dig
/-- The samplers of a party, as without levers. A sample of the key check holds a set and a vector c'. -/
structure Draws (ρ : Row) where
  (piece : PMF (Option Pair)) (pair : PMF (Option (ρ.Places × Challenge))) (Coins : Type) (coins : PMF Coins)
  (nonce : Mat → Coins → Option Pair) (finer : Mat → Pair → ρ.Places → Coins → Option (Vec 6 ℤ)) (accept : ℝ → Coins → Bool)
  (short short' : PMF Bool)
/-- The laws of the draws that read a secret, and of the rank u of the pick. -/
structure Laws (ρ : Row) where
  (piece : PMF Pair) (nonce : Mat → PMF Pair) (finer : Mat → Pair → ρ.Places → PMF (Option (Vec 6 ℤ))) (accept : ℝ → PMF Bool) (rank : PMF (Fin ρ.k))
variable {ρ : Row} (D : Draws ρ)
def Draws.laws : Laws ρ :=
  ⟨sure D.piece, fun A => sure (D.nonce A <$> D.coins), fun A y I => D.finer A y I <$> D.coins, fun θ => D.accept θ <$> D.coins, residue ρ.k⟩
/-- The exact laws, with the coin of the test unchanged and a uniform rank. -/
def Draws.exact : Laws ρ := ⟨ρ.piece, fun A => sure (ρ.coarse 0 ρ.Ns A 0 0), fun A => Row.finer 0 A 0 0, D.laws.accept, unif _⟩
def Draws.samples : PMF ρ.Samples := each _ fun _ => D.pair
def Draws.search : ℕ → PMF (Option (Pair × List ρ.Samples))
  | 0 => pure none
  | n + 1 => do
    let s ← D.samples
    (← D.piece).elim (pure none) fun x =>
      if ρ.check x s then pure (some (x, [s])) else Option.map (fun r => (r.1, s :: r.2)) <$> search n
def Draws.passRate : ℝ := (D.search 1 |>.toOuterMeasure {r | r.isSome}).toReal
end RimeCapped.Levers
