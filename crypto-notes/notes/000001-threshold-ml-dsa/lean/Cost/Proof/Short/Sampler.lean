import Cost.Proof.Noise.Table
import Common.Tools.RingConj
import ShortLived.Proof.Joint
import ShortLived.Proof.Kept
/-! # The samplers of the counted reductions, on whole numbers

Both reductions draw a share and nonces of their own from tables, and make hints of them. Given the hints, the share is a
discrete Gaussian whose covariance is diagonal in the basis `cas (k (2 j + 1)) / 16`. The reduction to MLWE computes its centre
in that basis to 256 bits, from constants at 512 bits, adds noise of width 64 through the root of the rest of the covariance, rounds the centre step by step to a
multiple of 1/16, and draws the rest beside a stock secret from one of 16 tables. -/
noncomputable section
namespace Cost.Short
open Classical Common Common.Ladder ShortLived Finset Real
open Cost.Ladder (tabled)
variable {m n : ℕ}

/-! ## Draws at fixed widths -/
/-- A table of 256-bit thresholds on `[-B, B]`. -/
def tab (ν : PMF ℤ) (B : ℕ) : PMF ℤ := tabled ν B 256
/-- For widths up to 128. -/
def narrow (s : ℝ) : PMF ℤ := tab (gauss s) 2304
/-- For widths from 800 to `2^14`, as `x + 64 x'`. -/
def wide (y : ℝ) : PMF ℤ := do let x ← tab (gauss 200) 3600; let x' ← tab (gauss (√(y ^ 2 - 200 ^ 2) / 64)) 4608; pure (x + 64 * x')
/-- Hints on a share of the reduction's own. -/
def hintLaw (W : Widths) (cs : Fin n → Fin 256 → ℤ) : PMF (Fin n → Pair) := do
  let s ← indep₂ (fun _ => narrow W.s1) fun _ => narrow W.s2
  let ys ← each n fun _ => indep₂ (fun _ => wide W.y1) fun _ => wide W.y2
  pure fun k => (scale (cs k) s.1 + (ys k).1, scale (cs k) s.2 + (ys k).2)

/-! ## The centre, to 256 bits -/
def cas (t : ℕ) : ℝ := cos (π * t / 256) + sin (π * t / 256)
def casInt (t : Fin 512) : ℤ := ⌊2 ^ 512 * cas t⌋
/-- The entry at coefficient `k` and root `j`. -/
def entry (k j : Fin 256) : ℤ := casInt ⟨k * (2 * j + 1) % 512, Nat.mod_lt _ (by decide)⟩
def forth (z : Fin 256 → ℤ) (j : Fin 256) : ℤ := ∑ k, z k * entry k j
def home (z : Fin 256 → ℤ) (k : Fin 256) : ℤ := ∑ j, z j * entry k j
/-- `Cᵀ h`. -/
def back (cs : Fin n → Fin 256 → ℤ) (h : Fin n → Vec m ℤ) : Vec m ℤ := ∑ i, scale (Negacyclic.conj (cs i)) (h i)
/-- The first column of `Cᵀ C`. -/
def gram (cs : Fin n → Fin 256 → ℤ) : Fin 256 → ℤ := ∑ i, Negacyclic.mul (Negacyclic.conj (cs i)) (cs i)
/-- The numbers `y²/s²`, `y²` and `a²`, times `2^512`. -/
structure Fix where (r Y A : ℕ)
def fix (s y a : ℝ) : Fix := ⟨⌊2 ^ 512 * (y ^ 2 / s ^ 2)⌋₊, ⌊2 ^ 512 * y ^ 2⌋₊, ⌊2 ^ 512 * a ^ 2⌋₊⟩
/-- About `2^512 (y²/s² + g_j)`, for the eigenvalues `g_j` of `Cᵀ C`. -/
def den (F : Fix) (γ : Fin 256 → ℤ) (j : Fin 256) : ℕ := (F.r + forth γ j).toNat
/-- About `2^512 √(y²/(y²/s² + g_j) - a²)`. -/
def root (F : Fix) (d : ℕ) : ℕ := Nat.sqrt ((F.Y * 2 ^ 512 / d - F.A) * 2 ^ 512)
/-- About `2^256` times the centre, on one polynomial. -/
def centrePoly (F : Fix) (d : Fin 256 → ℕ) (z X : Fin 256 → ℤ) (k : Fin 256) : ℤ :=
  home (fun j => forth z j * 2 ^ 514 / d j + root F (d j) * X j) k / 2 ^ 778
def centres (F : Fix) (γ : Fin 256 → ℤ) (z X : Vec m ℤ) : Vec m ℤ := fun i => centrePoly F (den F γ) (fun k => z (finProdFinEquiv (i.divNat, k))) (fun k => X (finProdFinEquiv (i.divNat, k))) i.modNat

/-! ## From the centre to the rest -/
/-- A draw from `f` at the centre `x/16`, by the table for `x` modulo 16. -/
def step (f : ℝ → PMF ℤ) (B : ℕ) (x : ℤ) : PMF ℤ := (· + x / 16) <$> tab (f ((x % 16 : ℤ) / 16)) B
def chain : ℕ → ℤ → PMF ℤ | 0, x => pure x | j + 1, x => step (fun u => gauss 3.2 u) 60 x >>= chain j
/-- The square of the width that `chain j` adds. -/
def added (j : ℕ) : ℝ := 3.2 ^ 2 * ∑ i ∈ range j, 1 / 256 ^ i
/-- The width that is left of `a` for the last draw. -/
def inner (a : ℝ) : ℝ := √(a ^ 2 - added 63 / 256)
def restOf (a : ℝ) (x : ℤ) : PMF ℤ := chain 63 x >>= step (rest (inner a)) 190
/-- The rest of one part of the share, given the hints. -/
def partLaw (s y a : ℝ) (cs : Fin n → Fin 256 → ℤ) (h : Fin n → Vec m ℤ) : PMF (Vec m ℤ) := do
  let X ← each (m * 256) fun _ => tab (gauss 64) 1152
  each (m * 256) fun i => restOf a (centres (fix s y a) (gram cs) (back cs h) X i)
def keyLaw (W : Widths) (cs : Fin n → Fin 256 → ℤ) : PMF (Pair × (Fin n → Pair)) := do
  let h ← hintLaw W cs
  let ν₁ ← partLaw W.s1 W.y1 10 cs fun k => (h k).1
  let ν₂ ← partLaw W.s2 W.y2 7.5 cs fun k => (h k).2
  pure ((ν₁, ν₂), h)

/-! ## What the samplers meet -/
/-- The ranges that the tables serve. -/
structure Ranges (W : Widths) (B n : ℕ) : Prop where
  share : 0 < W.s1 ∧ W.s1 ≤ 128 ∧ 0 < W.s2 ∧ W.s2 ≤ 128
  nonce : 800 ≤ W.y1 ∧ W.y1 ≤ 2 ^ 14 ∧ 800 ≤ W.y2 ∧ W.y2 ≤ 2 ^ 14
  posterior : 10 ≤ Widths.post B W.s1 W.y1 ∧ 7.5 ≤ Widths.post B W.s2 W.y2
  counts : 0 < B ∧ B ≤ 2 ^ 20 ∧ n ≤ 2 ^ 13
/-- The hints are near real hints. -/
def HintsNear : Prop := ∀ (W : Widths) (B n : ℕ) (cs : Fin n → Fin 256 → ℤ), Ranges W B n →
  excess ((Hints.realHints W cs).map Prod.snd) (hintLaw W cs) ≤ .ofReal (1 / 2 ^ 203)
/-- A real share with its hints is near a stock secret plus the rest, with the sampler's hints. -/
def KeyNear : Prop := ∀ (W : Widths) (B n : ℕ) (cs : Fin n → Fin 256 → ℤ), Ranges W B n → (∀ i, Light (cs i)) → Under B cs →
  ∀ φ : Pair × (Fin n → Pair) → ENNReal, (∀ x, φ x ≤ 1) → mean (Hints.realHints W cs) φ ≤
    .ofReal 1.0036 * (mean (Stock.key.bind fun u => (keyLaw W cs).map fun y => (u + y.1, y.2)) φ + .ofReal (1 / 2 ^ 200))
end Cost.Short
