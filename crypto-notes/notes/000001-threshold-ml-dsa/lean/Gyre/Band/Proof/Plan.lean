import Gyre.Band.Statement
import Gyre.Online.Proof.Plan
import Common.Regularity.Proof.Windows
/-! # The plan of the proof: one proposition for each step -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity Common.Regularity.Windows
open Finset hiding image
open Common hiding law
open Gyre.Online (offset View Key Ask Log kappa asks Short pass cOf ctOf)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## One attempt against one stock pass -/
/-- `OneLaw` on masses. -/
def OneMass : Prop := ∀ H A s d mu (x : Shown) (σ : Sig), Short s →
  law (attempt (fixedHash H) A s d mu) (x, some σ) =
    .ofReal kappa * (pass H A s mu (some σ) * law (fit (fixedHash H) A (image A s) d σ) (some x))
/-- The irregularity is under the Fourier bound. -/
def Near : Prop := ∃ G, Spread 32768 (8 * 32767 / q) G ∧ ∀ A, irregular A ≤ eta G A

/-! ## Windows -/
/-- The characters of `A y - w` at the frequencies `S`. Over all frequencies it is the density of `w = A y` against a uniform `w`. -/
def wave (A : Mat) (S : Finset (Vec 6 Fq)) (y : Vec 5 Fq) (w : Vec 6 Fq) : ℂ :=
  ∑ f ∈ S, ZMod.stdAddChar (∑ k, f k * (A.app y k - w k))
def WaveAll : Prop := ∀ A y w, wave A univ y w = if A.app y = w then (q : ℂ) ^ 1536 else 0
/-- The modulus of the mean character of a map on masks. -/
def spread (η : Fin 32768 → Fq) (x : Fq) : ℝ := ‖𝔼 a, (ZMod.stdAddChar (x * η a) : ℂ)‖
/-- A run in which `w` is uniform. The values `z` and `v` are shown, and with the masks they fix `y` and `w`. Outside the places `I` a
coefficient of `y` moves with its mask by a map that reads `z` alone, and outside `J` a coefficient of `w` falls by its mask. -/
structure Run (Z V : Type) [Fintype Z] [Fintype V] where
  y : Z → V → Vec 5 (Fin 32768 → Fq)
  w : Z → V → Vec 6 (Fin 8192 → Fq)
  I : Z → V → Finset (Fin (5 * 256))
  J : Z → V → Finset (Fin (6 * 256))
  η : Z → Vec 5 (Fin 32768 → Fq)
  hy : ∀ z v i, i ∉ I z v → ∃ c, ∀ a, y z v i a = c + η z i a
  hw : ∀ z v k, k ∉ J z v → ∃ c, ∀ a, w z v k a = c - (a.val : Fq)
  flat : ∀ z (g : Vec 5 Fq → Vec 6 Fq → Masks → ℂ),
    (𝔼 v, 𝔼 m : Masks, g (fun i => y z v i (m.1 i)) (fun k => w z v k (m.2 k)) m) =
      𝔼 v, 𝔼 m : Masks, 𝔼 u, g (fun i => y z v i (m.1 i)) u m
namespace Run
variable {Z V : Type} [Fintype Z] [Fintype V] (r : Run Z V)
/-- A test with values in `[-1, 1]` that reads the masks on `I` and `J` alone. -/
def Reads (D : Z → V → Masks → ℝ) : Prop := (∀ z v m, |D z v m| ≤ 1) ∧
  ∀ z v (m m' : Masks), (∀ i ∈ r.I z v, m.1 i = m'.1 i) → (∀ k ∈ r.J z v, m.2 k = m'.2 k) → D z v m = D z v m'
/-- What the frequencies `S` add to the mean of a test. -/
def gap (A : Mat) (S : Finset (Vec 6 Fq)) (D : Z → V → Masks → ℝ) : ℝ :=
  ‖𝔼 z, 𝔼 v, 𝔼 m : Masks, wave A S (fun i => r.y z v i (m.1 i)) (fun k => r.w z v k (m.2 k)) * D z v m‖
/-- Places join `I` and `J` seldom enough. -/
def Mixes : Prop := ∀ (f : Vec 6 Fq) (x : Vec 5 Fq),
  (𝔼 z, 𝔼 v, (∏ k ∈ (r.J z v)ᶜ, dir 8192 (f k)) * ∏ i ∈ (r.I z v)ᶜ, spread (r.η z i) (x i)) ≤
    (∏ k, mix chiR (dir 8192) (f k)) * ∏ i, mix chiZ (dir 32768) (x i)
end Run
/-- The bound by moduli. -/
def Moduli : Prop := ∀ (Z V : Type) [Fintype Z] [Fintype V] [Nonempty Z] [Nonempty V] (r : Run Z V) A S D, r.Reads D →
  r.gap A S D ≤ ∑ f ∈ S, 𝔼 z, 𝔼 v, (∏ k ∈ (r.J z v)ᶜ, dir 8192 (f k)) * ∏ i ∈ (r.I z v)ᶜ, spread (r.η z i) (adj A f i)
/-- The bound by squares, for a test that vanishes outside the patterns `P`. -/
def Squares : Prop := ∀ (Z V : Type) [Fintype Z] [Fintype V] [Nonempty Z] [Nonempty V] (r : Run Z V) A S D
    (P : Finset (Finset (Fin (5 * 256)) × Finset (Fin (6 * 256)))), r.Reads D → (∀ z v m, D z v m ≠ 0 → (r.I z v, r.J z v) ∈ P) →
  r.gap A S D ≤ √(𝔼 z, ∑ p ∈ P, ∑ f ∈ S, (∏ k ∈ p.2ᶜ, dir 8192 (f k) ^ 2) * ∏ i ∈ p.1ᶜ, spread (r.η z i) (adj A f i) ^ 2)
def openGap (A : Mat) : ℝ := part 1 85 (mix chiZ (dir 32768)) (mix chiR (dir 8192)) A +
  (√(2 ^ 976 * part 86 128 (lift (1 / 2 ^ 8) (dir 32768)) (lift (1 / 2 ^ 8) (dir 8192)) A) +
    √(2 ^ 1921 * part 129 256 (lift (1 / 2 ^ 16) (dir 32768)) (lift (1 / 2 ^ 16) (dir 8192)) A))
def stopGap (G : Fq → ℝ) (A : Mat) : ℝ := part 1 85 (mix chiZ (dir 32768)) (mix chiR (dir 8192)) A +
  (√(2 ^ 1033 * part 86 128 G (lift (1 / 2 ^ 7) (dir 8192)) A) +
    √(2 ^ 1886 * part 129 160 G (lift (1 / 2 ^ 13) (dir 8192)) A) +
    √(2 ^ 2031 * part 161 256 G (lift (1 / 2 ^ 14) (dir 8192)) A))
/-- Attempts that open a band of at most 120 places. -/
def OpenBound : Prop := ∀ (Z V : Type) [Fintype Z] [Fintype V] [Nonempty Z] [Nonempty V] (r : Run Z V) A D, r.Reads D →
  r.Mixes → (∀ z i a, r.η z i a = -(a.val : Fq)) → (∀ z v m, D z v m ≠ 0 → #(r.I z v) + #(r.J z v) ≤ 120) →
  r.gap A (univ.erase 0) D ≤ openGap A
/-- Attempts that stop, with at most 145 places of `w` given away in the analysis. -/
def StopBound : Prop := ∀ (Z V : Type) [Fintype Z] [Fintype V] [Nonempty Z] [Nonempty V] (r : Run Z V) A D (G : Fq → ℝ),
  r.Reads D → r.Mixes → (∀ z v, r.I z v = ∅) → (∀ x : Vec 5 Fq, (𝔼 z, ∏ i, spread (r.η z i) (x i) ^ 2) ≤ ∏ i, G (x i)) →
  (∀ z v m, D z v m ≠ 0 → #(r.J z v) ≤ 145) → r.gap A (univ.erase 0) D ≤ stopGap G A

/-! ## The two runs -/
/-- The nonce of a wide value. -/
def nonceOf (xi : Fq) : Fq := ((xi.val / 8 : ℕ) : Fq) - 523776
/-- The coefficient of `w` that `x` and `w₁` fix: `x = 16 (w + 261880) + u` and `w₁ = u - lift x`. -/
def commitOf (d : Fq) (w1 : ZMod 16) (x : Fq) : Fq :=
  (x - ((w1 + (Online.lift d x : ℤ) : ZMod 16).val : Fq)) / 16 - 261880
/-- The density of the true run against the run with a uniform `w`, less 1, at a view with its masks. -/
def excess (A : Mat) (s : Pair) (c : Fin 256 → ℤ) (d : Vec 6 Fq) (v : View) (m : Masks) : ℂ :=
  wave A (univ.erase 0) (fun i => nonceOf (v.2.1 i - 8 * ((m.1 i).val : Fq) - (8 • scale c (modq s.1) : Vec 5 Fq) i))
    fun k => commitOf (d k) (v.1 k) (v.2.2 k - 16 * ((m.2 k).val : Fq) + (16 • scale c (modq s.2) : Vec 6 Fq) k)
/-- A test of the view alone, as for attempts that stop. -/
def Stopped : Prop := ∃ G, Spread 32768 (8 * 32767 / q) G ∧ ∀ (A : Mat) (s : Pair) (c : Vec 6 (ZMod 16) → Fin 256 → ℤ)
  (d : Vec 6 Fq) (D : View → ℝ), (∀ v, |D v| ≤ 1) →
  ‖𝔼 v : View, 𝔼 m : Masks, excess A s (c v.1) d v m * D v‖ ≤ 2 * stopGap G A + 2 / 2 ^ 208
end Gyre.Band
