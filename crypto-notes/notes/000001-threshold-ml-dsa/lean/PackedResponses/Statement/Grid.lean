import Common.Smoothing.Statement
import PackedResponses.Statement.Locks
/-! # Packed responses: the grid, and the counts of sections 2 and 3

The draw of Lemma 3 of proofs/packed-responses.md, for the signer and for the simulated trial, its use in Lemma 1, and the
figures that Theorem 1 and Lemma 3 print. That Theorem 1 of proofs/rime-in-turns.md and Theorem 2 of proofs/rime-wider.md hold on a grid is left out. -/
noncomputable section
namespace PackedResponses
open Classical Finset Function Real Common Common.Smoothing
open scoped ENNReal

/-- The grid of step d holds the multiples of d under q - 1. -/
def OnGrid (d : ℕ) (t : Fq) : Prop := d ∣ t.val ∧ t.val < q - 1
/-- The normaliser: the sum of the normal density of deviation σ at the centre u over the integers x that put a + x on the grid. -/
def normaliser (d : ℕ) (σ u : ℝ) (a : Fq) : ℝ≥0∞ := ∑' x : ℤ, if OnGrid d (a + x) then .ofReal (density σ (x - u)) else 0
section
variable (d : ℕ) (σ₁ σ₂ N : ℝ) (A : Mat) (u : Vec 5 ℝ × Vec 6 ℝ) (t : Vec 6 Fq)
def first : PMF (Vec 5 ℤ) := each _ fun i => gauss σ₁ (u.1 i)
/-- The chance to keep the first part y. -/
def keep (y : Vec 5 ℤ) : ℝ≥0∞ := ∏ ι, normaliser d σ₂ (u.2 ι) ((A.app (modq y) - t) ι) / .ofReal N
/-- A kept draw: the first part given a keep, then each place of the second part on the integers that put A y + x - t on the grid.
The signer has u = 0 and t = 0, and the simulated trial has a centre, a shift and wider parts. -/
def gridDraw : PMF Pair := (kept (first σ₁ u) (keep d σ₂ N A u t)).bind fun y =>
  (y, ·) <$> each _ fun ι => given (gauss σ₂ (u.2 ι)) fun x => OnGrid d ((A.app (modq y) - t) ι + x)
end
/-- The smoothing factor e_s. -/
def es : ℝ := (1 + 1 / 2 ^ 110) / (1 - 1 / 2 ^ 110)
/-- **Lemma 3, the draw.** Let L d = 2 γ₂ and let N bound the normaliser. A kept draw has the law of the Gaussian pair given that
its image less t lies on the grid. For a good matrix, whose cosets are even within 2^-110 from the widths τ on, the masses of
the points of the grid lie within e_s of (16 L)^-1536, and the chance to keep within e_s of γ₀ = (16 L / q N)^1536. -/
def Grid : Prop := ∀ (L d : ℕ) (σ₁ σ₂ N : ℝ) (A : Mat) u t, L * d = 523776 → 1183 ≤ σ₁ → 0 < σ₂ → 0 < N →
  (∀ ι a, normaliser d σ₂ (u.2 ι) a ≤ .ofReal N) →
  gridDraw d σ₁ σ₂ N A u t = given (indep₂ (fun i => gauss σ₁ (u.1 i)) fun ι => gauss σ₂ (u.2 ι))
    (fun y => ∀ ι, OnGrid d ((image A y - t) ι)) ∧
  ∀ τ₁ ≤ σ₁, ∀ τ₂ ≤ σ₂, Smoothing.Even (1 / 2 ^ 110) τ₁ τ₂ A →
    (∀ w : Vec 6 Fq, (∀ ι, OnGrid d (w ι)) →
      let a : ℝ := (((Common.image A · - t) <$> gridDraw d σ₁ σ₂ N A u t) w).toReal * (16 * L : ℝ) ^ 1536
      1 / es ≤ a ∧ a ≤ es) ∧
    let γ := (mean (first σ₁ u) (keep d σ₂ N A u t)).toReal; let γ₀ := (16 * L / (q * N)) ^ 1536
    γ₀ / es ≤ γ ∧ γ ≤ es * γ₀
/-- The covariance of a nonce in turns and on a ramp. -/
def diag (σ₁ σ₂ : ℝ) : Matrix Place Place ℝ := .diagonal (Sum.elim (fun _ => σ₁ ^ 2) fun _ => σ₂ ^ 2)
/-- **The grid in Lemma 1.** On a diagonal covariance Q₀ is the Gaussian pair, and with the chance to keep as g the draw meets
the premise of Joined at γ₀ / e_s. That the second part is then drawn on the grid is a step with no cost, which no claim joins. -/
def GridFits : Prop := ∀ (σ₁ σ₂ : ℝ), 1183 ≤ σ₁ → 1183 ≤ σ₂ → plain (diag σ₁ σ₂) 0 = gauss₂ σ₁ σ₂ ∧
  ∀ (p L d : ℕ) (N : ℝ) (A : Mat), 1.37 * p ≤ σ₁ → L * d = 523776 → 0 < N → (∀ a, normaliser d σ₂ 0 a ≤ .ofReal N) →
    Smoothing.Even (1 / 2 ^ 110) σ₁ σ₂ A →
    Draw.Fits ⟨diag σ₁ σ₂, 0, fun y => keep d σ₂ N A 0 0 y.1⟩ p ((16 * L / (q * N)) ^ 1536 / es)

/-- **Figures of Lemma 3,** as arithmetic. The bound on fresh inputs for L ≥ 22 (that an interval holds at most L + 2 indices is
left out), the cap of 2^13 draws at a rate within e_s of 0.06, and Λ_c at this rate. The bound "under 0.02" of proofs/packed-responses.md holds for n K ≤ 432
at 2^64 sessions. Of the rows, only Rime's 5 of 5 has its K in Lean (Witness.gridLongRow). -/
def GridFigures : Prop := (∀ L : ℕ, 22 ≤ L → 2 ^ 48 * ((L + 2) / (16 * L) : ℝ) ^ 1536 < 1 / 2 ^ 5900) ∧
  (1 - 0.06 / es) ^ 2 ^ 13 < 1 / 2 ^ 700 ∧ cost (0.06 / es) ≤ 2 ^ (-78.4 : ℝ) ∧ 432 * 2 ^ 64 * cost (0.06 / es) < 0.02
/-- The count of calls of a packed response that Theorem 1 prints, among N holders with n workers. No program is tied to it. -/
def calls (N f n : ℕ) : ℕ := 2 * (N - 1).choose f + (n - 1) * (N - 2).choose f
/-- **Figures of Theorem 1,** as arithmetic. With no grid, at most 2^72 attempts and a draw that fails with a chance of at most
2^-12, the classes and the numbers of draws add under 0.011 up to nine workers and under 0.021 up to 17. The calls number under 2^17 up to 17 holders, so under
2^98 in all. One further figure is this file's own: they number under 2^12 up to 13 holders with f ≤ 4 and nine workers. -/
def Figures : Prop :=
  (∀ x ∈ [(9, 0.011), ((17, 0.021) : ℝ × ℝ)], x.1 * 2 ^ 72 * (cost (1 - 1 / 2 ^ 12) + 1 / 2 ^ 83) < x.2) ∧
  (∀ N ≤ 13, ∀ f ≤ 4, ∀ n ≤ 9, calls N f n < 2 ^ 12) ∧ (∀ N ≤ 17, ∀ f, ∀ n ≤ N, calls N f n < 2 ^ 17) ∧
  ∀ K < 2 ^ 13, ∀ c < 2 ^ 17, 2 ^ 68 * K * c < 2 ^ 98
end PackedResponses
