import Sylvanite.Proof.Math.Live.SubGQuad
/-!
Tails of the squared norm and of the largest coordinate of a sub-Gaussian vector, also with rational constants, and
the exponent `quadExp` of `QuadTailV`.
-/
open Matrix Finset ENNReal
namespace Sylvanite.Live
open Privacy

variable {α ι κ : Type} [Fintype ι] [Fintype κ] {p : PMF α} {v : ℝ}

/-- Chi-square tail for at most `2 n` coordinates. -/
theorem SubG.norm_tail {X : α → ι → ℝ} (h : SubG p X v) (hv : 0 < v) {n : ℕ}
    (hn : Fintype.card ι ≤ 2 * n) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (T : ℝ) :
    Pr p (fun a => T < ∑ i, X a i ^ 2) ≤
      ENNReal.ofReal ((1 - u)⁻¹ ^ n * Real.exp (-(u * T / (2 * v)))) := by
  classical
  have := quadTail h hv (1 : Matrix ι ι ℝ) 0 (s := 1) (C := 0) (n := n) T one_pos h0 h1
    (fun x => by simp) (by simpa [one_apply] using (by exact_mod_cast hn)) (by simp)
  simp only [one_mulVec, Pi.zero_apply, add_zero] at this
  exact this.trans_eq (by congr 3; ring)

/-- The same with rational constants. -/
theorem SubG.norm_tail_num {X : α → ι → ℝ} {v u T : ℚ} (h : SubG p X v) (hv : 0 < v) {n : ℕ}
    (hn : Fintype.card ι ≤ 2 * n) (h0 : 0 ≤ u) (h1 : u < 1) :
    Pr p (fun a => (T : ℝ) < ∑ i, X a i ^ 2) ≤ ENNReal.ofReal (gammaUp n u (u * T / (2 * v))) :=
  le_gammaUp h0 h1 (Pr_le_one _ _) (h.norm_tail (by exact_mod_cast hv) hn (by exact_mod_cast h0)
    (by exact_mod_cast h1) T) (by push_cast; rfl)

/-- Some coordinate is at least `Z` in size, with rational constants. -/
theorem SubG.tail_max_num {X : α → ι → ℝ} {v Z : ℚ} (h : SubG p X v) (hv : 0 < v) (hZ : 0 ≤ Z) :
    Pr p (fun a => ∃ i, (Z : ℝ) ≤ |X a i|)
      ≤ ENNReal.ofReal (Fintype.card ι * (2 * expUp (-(Z ^ 2 / (2 * v))) : ℚ)) := by
  refine (h.tail_max (by exact_mod_cast hv) (by exact_mod_cast hZ)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have := exp_le_expUp (e := -(Z ^ 2 / (2 * v))) (neg_nonpos.2 (by positivity))
  push_cast at this ⊢
  gcongr

/-- The exponent of `QuadTailV`. -/
def quadExp (v s F V C u T : ℚ) : ℚ :=
  u / (2 * v * s) * (v * F + C / (1 - u) - T) + (u / (2 * s)) ^ 2 * V / (1 - u)

end Sylvanite.Live
