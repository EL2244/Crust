import Quantum.Weak.Proof.LuckCore
/-! # Two runs at two passes: the mass of the difference of their leaves -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M M_op M_shift)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

theorem sq_norm_mul_real (c : ℝ) (x : ℂ) : ‖(c : ℂ) * x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
theorem scale_sub_cut (w : ℝ) (P : S.Basis → Prop) (u : S.Basis → ℂ) :
    scale w P u = u - ((1 - w : ℝ) : ℂ) • cut P u := by
  funext z; simp only [scale, cut, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-- At one layer, the runs at w and w' move apart by no more than the weight that their tests take out, as a bound with
nonnegative terms. -/
theorem step_pair {w w' lam : ℝ} (h1 : w * w' ≤ 1) (hl : 0 < lam) (P : S.Basis → Prop) (a b : S.Basis → ℂ) :
    mass (scale w P a - scale w' P b) + (1 - w ^ 2) * mass (cut P a) + (1 - w' ^ 2) * mass (cut P b) ≤
      mass (a - b) + (1 - w * w') * (lam * mass (cut P a) + 1 / lam * mass (cut P b)) := by
  simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : P z
  · simp only [Pi.sub_apply, scale, cut, if_pos hz, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    set a1 := (a z).re; set a2 := (a z).im; set b1 := (b z).re; set b2 := (b z).im
    have key : 0 ≤ (1 - w * w') * (lam * (a1 * a1 + a2 * a2) + 1 / lam * (b1 * b1 + b2 * b2) - 2 * (a1 * b1 + a2 * b2)) := by
      refine mul_nonneg (by linarith) ?_
      have e : lam * (a1 * a1 + a2 * a2) + 1 / lam * (b1 * b1 + b2 * b2) - 2 * (a1 * b1 + a2 * b2) =
          ((lam * a1 - b1) ^ 2 + (lam * a2 - b2) ^ 2) / lam := by field_simp; ring
      rw [e]; positivity
    nlinarith [key]
  · simp [Pi.sub_apply, scale, cut, hz]

/-- Weights that sum to one bound the mass of a sum. -/
theorem mass_add_weights (x y : S.Basis → ℂ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    mass (x + y) ≤ mass x / p + mass y / (1 - p) := by
  have hq : 0 < 1 - p := by linarith
  have := mass_add_le x y (t := (1 - p) / p) (by positivity)
  have e1 : 1 + (1 - p) / p = 1 / p := by field_simp; ring
  have e2 : 1 + 1 / ((1 - p) / p) = 1 / (1 - p) := by
    have : (1 - p) ≠ 0 := by linarith
    field_simp; ring
  rw [e1, e2] at this; linarith [show mass x / p = 1 / p * mass x by ring, show mass y / (1 - p) = 1 / (1 - p) * mass y by ring]

theorem shift_sub (l : Finset (Fin S.K)) (v : S.X → S.V) (x y : S.Basis → ℂ) : shift l v x - shift l v y = shift l v (x - y) := by
  funext z; simp [shift]

variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β) (hit stop : σ → Q → Prop)
/-- The mass of the difference of the leaf vectors of the runs at w and w', over the leaves with no find in a layer. -/
def dd (w w' : ℝ) : Tree S Q R α → σ → (S.Basis → ℂ) → (S.Basis → ℂ) → ε → ℝ≥0∞
  | .ret _, _, u, v, _ => M (u - v)
  | .draw p k, s, u, v, e => ∑' b, p b * dd w w' (k b) s u v e
  | .ask x k, s, u, v, e => if hit s x then M (u - v) else if stop s x then M (u - v) else
      ∑' r, lawWith E (h x s) e r * dd w w' (k r.1.1) r.1.2 u v r.2
  | .act _ op k, s, u, v, e => ∑ o, dd w w' (k o) s (op o *ᵥ u) (op o *ᵥ v) e
  | .layer l f k, s, u, v, e => dd w w' k s (shift l (adds val h f s e) (scale w (Meets (hit s) l f) u))
      (shift l (adds val h f s e) (scale w' (Meets (hit s) l f) v)) e
end Quantum.Weak
