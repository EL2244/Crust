import Ml87.Glaze.Centred.Game.Proof.Fixed.Clenshaw
-- A copy of `Glaze.Centred.Game.Proof.Fixed.Powers` at the constants of ML-DSA-87.
/-! # Polynomials with integer coefficients in `w = 2x`, and their Chebyshev series in `x` -/
noncomputable section
namespace Glaze.Game.Fixed.Tail
open Real

/-- `∑ p_k w^k`. -/
def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, w => a + w * ev p w
def evInt (p : List ℤ) (w : ℤ) : ℤ := p.foldr (fun a r => a + w * r) 0
def mul (p q : List ℤ) : List ℤ := p.foldr (fun a r => plus (times a q) (0 :: r)) []
def der : List ℤ → List ℤ
  | [] => []
  | _ :: p => plus p (0 :: der p)
def inBasis (p : List ℤ) : List ℤ := p.foldr (fun a r => plus [a] (twice r)) []
def clenshaw (c : List ℤ) : List ℤ × List ℤ := c.foldr (fun a b => (plus [a] (plus (0 :: b.1) (times (-1) b.2)), b.1)) ([], [])
/-- Twice the series. -/
def inPowers (c : List ℤ) : List ℤ := plus (times 2 (clenshaw c).1) (0 :: times (-1) (clenshaw c).2)
def Within (c : List ℤ) (lo hi : ℤ) : Prop := lo ≤ c.headD 0 - weight c.tail ∧ c.headD 0 + weight c.tail ≤ hi
instance (c : List ℤ) (lo hi : ℤ) : Decidable (Within c lo hi) := instDecidableAnd

variable {w : ℝ}

theorem ev_int (w : ℤ) : ∀ p : List ℤ, ev p w = evInt p w
  | [] => by simp [ev, evInt]
  | a :: p => by rw [ev, ev_int w p, evInt, evInt, List.foldr_cons]; push_cast; rfl
theorem ev_plus : ∀ p q : List ℤ, ev (plus p q) w = ev p w + ev q w
  | [], _ => by simp [plus, ev]
  | _ :: _, [] => by simp [plus, ev]
  | a :: p, b :: q => by simp only [plus, ev, ev_plus p q, Int.cast_add]; ring
theorem ev_times (k : ℤ) : ∀ p : List ℤ, ev (times k p) w = k * ev p w
  | [] => by simp [times, ev]
  | a :: p => by
    have := ev_times k p
    simp only [times, List.map_cons, ev, Int.cast_mul] at this ⊢
    rw [this]; ring
theorem ev_mul (q : List ℤ) : ∀ p : List ℤ, ev (mul p q) w = ev p w * ev q w
  | [] => by simp [mul, ev]
  | a :: p => by rw [mul, List.foldr_cons, ← mul, ev_plus, ev_times, ev, ev, ev_mul q p]; push_cast; ring
theorem ev_der : ∀ p : List ℤ, HasDerivAt (ev p) (ev (der p) w) w
  | [] => hasDerivAt_const w 0
  | a :: p => by
    rw [der, ev_plus, ev]
    exact (((hasDerivAt_id w).mul (ev_der p)).const_add (a : ℝ)).congr_deriv (by simp)
theorem series_inBasis : ∀ p : List ℤ, series (inBasis p) (w / 2) = ev p w
  | [] => rfl
  | a :: p => by rw [inBasis, List.foldr_cons, ← inBasis, series_plus, series_single, series_twice, series_inBasis p, ev]; ring
theorem ev_clenshaw : ∀ (c : List ℤ) (n : ℤ),
    seriesFrom (w / 2) n c = ev (clenshaw c).1 w * cheb n (w / 2) - ev (clenshaw c).2 w * cheb (n - 1) (w / 2)
  | [], _ => by simp [seriesFrom, clenshaw, ev]
  | a :: c, n => by
    rw [seriesFrom, ev_clenshaw c, clenshaw, clenshaw, List.foldr_cons, ← clenshaw, cheb_add_one, add_sub_cancel_right]
    simp only [ev_plus, ev_times, ev]
    push_cast; ring
theorem ev_inPowers (c : List ℤ) : ev (inPowers c) w = 2 * series c (w / 2) := by
  rw [series, ev_clenshaw, zero_sub, cheb_zero, cheb_neg_one, inPowers, ev_plus, ev, ev_times, ev_times]
  push_cast; ring

theorem half (h : w ∈ Set.Icc (-2 : ℝ) 2) : |w / 2| ≤ 1 := abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
theorem ev_le {p : List ℤ} {B : ℤ} (hB : weight (inBasis p) ≤ B) (h : w ∈ Set.Icc (-2 : ℝ) 2) : |ev p w| ≤ B :=
  series_inBasis p ▸ (abs_series_le _ (half h)).trans (Int.cast_le.2 hB)
theorem Within.mem {c : List ℤ} {lo hi : ℤ} (hc : Within c lo hi) {x : ℝ} (h : |x| ≤ 1) : lo ≤ series c x ∧ series c x ≤ hi := by
  have a := (Int.cast_le (R := ℝ)).2 hc.1
  have b := (Int.cast_le (R := ℝ)).2 hc.2
  have e := abs_le.1 (abs_seriesFrom_le (M := 1) c.tail 1 fun k _ => abs_cheb_le_one h k)
  have s : series c x = c.headD 0 + seriesFrom x (1 : ℕ) c.tail := by cases c <;> simp [series, seriesFrom]
  push_cast at a b
  constructor <;> linarith [e.1, e.2]
theorem cheb_le_two {x : ℝ} (h : |x| ≤ 1 + 2⁻¹ ^ 20) {k : ℕ} (hk : k ≤ 128) : |cheb k x| ≤ 2 := by
  have : (k : ℝ) ≤ 128 := by exact_mod_cast hk
  refine (abs_cheb_le_exp (by positivity) h k).trans ((exp_le_exp.2 ?_).trans_eq (exp_log two_pos))
  push_cast
  nlinarith [log_two_gt_d9, k.cast_nonneg (α := ℝ)]
theorem series_le_two {c : List ℤ} (hc : c.length ≤ 128) {x : ℝ} (h : |x| ≤ 1 + 2⁻¹ ^ 20) : |series c x| ≤ weight c * 2 :=
  abs_series_le_of c fun _ hk => cheb_le_two h (hk.le.trans hc)

end Glaze.Game.Fixed.Tail
