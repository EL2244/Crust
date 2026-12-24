import Moulin.Proof.Engine.KerSq
import MoulinUnaided.Proof.Whole.Channels.ComPlantLaw
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical Finset Real
open _root_.Common (each gauss)
open Moulin.Engine.End (eltP)
open scoped ENNReal

def square (y : O) : ℤ := ∑ k ∈ range 256, co y (64 * k) ^ 2
theorem capped_of_short {e : Fin 142 → O} (h : ∑ i, square (e i) ≤ 472583) : Capped e := by
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 142)) ×ˢ range 256) (f := fun y => |co (e y.1) (64 * y.2)|)
  rw [sum_product, sum_product, card_product, card_univ, Fintype.card_fin, card_range] at cs
  simp only [sq_abs] at cs
  have e1 : ((∑ i, ∑ k ∈ range 256, (co (e i) (64 * k)).natAbs : ℕ) : ℤ) = ∑ i, ∑ k ∈ range 256, |co (e i) (64 * k)| := by
    simp only [Nat.cast_sum, Int.natCast_natAbs]
  unfold Capped
  unfold square at h
  rw [← e1] at cs
  generalize ∑ i, ∑ k ∈ range 256, (co (e i) (64 * k)).natAbs = a at cs ⊢
  generalize ∑ i, ∑ k ∈ range 256, co (e i) (64 * k) ^ 2 = b at cs h
  push_cast at cs
  by_contra hn
  have : (131071 : ℤ) ≤ a := by omega
  nlinarith
def tilt (x : ℤ) : ℝ≥0∞ := .ofReal (exp (1 / 100 * x))
theorem tilt_sum {ι : Type} (s : Finset ι) (f : ι → ℤ) : tilt (∑ i ∈ s, f i) = ∏ i ∈ s, tilt (f i) := by
  simp only [tilt, Int.cast_sum, mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
theorem mean_tilt_draw : mean (gauss 3.2 0) (fun x => tilt (x ^ 2)) ≤ .ofReal (exp 0.12) := by
  simp only [tilt, Int.cast_pow]
  refine (Ker.gauss_sq (by norm_num) (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ (quadratic_le_exp_of_nonneg (by norm_num))
  rw [inv_le_comm₀ (sqrt_pos.2 (by norm_num)) (by norm_num)]
  exact le_sqrt_of_sq_le (by norm_num)
theorem square_poly (v : Fin (16384 / 64) → ℤ) : square (poly 64 (nth v)) = ∑ i, v i ^ 2 := by
  rw [square, show range 256 = range (16384 / 64) from rfl, ← Fin.sum_univ_eq_sum_range fun k => co (poly 64 (nth v)) (64 * k) ^ 2]
  simp only [Base.co_poly_nth]
theorem mean_tilt_elt : mean (eltP 64 (gauss 3.2 0)) (fun y => tilt (square y)) ≤ .ofReal (exp 0.12) ^ 256 := by
  rw [eltP, mean_map]
  simp only [square_poly, tilt_sum]
  rw [Base.mean_each_prod (fun _ => gauss 3.2 0) fun _ x => tilt (x ^ 2), prod_const, card_univ, Fintype.card_fin]
  exact pow_le_pow_left' mean_tilt_draw _
theorem capTail : mean (rowP 142 (gauss 3.2 0)) (fun e => if Capped e then 0 else 1) ≤ 1 / 2 ^ 431 := by
  have h1 : mean (rowP 142 (gauss 3.2 0)) (fun e => tilt (∑ i, square (e i))) ≤ (ENNReal.ofReal (exp 0.12) ^ 256) ^ 142 := by
    simp only [tilt_sum]
    rw [rowP, Base.mean_each_prod (fun _ => eltP 64 (gauss 3.2 0)) fun _ y => tilt (square y), prod_const, card_univ,
      Fintype.card_fin]
    exact pow_le_pow_left' mean_tilt_elt _
  have h2 := Ker.mean_lt_le (rowP 142 (gauss 3.2 0)) (fun e => (∑ i, square (e i) : ℤ)) ((472583 : ℤ) : ℝ) (t := 1 / 100)
    (by norm_num)
  simp only [Int.cast_le] at h2
  refine (mean_mono _ fun e _ => ?_).trans (h2.trans ((mul_le_mul' le_rfl h1).trans ?_))
  · split_ifs with a b b
    exacts [le_rfl, zero_le, absurd (capped_of_short b) a, le_rfl]
  have two : (2 : ℝ) ≤ exp (5 / 6) := le_trans (by norm_num) (quadratic_le_exp_of_nonneg (by norm_num))
  rw [← pow_mul, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
    one_div ((2 : ℝ≥0∞) ^ 431),    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_inv_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) two 431)))
  rw [← exp_nat_mul, ← exp_neg]
  exact exp_le_exp.2 (by norm_num)
theorem exact_le (Φ : ComKey → ℝ≥0∞) (hΦ : ∀ K, Φ K ≤ 1) :
    (mean matP fun A => mean (rowP 6 (gauss 3.2 0)) fun s => mean (rowP 142 (gauss 3.2 0)) fun e => Φ (planted A s e)) ≤
      mean (keyP True) (fun k => Φ k.1) + 1 / 2 ^ 431 := by
  simp only [keyP, if_true, mean_bind, mean_pure]
  rw [← mean_const matP (1 / 2 ^ 431), ← mean_add]
  refine mean_mono _ fun A _ => ?_
  rw [← mean_const (rowP 6 (gauss 3.2 0)) (1 / 2 ^ 431), ← mean_add]
  refine mean_mono _ fun s _ => le_trans ?_ (add_le_add le_rfl capTail)
  rw [← mean_add]
  refine mean_mono _ fun e _ => ?_
  by_cases h : Capped e
  · simp only [if_pos h, add_zero, le_refl]
  · rw [if_neg h, if_neg h]; exact le_add_left (hΦ _)
end MoulinUnaided.Whole.LatticeCommit
