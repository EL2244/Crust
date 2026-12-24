import Ml87.Glaze.Moulin.Proof.Engine.BaseEach
import Ml87.Glaze.Moulin.Proof.Engine.KerSq
-- A copy of `Moulin.Proof.Engine.KerRows`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset Real
open scoped ENNReal
variable {G : Setup} {ι : Type}
namespace Ker

def tilt (x : ℤ) : ℝ≥0∞ := .ofReal (exp (5 / 4096 * x))
def cap (m : ℕ) : ℝ≥0∞ := .ofReal (exp (0.01267 * m))
theorem tilt_add (x y : ℤ) : tilt (x + y) = tilt x * tilt y := by
  simp only [tilt, Int.cast_add, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
theorem tilt_sum (s : Finset ι) (f : ι → ℤ) : tilt (∑ i ∈ s, f i) = ∏ i ∈ s, tilt (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [tilt]
  | insert a s h ih => rw [sum_insert h, prod_insert h, tilt_add, ih]
theorem cap_pow (m n : ℕ) : cap m ^ n = cap (m * n) := by
  rw [cap, cap, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]; congr 2; push_cast; ring
theorem cap_mono {m n : ℕ} (h : m ≤ n) : cap m ≤ cap n := by unfold cap; gcongr
theorem mean_draw : mean (gauss 3.2 0) (fun x => tilt (x ^ 2)) ≤ cap 1 := by
  simp only [tilt, Int.cast_pow]
  refine (gauss_sq (by norm_num) (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans ?_ (quadratic_le_exp_of_nonneg (by norm_num))
  rw [inv_le_comm₀ (sqrt_pos.2 (by norm_num)) (by norm_num)]
  exact le_sqrt_of_sq_le (by norm_num)
theorem lenSq_poly {d n : ℕ} (h : d * n = 16384) (v : Fin (16384 / d) → ℤ) : lenSq (poly d (nth v)) = ∑ i, v i ^ 2 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hn : 16384 / d = n := by rw [← h, Nat.mul_div_cancel_left _ hd]
  refine (sum_of_injOn (fun i : Fin (16384 / d) => d * i.val) (fun i _ j _ e => Fin.ext (Nat.eq_of_mul_eq_mul_left hd e))
    (fun i _ => mem_range.2 ?_) (fun i _ hi => ?_) fun i _ => ?_).symm
  · exact ((Nat.mul_lt_mul_left hd).2 (i.2.trans_eq hn)).trans_eq h
  · rw [co_poly, if_neg, zero_pow two_ne_zero]
    rintro ⟨⟨j, rfl⟩, hj⟩
    rw [Nat.mul_div_cancel_left _ hd] at hj
    exact hi ⟨⟨j, hj⟩, by simp, rfl⟩
  · rw [co_poly, Nat.mul_div_cancel_left _ hd, if_pos ⟨dvd_mul_right _ _, i.2⟩, nth, dif_pos i.2]
theorem mean_family_le [Fintype ι] {β : Type} (p : PartyProg G β) (w : β → ℤ) {m : ℕ}
    (h : mean (lawOf (portLaw true) p) (fun x => tilt (w x)) ≤ cap m) (s : Finset ι) :
    mean (lawOf (portLaw true) (family fun _ : ι => p)) (fun v => tilt (∑ i ∈ s, w (v i))) ≤ cap (m * #s) := by
  have e (v : ι → β) : tilt (∑ i ∈ s, w (v i)) = ∏ i, if i ∈ s then tilt (w (v i)) else 1 := by
    rw [tilt_sum, prod_ite_mem, univ_inter]
  simp only [e]
  rw [mean_family_prod _ _ fun i x => if i ∈ s then tilt (w x) else 1, ← cap_pow, ← prod_const, ← univ_inter s,
    ← prod_ite_mem]
  refine prod_le_prod' fun i _ => ?_
  simp only [univ_inter]
  split_ifs
  · exact h
  · exact (mean_const _ _).le
theorem mean_hard : mean (lawOf (portLaw true) (hard (G := G) 16)) (fun x => tilt (lenSq x)) ≤ cap 1024 := by
  rw [hard, lawOf_elt_family, mean_map]
  simp only [lenSq_poly (d := 16) (n := 1024) rfl]
  refine (mean_family_le _ (· ^ 2) (m := 1) ?_ univ).trans (cap_mono (by simp))
  rw [draw, lawOf_call]
  exact mean_draw
theorem in_hard {x : O} (h : x ∈ (lawOf (portLaw true) (hard (G := G) 16)).support) : In 16 x := by
  rw [hard, lawOf_elt_family, PMF.mem_support_map_iff] at h
  obtain ⟨v, -, rfl⟩ := h
  exact In_poly (by norm_num) _
def row : PartyProg G ((Fin 6 → O) × (Fin 6 → O)) := do
  pure ((← family fun _ : Fin 6 => hard 16), (← family fun _ : Fin 6 => hard 16))
theorem mean_row : mean (lawOf (portLaw true) (row (G := G))) (fun r => tilt (len2 r.1 + len2 r.2)) ≤ cap 12288 := by
  have h := mean_family_le (G := G) (ι := Fin 6) _ lenSq mean_hard univ
  simp only [row, lawOf_bind, lawOf_pure, mean_bind, mean_pure, tilt_add, mean_mul, len2_eq]
  simp only [mul_comm (tilt _), mean_mul]
  refine (mul_le_mul' h h).trans ?_
  rw [← sq, cap_pow]
  exact cap_mono (by simp)
theorem in_row {r} (h : r ∈ (lawOf (portLaw true) (row (G := G))).support) (e : Fin 6) : In 16 (r.1 e) ∧ In 16 (r.2 e) := by
  simp only [row, lawOf_bind, lawOf_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, mem_support_family] at h
  obtain ⟨u, hu, v, hv, rfl⟩ := h
  exact ⟨in_hard (hu e), in_hard (hv e)⟩
theorem long_row (S : Finset (Party G)) (hS : #S ≤ 127) (g : Fin 32) :
    mean (lawOf (portLaw true) (family fun _ : Party G => family fun _ : Fin 32 => row (G := G)))
      (fun y => if ∑ c ∈ S, (len2 (y c g).1 + len2 (y c g).2) ≤ 4050 ^ 2 then 0 else 1) ≤ 1 / 2 ^ 300 := by
  have h1 := mean_family_le (row (G := G)) (fun r => len2 r.1 + len2 r.2) (m := 12288) mean_row {g}
  simp only [sum_singleton, card_singleton, mul_one] at h1
  have h2 := (mean_family_le (family fun _ : Fin 32 => row (G := G)) (fun v => len2 (v g).1 + len2 (v g).2)
    (m := 12288) h1 S).trans (cap_mono (Nat.mul_le_mul_left _ hS))
  have h3 := mean_lt_le (lawOf (portLaw true) (family fun _ : Party G => family fun _ : Fin 32 => row (G := G)))
    (fun y => (∑ c ∈ S, (len2 (y c g).1 + len2 (y c g).2) : ℤ)) ((4050 ^ 2 : ℤ) : ℝ) (t := 5 / 4096) (by norm_num)
  simp only [Int.cast_le] at h3
  refine h3.trans ((mul_le_mul' le_rfl h2).trans ?_)
  have two : (2 : ℝ) ≤ exp (5 / 6) := le_trans (by norm_num) (quadratic_le_exp_of_nonneg (by norm_num))
  rw [cap, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, one_div, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_inv_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) two 300)))
  rw [← exp_nat_mul, ← exp_neg]
  exact exp_le_exp.2 (by norm_num)
end Ker
open Moulin.Engine.Ker in
theorem rows : Rows := fun G hG => by
  rw [lawD_eq]
  calc _ ≤ mean (lawOf (portLaw true) (family fun _ : Party G => family fun _ : Fin 32 => row (G := G))) (fun y =>
        ∑ j : Party G, ∑ g : Fin 32, if ∑ c ∈ G.on (G.home j) ∩ G.C, (len2 (y c g).1 + len2 (y c g).2) ≤ 4050 ^ 2
          then 0 else 1) := mean_mono _ fun y hy => ?_
    _ ≤ ∑ j : Party G, ∑ g : Fin 32, 1 / 2 ^ 300 := by
      simp only [mean_sum]
      exact sum_le_sum fun j _ => sum_le_sum fun g _ => long_row _ (by have := hG.2 (G.home j); omega) g
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_eq_mul_inv (G.n : ℝ≥0∞), one_div, show (2 : ℝ≥0∞) ^ 300 = 2 ^ 5 * 2 ^ 295 from pow_add 2 5 295,
        ENNReal.mul_inv (by simp) (by simp), ← mul_assoc (_ : ℝ≥0∞) (2 ^ 5)⁻¹,
        show ((32 : ℕ) : ℝ≥0∞) = 2 ^ 5 by norm_num, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  split_ifs with h
  · exact zero_le
  · simp only [mem_support_family] at hy
    simp only [Trapdoor.Short, not_forall, not_and] at h
    obtain ⟨ρ, h⟩ := h
    obtain ⟨g, hg⟩ := h fun c g e => in_row (hy c g) e
    obtain ⟨j, hj⟩ : (G.on ρ ∩ G.C).Nonempty := nonempty_iff_ne_empty.2 fun e => hg (by rw [e, sum_empty]; norm_num)
    obtain rfl : G.home j = ρ := by simpa [Setup.on] using (mem_inter.1 hj).1
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ j))
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ g))
    rw [if_neg hg]
end Moulin.Engine
