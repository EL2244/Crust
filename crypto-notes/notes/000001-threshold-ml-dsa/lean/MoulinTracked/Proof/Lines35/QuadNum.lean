import MoulinTracked.Proof.Lines35.Expand
import MoulinTracked.Proof.Lines35.QuadFour
import MoulinTracked.Proof.Lines35.SharpCls

open Matrix Finset
open scoped Classical

namespace MoulinTracked.Proof.Lines35.Quad

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Lines35.Sharp

def aw (τ k : ℕ) : ℤ := if k < 4 then 0 else weight τ k ^ 2
noncomputable def av (l : Fin H) (k : Fin 93) : ℝ := (aw (lineType l) k : ℝ) / 5981
def star {K : Type} [Ring K] [LinearOrder K] (g : ℕ → K) : K := 21 * g 0 + max (g 0) (max (g 1) (g 2)) + 13 * g 2
def ph (k : ℕ) : ℤ := if k < 4 then 1 else ([8269, 7414, 7414, 7414, 7414, 7414, 8361, 8361, 8361, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 6876, 7999, 7999, 7999, 7999, 7999, 7999, 7999, 7999, 7999, 7999, 7999, 7418, 10000, 10000, 10000] : List ℤ).getD (k - 4) 1
def pw (τ n : ℕ) : ℤ := ∑ k ∈ range 93, aw τ k ^ n
def gq (k τ : ℕ) : ℤ := aw τ k * (∑ j ∈ range 93, aw τ j * ph j - aw τ k * ph k)
def mt (τ : ℕ) : ℤ := ∑ k ∈ range 93, aw τ k ^ 2 * star fun σ => aw σ k ^ 2
def tot (g : ℕ → ℤ) : ℤ := 407345 * g 0 + 0 * g 1 + 268495 * g 2

lemma c_mu : ∀ k < 93, 0 < ph k ∧ (∀ τ < 3, 0 ≤ gq k τ) ∧ 100000 * star (gq k) ≤ 39308 * 5981 ^ 2 * ph k := by
  decide +kernel
lemma c_two : 1000 * tot (fun τ => pw τ 2 ^ 2 - pw τ 4) ≤ 89981 * 5981 ^ 4 := by decide +kernel
lemma c_three : 1000 * tot (fun τ => pw τ 2 ^ 3) ≤ 1060 * 5981 ^ 6 := by decide +kernel
lemma c_u : ∀ τ < 3, pw τ 2 ≤ 415589 := by decide +kernel
lemma c_four : 10000 * (tot (fun τ => pw τ 2 ^ 4) + 2 * (415589 ^ 2 * tot mt) + 19321 * Ncyc false false false false) ≤
    961 * 5981 ^ 8 := by decide +kernel

lemma aw_nn (τ k : ℕ) : 0 ≤ aw τ k := by unfold aw; split_ifs <;> positivity
lemma av_nn (l : Fin H) (k : Fin 93) : 0 ≤ av l k := div_nonneg (by exact_mod_cast aw_nn _ _) (by norm_num)
lemma type_lt (l : Fin H) : lineType l < 3 := by rw [type_eq]; exact Nat.lt_succ_of_le (PRO_kind l)

lemma sum_type (g : ℕ → ℝ) : ∑ l : Fin H, g (lineType l) = 407345 * g 0 + 0 * g 1 + 268495 * g 2 := by
  simp only [type_eq]; exact R1.sum_kind_PRO g

lemma sum_tot (g : ℕ → ℤ) (c : ℝ) : ∑ l : Fin H, (g (lineType l) : ℝ) / c = tot g / c := by
  rw [sum_type fun τ => (g τ : ℝ) / c, tot]; push_cast; ring

lemma dir_val (l : Fin H) : (dir l).val = (lineOf l).1 := congrArg Prod.fst (dirOf_eq l)

lemma dir_inj {l m : Fin H} {k : Fin 93} (h : point l k = point m k) (hd : dir l = dir m) : l = m :=
  same_dir PRO_good (by rw [← point_eq, ← point_eq]; exact h) (congrArg Fin.val hd)

lemma by_dir {ι : Type} [DecidableEq ι] (F : Finset ι) (dr : ι → Fin 35) (inj : ∀ l ∈ F, ∀ m ∈ F, dr l = dr m → l = m)
    (g : ι → ℝ) (G : Fin 35 → ℝ) (h0 : ∀ d, 0 ≤ G d) (h : ∀ l, g l ≤ G (dr l)) : ∑ l ∈ F, g l ≤ ∑ d, G d :=
  (sum_le_sum fun l _ => h l).trans ((sum_image (g := dr) (f := G) inj).symm.le.trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun d _ _ => h0 d))

lemma through (g : ℕ → ℝ) (hg : ∀ τ < 3, 0 ≤ g τ) (k : Fin 93) (P : Point) :
    ∑ l : Fin H, (if point l k = P then g (lineType l) else 0) ≤ star g := by
  have g0 := hg 0 (by norm_num); have g2 := hg 2 (by norm_num)
  rw [← sum_filter]
  refine (by_dir (ι := Fin H) _ (fun l => dir l) (fun l hl m hm => dir_inj ((mem_filter.1 hl).2.trans (mem_filter.1 hm).2.symm)) _
    (fun d => if d.val < 21 then g 0 else if d.val < 22 then max (g 0) (max (g 1) (g 2)) else g 2)
    (fun d => by split_ifs; exacts [g0, le_max_of_le_left g0, g2]) fun l => ?_).trans (le_of_eq ?_)
  · have h3 := type_lt l
    rw [dir_val]
    split_ifs with h1 h2
    · rw [lineType, typeOf, if_pos h1]
    · generalize lineType l = τ at h3
      interval_cases τ <;> simp
    · rw [lineType, typeOf, if_neg h1, if_pos (not_lt.1 h2)]
  · rw [Fin.sum_univ_eq_sum_range (fun d => if d < 21 then g 0 else if d < 22 then max (g 0) (max (g 1) (g 2)) else g 2)]
    simp [sum_range_succ, star]; ring

lemma star_cast (g : ℕ → ℤ) (c : ℝ) (hc : 0 ≤ c) : star (fun τ => (g τ : ℝ) / c) = (star g : ℤ) / c := by
  simp only [star, max_div_div_right hc]; push_cast; ring

lemma av_pow (l : Fin H) (n : ℕ) : ∑ k, av l k ^ n = (pw (lineType l) n : ℝ) / 5981 ^ n := by
  simp only [av, div_pow, ← sum_div, pw]
  rw [Fin.sum_univ_eq_sum_range (fun k => (aw (lineType l) k : ℝ) ^ n)]; push_cast; rfl

theorem schur (P : Point) : (Jm lines av *ᵥ fun Q => (ph Q.1 : ℝ)) P ≤ 39308 / 100000 * (ph P.1 : ℝ) := by
  obtain ⟨-, h1, h2⟩ := c_mu P.1 P.1.2
  rw [Jm_mulVec, sum_comm, sum_eq_single P.1 (fun k _ hk => sum_eq_zero fun l _ => if_neg fun h => hk (congrArg Prod.fst h))
    (by simp)]
  refine le_trans (le_of_eq (sum_congr rfl fun l _ => ?_)) ((through (fun τ => (gq P.1 τ : ℝ) / 5981 ^ 2)
    (fun τ hτ => div_nonneg (by exact_mod_cast h1 τ hτ) (by norm_num)) P.1 P).trans ?_)
  · refine if_congr Iff.rfl ?_ rfl
    show av l P.1 * (∑ j : Fin 93, av l j * (ph j : ℝ) - av l P.1 * (ph P.1 : ℝ)) = _
    simp only [av, div_mul_eq_mul_div, ← sum_div, gq]
    rw [Fin.sum_univ_eq_sum_range (fun j => (aw (lineType l) j : ℝ) * ph j)]; push_cast; ring
  · rw [star_cast _ _ (by norm_num), div_le_iff₀ (by norm_num)]
    have : (100000 : ℝ) * (star (gq P.1) : ℤ) ≤ 39308 * 5981 ^ 2 * ph P.1 := by exact_mod_cast h2
    linarith

theorem tr2 : (Jm lines av ^ 2).trace ≤ 89981 / 1000 := by
  rw [trace_two geo, sum_congr rfl fun l _ => show us av l ^ 2 - ∑ k, av l k ^ 4 =
    ((pw (lineType l) 2 ^ 2 - pw (lineType l) 4 : ℤ) : ℝ) / 5981 ^ 4 by rw [us, av_pow, av_pow]; push_cast; ring,
    sum_tot fun τ => pw τ 2 ^ 2 - pw τ 4, div_le_div_iff₀ (by norm_num) (by norm_num), mul_comm]
  exact_mod_cast c_two

theorem tr3 : (Jm lines av ^ 3).trace ≤ 1060 / 1000 := by
  refine (trace_three geo).trans ?_
  rw [sum_congr rfl fun l _ => show us av l ^ 3 = ((pw (lineType l) 2 ^ 3 : ℤ) : ℝ) / 5981 ^ 6 by
    rw [us, av_pow]; push_cast; ring, sum_tot fun τ => pw τ 2 ^ 3, div_le_div_iff₀ (by norm_num) (by norm_num), mul_comm]
  exact_mod_cast c_three

lemma meet_tot : meet lines av ≤ tot mt / 5981 ^ 4 := by
  rw [← sum_tot]
  refine sum_le_sum fun l _ => ?_
  rw [mt, ← Fin.sum_univ_eq_sum_range (fun k => aw (lineType l) k ^ 2 * star fun σ => aw σ k ^ 2)]
  push_cast
  rw [sum_div]
  refine sum_le_sum fun k _ => ?_
  have h := through (fun τ => ((aw τ k ^ 2 : ℤ) : ℝ) / 5981 ^ 2) (fun τ _ => by positivity) k (point l k)
  rw [star_cast (fun τ => aw τ k ^ 2) _ (by norm_num)] at h
  refine (mul_le_mul_of_nonneg_left (le_trans (le_of_eq (sum_congr rfl fun m _ => if_congr eq_comm ?_ rfl)) h)
    (sq_nonneg _)).trans (le_of_eq ?_)
  · rw [av]; push_cast; ring
  · rw [av]; ring

lemma pair_le (l m : Fin H) (k : Fin 93) :
    av l k * av m k ≤ (fw false (cat (dir l)) (cat (dir m)) k : ℝ) / 5981 ^ 2 := by
  by_cases h : k.val < 4
  · rw [av, aw, if_pos h]; simp only [Int.cast_zero, zero_div, zero_mul]
    exact div_nonneg (by exact_mod_cast fw_nn _ _ _ _) (by norm_num)
  have e : ∀ n : Fin H, av n k ≤ (ew (cat (dir n)) k : ℝ) / 5981 := fun n => by
    have : oL lines n k ≤ (ew (cat (dir n)) k : ℝ) / 6422 := by rw [lines_eq]; exact oL_ew n k
    rw [oL, if_neg h, div_le_div_iff_of_pos_right (by norm_num)] at this
    rw [av, aw, if_neg h]
    refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) this) (by norm_num)
    simp only [lines, if_neg h]; push_cast; rfl
  rw [fw, if_pos (by simpa using h)]
  refine (mul_le_mul (e l) (e m) (av_nn _ _) ((av_nn _ _).trans (e l))).trans (le_of_eq ?_)
  push_cast; ring

lemma cyc_le : ∑ t ∈ univ.filter (Closed lines), cw8 av t ≤ 19321 * (Ncyc false false false false : ℝ) / 5981 ^ 8 := by
  have h := class_le false false false false
  rw [← lines_eq] at h
  refine le_trans (sum_le_sum fun t _ => ?_) ((sum_div _ _ _).symm.le.trans (div_le_div_of_nonneg_right h (by norm_num)))
  have n := fun l m k => mul_nonneg (av_nn l k) (av_nn m k)
  have p := fun l m k => (n l m k).trans (pair_le l m k)
  refine (mul_le_mul (mul_le_mul (mul_le_mul (pair_le _ _ _) (pair_le _ _ _) (n _ _ _) (p _ _ _)) (pair_le _ _ _) (n _ _ _)
    (mul_nonneg (p _ _ _) (p _ _ _))) (pair_le _ _ _) (n _ _ _)
    (mul_nonneg (mul_nonneg (p _ _ _) (p _ _ _)) (p _ _ _))).trans (le_of_eq ?_)
  simp only [th, dirs]; ring

theorem tr4 : (Jm lines av ^ 4).trace ≤ 961 / 10000 := by
  refine (trace_four geo av_nn (m := 415589 / 5981 ^ 2) fun l => ?_).trans ?_
  · rw [us, av_pow]; exact div_le_div_of_nonneg_right (by exact_mod_cast c_u _ (type_lt l)) (by norm_num)
  rw [sum_congr rfl fun l _ => show us av l ^ 4 = ((pw (lineType l) 2 ^ 4 : ℤ) : ℝ) / 5981 ^ 8 by
    rw [us, av_pow]; push_cast; ring, sum_tot fun τ => pw τ 2 ^ 4]
  have h : (10000 : ℝ) * (tot (fun τ => pw τ 2 ^ 4) + 2 * (415589 ^ 2 * tot mt) + 19321 * Ncyc false false false false) ≤
      961 * 5981 ^ 8 := by exact_mod_cast c_four
  have := meet_tot
  have := cyc_le
  linarith

end MoulinTracked.Proof.Lines35.Quad
