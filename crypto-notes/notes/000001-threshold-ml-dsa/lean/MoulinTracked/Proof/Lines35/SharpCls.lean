import MoulinTracked.Proof.Lines35.LibNamesHpA
import MoulinTracked.Proof.Lines35.SharpCnt

open Finset
open scoped BigOperators Classical

set_option maxRecDepth 4000

namespace MoulinTracked.Proof.Lines35.Sharp

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Signs35.Names.Tab

def cat (a : ℕ) : ℕ := if a < 21 then 0 else if a < 22 then 1 else 2

def ew (c x : ℕ) : ℤ := if x < 4 then 6422 else if c = 0 then weightOf 0 x ^ 2 else if c = 1 then wm x else weightOf 2 x ^ 2

def fw (s : Bool) (c c' x : ℕ) : ℤ := if decide (x < 4) = s then ew c x * ew c' x else 0

def nA (s : Bool) (c c' : ℕ) : ℤ := if s then 4 * 6422 ^ 2 else
  ([415589, 438524, 394649, 438524, 483536, 439661, 394649, 439661, 415541] : List ℤ).getD (3 * c + c') 0
def nB (s : Bool) (c c' : ℕ) : ℤ := if s then 2 * 6422 ^ 2 else
  ([48323, 50282, 42255, 50282, 57136, 50217, 42255, 50217, 48089] : List ℤ).getD (3 * c + c') 0

lemma c_norm : ∀ s : Bool, ∀ c < 3, ∀ c' < 3, ∑ x ∈ range 93, fw s c c' x ≤ nA s c c' ∧ 0 ≤ nB s c c' ∧
    ∑ x ∈ range 93, fw s c c' x ^ 2 ≤ nB s c c' ^ 2 := by decide +kernel

lemma ew_nn (c x : ℕ) : 0 ≤ ew c x := by
  unfold ew wm; split_ifs <;> positivity

lemma fw_nn (s : Bool) (c c' x : ℕ) : 0 ≤ fw s c c' x := by
  unfold fw; split_ifs
  · exact mul_nonneg (ew_nn _ _) (ew_nn _ _)
  · exact le_rfl

lemma cat_lt (a : ℕ) : cat a < 3 := by unfold cat; split_ifs <;> norm_num

lemma oL_ew (l : Fin PRO.H) (x : Fin 93) : oL PRO.lines l x ≤ (ew (cat (dir l)) x : ℝ) / 6422 := by
  unfold oL ew
  by_cases h : x.val < 4
  · simp [h]
  · rw [if_neg h, if_neg h]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have hk : PRO.kindN l = PRO.kind (dir l).val (PRO.dirOf l).2 := rfl
    rw [w_eq]
    by_cases h0 : (dir l).val < 21
    · rw [hk, Prof.kind, if_pos (show _ < PRO.type0 from h0), cat, if_pos h0, if_pos rfl]; push_cast; exact le_rfl
    · by_cases h1 : (dir l).val < 22
      · rw [cat, if_neg h0, if_pos h1, if_neg (by norm_num), if_pos rfl, ← w_eq]; exact w_le l x
      · rw [hk, Prof.kind, if_neg (show ¬ _ < PRO.type0 from h0), if_pos (show PRO.type2 ≤ _ from not_lt.1 h1), cat,
          if_neg h0, if_neg h1, if_neg (by norm_num), if_neg (by norm_num)]
        push_cast; exact le_rfl

def bB (s : Bool) (a b : ℕ) : ℤ := if a = b then 0 else nB s (cat a) (cat b)

def Ncyc (s0 s1 s2 s3 : Bool) : ℤ :=
  ∑ a ∈ range 35, ∑ c ∈ range 35, (∑ b ∈ range 35, bB s1 a b * bB s2 b c) * (∑ d ∈ range 35, bB s3 c d * bB s0 d a) +
  ∑ a ∈ range 35, ∑ b ∈ range 35, nA s0 (cat b) (cat a) * nA s1 (cat a) (cat b) * bB s2 b a * bB s3 a b

def th (s0 s1 s2 s3 : Bool) (a : Dirs) (p : Pos) : ℝ :=
  (fw s0 (cat a.2.2.2) (cat a.1) p.1 : ℝ) * fw s1 (cat a.1) (cat a.2.1) p.2.1 * fw s2 (cat a.2.1) (cat a.2.2.1) p.2.2.1 *
    fw s3 (cat a.2.2.1) (cat a.2.2.2) p.2.2.2

lemma th_nn (s0 s1 s2 s3 : Bool) (a : Dirs) (p : Pos) : 0 ≤ th s0 s1 s2 s3 a p := by
  unfold th
  exact_mod_cast mul_nonneg (mul_nonneg (mul_nonneg (fw_nn _ _ _ _) (fw_nn _ _ _ _)) (fw_nn _ _ _ _)) (fw_nn _ _ _ _)

lemma norm_real (s : Bool) (a b : ℕ) : ∑ x : Fin 93, (fw s (cat a) (cat b) x : ℝ) ≤ nA s (cat a) (cat b) ∧
    (0 : ℝ) ≤ nB s (cat a) (cat b) ∧ ∑ x : Fin 93, (fw s (cat a) (cat b) x : ℝ) ^ 2 ≤ (nB s (cat a) (cat b) : ℝ) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := c_norm s _ (cat_lt a) _ (cat_lt b)
  rw [← Fin.sum_univ_eq_sum_range (fun x => fw s (cat a) (cat b) x) 93] at h1
  rw [← Fin.sum_univ_eq_sum_range (fun x => fw s (cat a) (cat b) x ^ 2) 93] at h3
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

lemma bB_nn (s : Bool) (a b : ℕ) : (0 : ℝ) ≤ bB s a b := by
  unfold bB; split_ifs
  · simp
  · exact (norm_real s a b).2.1

lemma nA_nn (s : Bool) (a b : ℕ) : (0 : ℝ) ≤ nA s (cat a) (cat b) :=
  (sum_nonneg fun _ _ => by exact_mod_cast fw_nn _ _ _ _).trans (norm_real s a b).1

lemma sum_dirs (F : ℕ → ℕ → ℕ → ℕ → ℝ) : ∑ a : Dirs, F a.1 a.2.1 a.2.2.1 a.2.2.2 =
    ∑ a ∈ range 35, ∑ b ∈ range 35, ∑ c ∈ range 35, ∑ d ∈ range 35, F a b c d := by
  simp only [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]

theorem class_le (s0 s1 s2 s3 : Bool) :
    ∑ t ∈ univ.filter (Closed PRO.lines), th s0 s1 s2 s3 (dirs dir t) t.2 ≤ 19321 * (Ncyc s0 s1 s2 s3 : ℝ) := by
  refine (sum_closed _ (th_nn s0 s1 s2 s3)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let P : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => (bB s1 a b : ℝ) * bB s2 b c * (bB s3 c d * bB s0 d a)
  let R : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => if c = a then (if d = b then
    (nA s0 (cat b) (cat a) : ℝ) * nA s1 (cat a) (cat b) * bB s2 b a * bB s3 a b else 0) else 0
  have P0 : ∀ a b c d, 0 ≤ P a b c d := fun a b c d =>
    mul_nonneg (mul_nonneg (bB_nn _ _ _) (bB_nn _ _ _)) (mul_nonneg (bB_nn _ _ _) (bB_nn _ _ _))
  have R0 : ∀ a b c d, 0 ≤ R a b c d := fun a b c d => by
    simp only [R]; split_ifs
    exacts [mul_nonneg (mul_nonneg (mul_nonneg (nA_nn _ _ _) (nA_nn _ _ _)) (bB_nn _ _ _)) (bB_nn _ _ _), le_rfl, le_rfl]
  calc _ ≤ ∑ a ∈ univ.filter Turns, (P a.1 a.2.1 a.2.2.1 a.2.2.2 + R a.1 a.2.1 a.2.2.1 a.2.2.2) := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨n0, n1, n2, n3⟩ : Turns a := of_mem (mem_coe.2 ha)
        have v : ∀ {u v : Fin 35} (s : Bool), u ≠ v → bB s u v = nB s (cat u) (cat v) := fun s h =>
          if_neg fun e => h (Fin.ext e)
        refine (sol_le (fun e => n0 (dz_inj e)) (fun e => n1 (dz_inj e)) (fun e => n2 (dz_inj e)) (fun e => n3 (dz_inj e))
          _ _ _ _ (fun x => by exact_mod_cast fw_nn _ _ _ _) (fun x => by exact_mod_cast fw_nn _ _ _ _)
          (norm_real s0 _ _).2.1 (norm_real s1 _ _).2.1 (norm_real s2 _ _).2.1 (norm_real s3 _ _).2.1
          (norm_real s0 _ _).1 (norm_real s1 _ _).1 (norm_real s0 _ _).2.2 (norm_real s1 _ _).2.2
          (norm_real s2 _ _).2.2 (norm_real s3 _ _).2.2).trans ?_
        split_ifs with h
        · refine le_add_of_nonneg_of_le (P0 _ _ _ _) (le_of_eq ?_)
          have e1 := dz_inj h.1
          have e2 := dz_inj h.2
          simp only [R, ← e1, ← e2, if_true, v s2 n1.symm, v s3 n1]
        · refine le_add_of_le_of_nonneg (le_of_eq ?_) (R0 _ _ _ _)
          simp only [P, v s0 n0, v s1 n1, v s2 n2, v s3 n3]; ring
    _ ≤ ∑ a : Dirs, (P a.1 a.2.1 a.2.2.1 a.2.2.2 + R a.1 a.2.1 a.2.2.1 a.2.2.2) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => add_nonneg (P0 _ _ _ _) (R0 _ _ _ _)
    _ = _ := by
        rw [sum_add_distrib, sum_dirs P, sum_dirs R, Ncyc]
        push_cast
        congr 1
        · refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun c _ => (sum_mul_sum _ _ _ _).symm
        · refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
          simp only [R, sum_ite_irrel, sum_const_zero, sum_ite_eq', if_pos ha, if_pos hb]

end MoulinTracked.Proof.Lines35.Sharp
