import Rime.Proof.Lemmas.Sampler.SFixStmt

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Fix
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem inCut_iff_gen (num den j : ℕ) (hden : 0 < den) (g : ℕ) :
    inCut num den j g = decide (g ≤ Nat.sqrt (144 * num / (4 ^ j * den))) := by
  unfold inCut
  congr 1
  apply propext
  rw [Nat.le_sqrt', mul_assoc, ← Nat.le_div_iff_mul_le (by positivity)]

def pgG (q b w : ℤ) (d : List ℤ) (G g : ℕ) : ℤ :=
  if g ≤ G then mulF (Analysis.ea q b g).1 (sHerm w d g) * (if g = 0 then 1 else 2) else 0

theorem fold_gen (num den j : ℕ) (q b w : ℤ) (d : List ℤ) (G : ℕ)
    (hcut : ∀ g, inCut num den j g = decide (g ≤ G)) :
    ∀ k : ℕ, (List.range k).foldl (fun (st : ℤ × ℤ × Bool × List ℤ) g =>
      if st.2.2.1 || !inCut num den j g then (st.1, st.2.1, true, 0 :: st.2.2.2)
      else (mulF st.1 st.2.1, mulF st.2.1 b, false,
        (mulF st.1 (sHerm w d g) * (if g = 0 then 1 else 2)) :: st.2.2.2)) (one, q, false, []) =
      if k ≤ G + 1 then ((Analysis.ea q b k).1, (Analysis.ea q b k).2, false, ((List.range k).map (pgG q b w d G)).reverse)
      else ((Analysis.ea q b (G + 1)).1, (Analysis.ea q b (G + 1)).2, true,
        ((List.range k).map (pgG q b w d G)).reverse)
  | 0 => by simp [Analysis.ea]
  | k + 1 => by
    have hl : ((List.range k ++ [k]).map (pgG q b w d G)).reverse =
        pgG q b w d G k :: ((List.range k).map (pgG q b w d G)).reverse := by
      rw [List.map_append, List.reverse_append]; rfl
    rw [List.range_succ, List.foldl_append, fold_gen num den j q b w d G hcut k, hl]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hcut k]
    by_cases hkG : k ≤ G
    · rw [if_pos (by omega : k ≤ G + 1), if_pos (by omega : k + 1 ≤ G + 1)]
      have hd : decide (k ≤ G) = true := decide_eq_true hkG
      simp only [hd, Bool.not_true, Bool.or_false, Bool.false_eq_true, if_false]
      simp [Analysis.ea, pgG, hkG]
    · rw [if_neg (by omega : ¬ k + 1 ≤ G + 1)]
      have hd : decide (k ≤ G) = false := decide_eq_false hkG
      have hp : pgG q b w d G k = 0 := by simp [pgG, hkG]
      rw [hp]
      by_cases hk1 : k ≤ G + 1
      · rw [if_pos hk1]
        have hkeq : k = G + 1 := by omega
        subst hkeq
        simp
      · rw [if_neg hk1]
        simp

theorem pMap : PMap := by
  intro num den m hden
  have hcut := inCut_iff_gen num den m.length hden
  unfold pList
  dsimp only
  rw [fold_gen num den m.length _ _ _ _ _ hcut 256]
  have key : ∀ k ∈ List.range 256, pgG (qExp (wInv num den m)) (mulF (qExp (wInv num den m)) (qExp (wInv num den m)))
      (wInv num den m) (dList m) (Nat.sqrt (144 * num / (4 ^ m.length * den))) k =
      (if inCut num den m.length k = true then
        mulF (Analysis.ea (qExp (wInv num den m)) (mulF (qExp (wInv num den m)) (qExp (wInv num den m))) k).1
          (sHerm (wInv num den m) (dList m) k) * (if k = 0 then 1 else 2) else 0) := by
    intro k _
    rw [hcut k]
    simp only [pgG, decide_eq_true_eq]
  split_ifs <;> simp only [List.reverse_reverse] <;> exact List.map_congr_left key

theorem fdiv_real (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / b - 1 < ((Int.fdiv a b : ℤ) : ℝ) ∧ ((Int.fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hb.le]
  have h1 := Int.mul_ediv_add_emod a b
  have h2 := Int.emod_nonneg a hb.ne'
  have h3 := Int.emod_lt_of_pos a hb
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hbR]
    have : (a : ℝ) = b * ((a / b : ℤ) : ℝ) + ((a % b : ℤ) : ℝ) := by exact_mod_cast h1.symm
    have h3' : ((a % b : ℤ) : ℝ) < b := by exact_mod_cast h3
    nlinarith
  · rw [le_div_iff₀ hbR]
    have : (a : ℝ) = b * ((a / b : ℤ) : ℝ) + ((a % b : ℤ) : ℝ) := by exact_mod_cast h1.symm
    have h2' : (0 : ℝ) ≤ ((a % b : ℤ) : ℝ) := by exact_mod_cast h2
    nlinarith

theorem fdiv_close (a b : ℤ) (X : ℝ) (hb : 0 < b) (hX : (a : ℝ) / b = X) :
    |((Int.fdiv a b : ℤ) : ℝ) - X| ≤ 1 := by
  obtain ⟨h1, h2⟩ := fdiv_real a b hb
  rw [hX] at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem one_cast : ((one : ℤ) : ℝ) = (2 : ℝ) ^ 256 := by unfold one; push_cast; ring

theorem wErr : WErr := by
  intro num den m hden hv
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hT : TT m ^ 2 = (4 : ℝ) ^ (m.length + 1) := by
    unfold TT; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hTpos : (0 : ℝ) < TT m ^ 2 := by unfold TT; positivity
  set A : ℝ := (Asum m 1 : ℝ) with hA
  have hpos : (0 : ℝ) < 4 * ((num : ℝ) / den) - A := by
    unfold vC at hv; rw [← hA] at hv
    exact (div_pos_iff_of_pos_right hTpos).1 hv
  have e : 4 * (num : ℝ) - den * A = den * (4 * ((num : ℝ) / den) - A) := by field_simp
  have hposR : (0 : ℝ) < 4 * (num : ℝ) - den * A := by rw [e]; positivity
  unfold wInv
  apply fdiv_close
  · have h : (0 : ℝ) < ((((4 * num : ℕ) : ℤ) - (den : ℤ) * Asum m 1 : ℤ) : ℝ) := by
      push_cast; rw [← hA]; linarith
    exact_mod_cast h
  · push_cast
    rw [one_cast, ← hA]
    unfold vC
    rw [← hA, hT]
    generalize (2 : ℝ) ^ 256 = K
    have hne : 4 * (num : ℝ) - den * A ≠ 0 := hposR.ne'
    have hne2 : 4 * ((num : ℝ) / den) - A ≠ 0 := hpos.ne'
    field_simp

end Rime.Lemmas.Sampler.S.Fix
