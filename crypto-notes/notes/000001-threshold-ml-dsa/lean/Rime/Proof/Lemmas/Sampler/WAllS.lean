import Rime.Proof.Lemmas.Sampler.Accept
import Rime.Proof.Lemmas.Sampler.Alias

open scoped BigOperators
open Finset

namespace Rime.Lemmas.Sampler.WAll
open Rime.Lemmas.Sampler

theorem ladderJ_spec (num den : ℕ) (hhi : num ≤ 496 * 4 ^ 12 * den) :
    ladderJ num den ≤ 12 ∧ num ≤ 496 * 4 ^ ladderJ num den * den ∧
      ∀ i < ladderJ num den, ¬ num ≤ 496 * 4 ^ i * den := by
  unfold ladderJ
  have hex : ((List.range 64).find? fun j => decide (num ≤ 496 * 4 ^ j * den)).isSome := by
    rw [List.find?_isSome]; exact ⟨12, by simp, by simpa using hhi⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hex
  rw [hj, Option.getD_some]
  rw [List.find?_range_eq_some] at hj
  obtain ⟨hp, -, hlt⟩ := hj
  refine ⟨?_, by simpa using hp, fun i hi => by simpa using hlt i hi⟩
  by_contra h
  push Not at h
  have := hlt 12 h
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
  exact this hhi

theorem ladder_length (num den : ℕ) : (ladder num den).length = ladderJ num den := by
  have h := List.length_map (f := levelBits num den) (as := List.range (ladderJ num den))
  rw [List.length_range] at h
  unfold ladder
  split
  · next heq => rw [heq] at h; simp at h; simp [h]
  · next m0 rest heq => rw [heq] at h; simpa using h

theorem levelBits_le (num den l : ℕ) : levelBits num den l ≤ 14 := by
  unfold levelBits
  cases h : (List.range' 4 11).find? (fun m => decide (theta m * (4 ^ l + 2) * den ≤ num)) with
  | none => simp
  | some m =>
    have := List.mem_of_find?_eq_some h
    simp only [List.mem_range'_1] at this
    simp only [Option.getD_some]; omega

theorem ladder_le (num den : ℕ) (l : ℕ) : (ladder num den).getD l 0 ≤ 14 := by
  unfold ladder
  split
  · simp
  · next m0 rest heq =>
    have hall : ∀ x ∈ (List.range (ladderJ num den)).map (levelBits num den), x ≤ 14 := by
      intro x hx; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact levelBits_le _ _ _
    rw [heq] at hall
    have h0 := hall m0 (by simp)
    cases l with
    | zero => simp; omega
    | succ l =>
      simp only [List.getD_cons_succ]
      rw [List.getD_eq_getElem?_getD]
      cases h : rest[l]? with
      | none => simp
      | some x => simp; exact hall x (by simp [List.mem_of_getElem? h])

theorem Asum_eq (m : List ℕ) (r : ℕ) :
    Asum m r = ∑ l ∈ Finset.range m.length, (m.getD l 0 : ℤ) * 4 ^ (r * l) := by
  unfold Asum; rw [list_range_sum]

theorem Asum_nonneg (m : List ℕ) (r : ℕ) : 0 ≤ Asum m r := by
  rw [Asum_eq]; exact Finset.sum_nonneg fun l _ => by positivity

theorem Asum_le (m : List ℕ) (r : ℕ) (hm : ∀ l, m.getD l 0 ≤ 14) :
    ((4 : ℤ) ^ r - 1) * Asum m r ≤ 14 * (4 ^ (r * m.length) - 1) := by
  rw [Asum_eq]
  have hg : (∑ l ∈ Finset.range m.length, ((4 : ℤ) ^ r) ^ l) * (4 ^ r - 1) = (4 ^ r) ^ m.length - 1 :=
    geom_sum_mul _ _
  have h1 : ∑ l ∈ Finset.range m.length, (m.getD l 0 : ℤ) * 4 ^ (r * l) ≤
      14 * ∑ l ∈ Finset.range m.length, ((4 : ℤ) ^ r) ^ l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm l) (by positivity)
  have h4 : (0 : ℤ) ≤ 4 ^ r - 1 := by
    have : (1 : ℤ) ≤ 4 ^ r := one_le_pow₀ (by norm_num)
    linarith
  calc ((4 : ℤ) ^ r - 1) * ∑ l ∈ Finset.range m.length, (m.getD l 0 : ℤ) * 4 ^ (r * l)
      ≤ (4 ^ r - 1) * (14 * ∑ l ∈ Finset.range m.length, ((4 : ℤ) ^ r) ^ l) :=
        mul_le_mul_of_nonneg_left h1 h4
    _ = 14 * ((∑ l ∈ Finset.range m.length, ((4 : ℤ) ^ r) ^ l) * (4 ^ r - 1)) := by ring
    _ = 14 * (4 ^ (r * m.length) - 1) := by rw [hg, ← pow_mul]

theorem fdiv_nonneg' {a m : ℤ} (ha : 0 ≤ a) (hm : 0 < m) : 0 ≤ Int.fdiv a m := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hm.le]; exact Int.ediv_nonneg ha hm.le

theorem fdiv_le' (a : ℤ) {m : ℤ} (hm : 0 < m) : ((Int.fdiv a m : ℤ) : ℝ) ≤ (a : ℝ) / m :=
  (Rime.fdiv_bounds a hm).2

theorem abs_fdiv_le (a : ℤ) {m : ℤ} (hm : 0 < m) : |((Int.fdiv a m : ℤ) : ℝ)| ≤ |(a : ℝ)| / m + 1 := by
  have h := Rime.fdiv_bounds a hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_le]
  constructor
  · have : -|(a : ℝ)| / m ≤ (a : ℝ) / m := div_le_div_of_nonneg_right (neg_abs_le _) hm'.le
    have e : -|(a : ℝ)| / m = -(|(a : ℝ)| / m) := by ring
    linarith
  · have : (a : ℝ) / m ≤ |(a : ℝ)| / m := div_le_div_of_nonneg_right (le_abs_self _) hm'.le
    linarith

theorem one_pos' : (0 : ℤ) < one := by unfold one; positivity

theorem one_real : ((one : ℤ) : ℝ) = 2 ^ 256 := by unfold one; push_cast; ring

theorem w_j0 {num den : ℕ} (hden : 0 < den) (hlo : den ≤ 4 * num) (hj : ladderJ num den = 0) :
    0 ≤ wInv num den (ladder num den) ∧ wInv num den (ladder num den) ≤ 4 * one := by
  have hl : (ladder num den).length = 0 := by rw [ladder_length, hj]
  have hA : Asum (ladder num den) 1 = 0 := by rw [Asum_eq, hl]; simp
  have hnum : 0 < num := by omega
  unfold wInv
  rw [hA, hl]
  have hD : (0 : ℤ) < 4 * num - den * 0 := by push_cast; omega
  refine ⟨fdiv_nonneg' (by unfold one; positivity) hD, ?_⟩
  have h := fdiv_le' (one * den * 4 ^ (0 + 1)) hD
  have hnumR : (0 : ℝ) < num := by exact_mod_cast hnum
  have hloR : (den : ℝ) ≤ 4 * num := by exact_mod_cast hlo
  have hone : (0 : ℝ) < one := by exact_mod_cast one_pos'
  have key : ((one * den * 4 ^ (0 + 1) : ℤ) : ℝ) / ((4 * num - den * 0 : ℤ) : ℝ) ≤ 4 * (one : ℝ) := by
    have e : ((4 * num - den * 0 : ℤ) : ℝ) = 4 * num := by push_cast; ring
    rw [e, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have h2 := h.trans key
  have : ((Int.fdiv (one * ↑den * 4 ^ (0 + 1)) (4 * ↑num - ↑den * 0) : ℤ) : ℝ) ≤ ((4 * one : ℤ) : ℝ) := by
    push_cast; exact h2
  exact_mod_cast this

theorem w_j1 {num den : ℕ} (hden : 0 < den) (hhi : num ≤ 496 * 4 ^ 12 * den) (hj : 1 ≤ ladderJ num den) :
    let K : ℝ := den * 4 ^ ladderJ num den
    let w := wInv num den (ladder num den)
    0 ≤ w ∧ (w : ℝ) * (12 * num - 14 * K) ≤ 12 * one * K ∧ 124 * K < num := by
  intro K w
  obtain ⟨-, -, hmin⟩ := ladderJ_spec num den hhi
  set j := ladderJ num den with hjdef
  have hlt := hmin (j - 1) (by omega)
  push Not at hlt
  have hpow : (4 : ℕ) ^ j = 4 * 4 ^ (j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h124 : 124 * (den * 4 ^ j) < num := by rw [hpow]; nlinarith
  have hA := Asum_le (ladder num den) 1 (ladder_le num den)
  rw [ladder_length, ← hjdef] at hA
  have hKpos : (0 : ℝ) < K := by simp only [K]; positivity
  have h124R : 124 * K < num := by simp only [K]; exact_mod_cast h124
  have hAR : (3 : ℝ) * (Asum (ladder num den) 1 : ℝ) ≤ 14 * (4 ^ j - 1) := by
    have : ((4 : ℤ) ^ 1 - 1) * Asum (ladder num den) 1 ≤ 14 * (4 ^ (1 * j) - 1) := hA
    norm_num at this; exact_mod_cast this
  have hA0 : (0 : ℝ) ≤ (Asum (ladder num den) 1 : ℝ) := by exact_mod_cast Asum_nonneg _ _
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  set D1 : ℤ := 4 * num - den * Asum (ladder num den) 1 with hD1
  have hD1R : (3 : ℝ) * D1 ≥ 12 * num - 14 * K := by
    simp only [hD1, K]; push_cast
    have : (den : ℝ) * (3 * (Asum (ladder num den) 1 : ℝ)) ≤ den * (14 * (4 ^ j - 1)) :=
      mul_le_mul_of_nonneg_left hAR hdenR.le
    nlinarith
  have hD1pos : (0 : ℝ) < D1 := by nlinarith
  have hD1pos' : (0 : ℤ) < D1 := by exact_mod_cast hD1pos
  have hw : w = Int.fdiv (one * den * 4 ^ (j + 1)) D1 := by
    simp only [w]; unfold wInv; rw [ladder_length]
  refine ⟨?_, ?_, h124R⟩
  · rw [hw]; exact fdiv_nonneg' (by unfold one; positivity) hD1pos'
  · have h1 := fdiv_le' (one * den * 4 ^ (j + 1)) hD1pos'
    rw [← hw] at h1
    have hw0 : (0 : ℝ) ≤ w := by rw [hw]; exact_mod_cast fdiv_nonneg' (by unfold one; positivity) hD1pos'
    have h2 : (w : ℝ) * D1 ≤ one * den * 4 ^ (j + 1) := by
      rw [le_div_iff₀ hD1pos] at h1; push_cast at h1; linarith
    have h3 : (w : ℝ) * (12 * num - 14 * K) ≤ (w : ℝ) * (3 * D1) := mul_le_mul_of_nonneg_left (by linarith) hw0
    have e : (one : ℝ) * den * 4 ^ (j + 1) = 4 * one * K := by simp only [K]; ring
    nlinarith

theorem w_consts {num den : ℕ} (hden : 0 < den) (hhi : num ≤ 496 * 4 ^ 12 * den) (hj : 1 ≤ ladderJ num den) :
    (19 : ℝ) * wInv num den (ladder num den) ≤ 0.155 * one ∧
    ∀ g : ℕ, g ^ 2 * 4 ^ ladderJ num den * den ≤ 144 * num →
      (g : ℝ) * wInv num den (ladder num den) ≤ 1.09 * one := by
  obtain ⟨hw0, hw, h124⟩ := w_j1 hden hhi hj
  set K : ℝ := den * 4 ^ ladderJ num den with hK
  set w : ℤ := wInv num den (ladder num den) with hwdef
  have hKpos : (0 : ℝ) < K := by rw [hK]; positivity
  have hw0R : (0 : ℝ) ≤ w := by exact_mod_cast hw0
  have hone : (0 : ℝ) < one := by exact_mod_cast one_pos'
  have hpos : (0 : ℝ) < 12 * num - 14 * K := by nlinarith
  refine ⟨?_, fun g hg => ?_⟩
  ·
    have : (w : ℝ) * (1474 * K) ≤ 12 * one * K := le_trans (mul_le_mul_of_nonneg_left (by linarith) hw0R) hw
    have h' : (w : ℝ) * 1474 ≤ 12 * one := by nlinarith
    nlinarith
  · have hgR : (g : ℝ) ^ 2 * K ≤ 144 * num := by
      have h : ((g ^ 2 * 4 ^ ladderJ num den * den : ℕ) : ℝ) ≤ ((144 * num : ℕ) : ℝ) := by exact_mod_cast hg
      push_cast at h
      calc (g : ℝ) ^ 2 * K = (g : ℝ) ^ 2 * (4 : ℝ) ^ ladderJ num den * (den : ℝ) := by rw [hK]; ring
        _ ≤ 144 * (num : ℝ) := h
    have hg0 : (0 : ℝ) ≤ g := by positivity
    have hsq : (12 * K * g) ^ 2 ≤ (1.09 * (12 * num - 14 * K)) ^ 2 := by
      have h1 : (12 * K * g) ^ 2 = 144 * K * ((g : ℝ) ^ 2 * K) := by ring
      rw [h1]
      have h2 : 144 * K * ((g : ℝ) ^ 2 * K) ≤ 144 * K * (144 * num) := mul_le_mul_of_nonneg_left hgR (by positivity)
      have h3 : 144 * K * (144 * (num : ℝ)) ≤ (1.09 * (12 * num - 14 * K)) ^ 2 := by
        nlinarith [sq_nonneg ((num : ℝ) - 124 * K), mul_pos hKpos hKpos]
      linarith
    have hle : 12 * K * g ≤ 1.09 * (12 * num - 14 * K) := by
      nlinarith [sq_nonneg (12 * K * g - 1.09 * (12 * num - 14 * K)), sq_nonneg (12 * K * g + 1.09 * (12 * num - 14 * K))]
    have h4 : (g : ℝ) * w * (12 * num - 14 * K) ≤ 12 * one * K * g := by nlinarith
    have h5 : 12 * one * K * g ≤ 1.09 * one * (12 * num - 14 * K) := by nlinarith
    have h6 : (g : ℝ) * w * (12 * num - 14 * K) ≤ 1.09 * one * (12 * num - 14 * K) := le_trans h4 h5
    exact le_of_mul_le_mul_right h6 hpos

theorem foldl_range'_inv2 {α β : Type*} (f : α → ℕ → α) (g : β → ℕ → β) (P : ℕ → α → β → Prop) :
    ∀ (k s : ℕ) (a : α) (b : β), P s a b →
      (∀ n a b, s ≤ n → n < s + k → P n a b → P (n + 1) (f a n) (g b n)) →
      P (s + k) ((List.range' s k).foldl f a) ((List.range' s k).foldl g b)
  | 0, s, a, b, h0, _ => by simpa using h0
  | k + 1, s, a, b, h0, hs => by
    rw [List.range'_succ, List.foldl_cons, List.foldl_cons]
    have := foldl_range'_inv2 f g P k (s + 1) (f a s) (g b s) (hs s a b le_rfl (by omega) h0)
      (fun n a b h1 h2 hp => hs n a b (by omega) (by omega) hp)
    rwa [show s + 1 + k = s + (k + 1) by omega] at this

theorem foldl_range'_inv {α : Type*} (f : α → ℕ → α) (P : ℕ → α → Prop) (k s : ℕ) (a : α)
    (h0 : P s a) (hs : ∀ n a, s ≤ n → n < s + k → P n a → P (n + 1) (f a n)) :
    P (s + k) ((List.range' s k).foldl f a) := by
  have := foldl_range'_inv2 f (fun (_ : Unit) _ => ()) (fun n a _ => P n a) k s a () h0
    (fun n a _ h1 h2 hp => hs n a h1 h2 hp)
  exact this

def gam (r : ℕ) : ℚ := 14 * tanN r / ((2 * r).factorial * 4 ^ r * (4 ^ r - 1))

theorem gam_nonneg (r : ℕ) (hr : 1 ≤ r) : 0 ≤ gam r := by
  unfold gam
  have : (1 : ℚ) ≤ 4 ^ r := one_le_pow₀ (by norm_num)
  have : (0 : ℚ) ≤ 4 ^ r - 1 := by linarith
  positivity

theorem c_bounds (m : List ℕ) (hm : ∀ l, m.getD l 0 ≤ 14) (r : ℕ) (hr : 1 ≤ r) :
    0 ≤ cCoef m r ∧ (cCoef m r : ℝ) ≤ one * (gam r : ℝ) := by
  have hden : (0 : ℤ) < ((2 * r).factorial : ℤ) * 4 ^ (r * (m.length + 1)) := by positivity
  have hA0 := Asum_nonneg m r
  unfold cCoef
  refine ⟨fdiv_nonneg' (by unfold one; positivity) hden, ?_⟩
  refine (fdiv_le' _ hden).trans ?_
  have hAle := Asum_le m r hm
  have hQ : (1 : ℝ) < 4 ^ r := one_lt_pow₀ (by norm_num) (by omega)
  have hAR : ((4 : ℝ) ^ r - 1) * (Asum m r : ℝ) ≤ 14 * 4 ^ (r * m.length) := by
    have : (((4 : ℤ) ^ r - 1) * Asum m r : ℤ) ≤ 14 * (4 ^ (r * m.length) - 1) := hAle
    have h' : (((4 : ℤ) ^ r - 1) * Asum m r : ℝ) ≤ ((14 * (4 ^ (r * m.length) - 1) : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    have : (0 : ℝ) ≤ 4 ^ (r * m.length) := by positivity
    linarith
  have hone : (0 : ℝ) ≤ one := by exact_mod_cast one_pos'.le
  unfold gam
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have hP : (0 : ℝ) < 4 ^ (r * m.length) := by positivity
  have hT : (0 : ℝ) ≤ tanN r := by positivity
  have hF : (0 : ℝ) < (2 * r).factorial := by exact_mod_cast Nat.factorial_pos _
  have e : (4 : ℝ) ^ (r * (m.length + 1)) = 4 ^ (r * m.length) * 4 ^ r := by rw [← pow_add]; ring_nf
  rw [e]
  rw [show (one : ℝ) * (14 * (tanN r : ℝ) / ((2 * r).factorial * 4 ^ r * (4 ^ r - 1))) *
      ((2 * r).factorial * (4 ^ (r * m.length) * 4 ^ r)) =
      one * tanN r * (14 * 4 ^ (r * m.length)) / (4 ^ r - 1) by
    field_simp]
  rw [le_div_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hAR (mul_nonneg hone hT)
  nlinarith [this]

def delList : List ℚ :=
  (List.range' 2 9).foldl (fun (d : List ℚ) (n : ℕ) =>
    d ++ [((List.range' 2 (n - 1)).map fun (r : ℕ) => (r : ℚ) * gam r * d.getD (n - r) 0).sum / n]) [1, 0]

def DInv (n : ℕ) (d : List ℤ) (e : List ℚ) : Prop :=
  d.length = n ∧ e.length = n ∧ ∀ i < n, 0 ≤ d.getD i 0 ∧ 0 ≤ e.getD i 0 ∧ (d.getD i 0 : ℝ) ≤ one * (e.getD i 0 : ℝ)

theorem getD_append_lt {α : Type*} (l : List α) (x d : α) (i : ℕ) (h : i < l.length) :
    (l ++ [x]).getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_eq {α : Type*} (l : List α) (x d : α) : (l ++ [x]).getD l.length d = x := by
  rw [List.getD_eq_getElem?_getD]; simp

theorem mulF_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mulF a b :=
  fdiv_nonneg' (mul_nonneg ha hb) (by positivity)

theorem mulF_le {a b : ℤ} : (mulF a b : ℝ) ≤ (a : ℝ) * b / 2 ^ 256 := by
  unfold mulF
  have h := fdiv_le' (a * b) (m := (2 : ℤ) ^ 256) (by positivity)
  have e : (((2 : ℤ) ^ 256 : ℤ) : ℝ) = (2 : ℝ) ^ 256 := by rw [Int.cast_pow, Int.cast_ofNat]
  rw [e, Int.cast_mul] at h
  exact h

theorem dList_bounds (m : List ℕ) (hm : ∀ l, m.getD l 0 ≤ 14) :
    (dList m).length = 11 ∧ ∀ i < 11, 0 ≤ (dList m).getD i 0 ∧
      ((dList m).getD i 0 : ℝ) ≤ one * (delList.getD i 0 : ℝ) := by
  have hone : (0 : ℝ) < one := by exact_mod_cast one_pos'
  have key := foldl_range'_inv2 (fun (d : List ℤ) (n : ℕ) =>
      d ++ [Int.fdiv (((List.range' 2 (n - 1)).map fun (r : ℕ) =>
        (r : ℤ) * mulF (cCoef m r) (d.getD (n - r) 0)).sum) (n : ℤ)])
    (fun (d : List ℚ) (n : ℕ) =>
      d ++ [((List.range' 2 (n - 1)).map fun (r : ℕ) => (r : ℚ) * gam r * d.getD (n - r) 0).sum / n])
    DInv 9 2 [one, 0] [1, 0] ?_ ?_
  · obtain ⟨h1, -, h3⟩ := key
    refine ⟨h1, fun i hi => ?_⟩
    obtain ⟨a, -, c⟩ := h3 i hi
    exact ⟨a, c⟩
  · refine ⟨rfl, rfl, fun i hi => ?_⟩
    interval_cases i
    · simp [one_pos'.le]
    · simp
  · intro n d e hn1 hn2 ⟨hdl, hel, hde⟩
    have hterm : ∀ r ∈ List.range' 2 (n - 1),
        0 ≤ (r : ℤ) * mulF (cCoef m r) (d.getD (n - r) 0) ∧
        (((r : ℤ) * mulF (cCoef m r) (d.getD (n - r) 0) : ℤ) : ℝ) ≤ one * (((r : ℚ) * gam r * e.getD (n - r) 0 : ℚ) : ℝ) := by
      intro r hr
      rw [List.mem_range'_1] at hr
      have hidx : n - r < n := by omega
      obtain ⟨hd0, he0, hde'⟩ := hde (n - r) hidx
      obtain ⟨hc0, hc1⟩ := c_bounds m hm r (by omega)
      refine ⟨mul_nonneg (by positivity) (mulF_nonneg hc0 hd0), ?_⟩
      have hm1 := @mulF_le (cCoef m r) (d.getD (n - r) 0)
      have hg0 : (0 : ℝ) ≤ gam r := by exact_mod_cast gam_nonneg r (by omega)
      have he0' : (0 : ℝ) ≤ e.getD (n - r) 0 := by exact_mod_cast he0
      have hcR : (0 : ℝ) ≤ cCoef m r := by exact_mod_cast hc0
      have hdR : (0 : ℝ) ≤ d.getD (n - r) 0 := by exact_mod_cast hd0
      have h2 : (cCoef m r : ℝ) * (d.getD (n - r) 0 : ℝ) / 2 ^ 256 ≤ one * (gam r : ℝ) * (e.getD (n - r) 0 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul hc1 hde' hdR (by positivity)
        have e1 : (one : ℝ) = 2 ^ 256 := one_real
        rw [e1] at this ⊢; nlinarith
      push_cast
      have hr0 : (0 : ℝ) ≤ r := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (hm1.trans h2) hr0]
    set S : ℤ := ((List.range' 2 (n - 1)).map fun (r : ℕ) => (r : ℤ) * mulF (cCoef m r) (d.getD (n - r) 0)).sum
    set T : ℚ := ((List.range' 2 (n - 1)).map fun (r : ℕ) => (r : ℚ) * gam r * e.getD (n - r) 0).sum
    have hS0 : 0 ≤ S := List.sum_nonneg fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx; exact (hterm r hr).1
    have hST : (S : ℝ) ≤ one * (T : ℝ) := by
      have e1 : (S : ℝ) = ((List.range' 2 (n - 1)).map fun (r : ℕ) =>
          (((r : ℤ) * mulF (cCoef m r) (d.getD (n - r) 0) : ℤ) : ℝ)).sum := by
        simp only [S]; rw [Int.cast_list_sum, List.map_map]; rfl
      have e2 : (one : ℝ) * (T : ℝ) = ((List.range' 2 (n - 1)).map fun (r : ℕ) =>
          (one : ℝ) * (((r : ℚ) * gam r * e.getD (n - r) 0 : ℚ) : ℝ)).sum := by
        simp only [T]; rw [Rat.cast_list_sum, List.map_map, List.sum_map_mul_left]; rfl
      rw [e1, e2]
      exact List.sum_le_sum fun r hr => (hterm r hr).2
    have hT0 : 0 ≤ T := List.sum_nonneg fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_range'_1] at hr
      have := (hde (n - r) (by omega)).2.1
      exact mul_nonneg (mul_nonneg (by positivity) (gam_nonneg r (by omega))) this
    have hnpos : (0 : ℤ) < n := by omega
    refine ⟨by simp [hdl], by simp [hel], fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [getD_append_lt _ _ _ _ (by omega), getD_append_lt _ _ _ _ (by omega)]
      exact hde i hi
    · subst hi
      have e1 := getD_append_eq d (Int.fdiv S (i : ℤ)) 0
      have e2 := getD_append_eq e (T / (i : ℚ)) 0
      rw [hdl] at e1; rw [hel] at e2
      rw [e1, e2]
      refine ⟨fdiv_nonneg' hS0 hnpos, div_nonneg hT0 (by positivity), ?_⟩
      have h1 := fdiv_le' S hnpos
      have hnR : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hnpos
      push_cast at h1 ⊢
      calc (Int.fdiv S (i : ℤ) : ℝ) ≤ (S : ℝ) / i := h1
        _ ≤ one * (T : ℝ) / i := div_le_div_of_nonneg_right hST hnR.le
        _ = one * ((T : ℝ) / i) := by ring

theorem del_small : (List.range' 1 10).all (fun k => decide (delList.getD k 0 * (4 : ℚ) ^ k ≤ 2 / 25)) = true := by
  decide +kernel

theorem del_small' (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 10) : (delList.getD k 0 : ℝ) * 4 ^ k ≤ 2 / 25 := by
  have := List.all_eq_true.1 del_small k (by rw [List.mem_range'_1]; omega)
  simp only [decide_eq_true_eq] at this
  have h : ((delList.getD k 0 * (4 : ℚ) ^ k : ℚ) : ℝ) ≤ ((2 / 25 : ℚ) : ℝ) := by exact_mod_cast this
  push_cast at h
  exact h

def hStep (w : ℤ) (d : List ℤ) (g : ℕ) (st : ℤ × ℤ × ℤ) (n : ℕ) : ℤ × ℤ × ℤ :=
  (st.2.1, mulF ((g : ℤ) * st.2.1 - (n : ℤ) * st.1) w,
    if n % 2 = 1 then st.2.2 + (-1) ^ ((n + 1) / 2) * mulF (d.getD ((n + 1) / 2) 0) (mulF ((g : ℤ) * st.2.1 - (n : ℤ) * st.1) w)
    else st.2.2)

theorem sHerm_eq (w : ℤ) (d : List ℤ) (g : ℕ) :
    sHerm w d g = ((List.range' 1 19).foldl (hStep w d g) (one, (g : ℤ) * w, one)).2.2 := rfl

theorem abs_mulF_le (a b : ℤ) : |(mulF a b : ℝ)| ≤ |(a : ℝ)| * |(b : ℝ)| / 2 ^ 256 + 1 := by
  unfold mulF
  have h := abs_fdiv_le (a * b) (m := (2 : ℤ) ^ 256) (by positivity)
  have e : (((2 : ℤ) ^ 256 : ℤ) : ℝ) = (2 : ℝ) ^ 256 := by rw [Int.cast_pow, Int.cast_ofNat]
  rw [e, Int.cast_mul, abs_mul] at h
  exact h

def HInv (n : ℕ) (st : ℤ × ℤ × ℤ) : Prop :=
  |(st.1 : ℝ)| ≤ 2 ^ (n - 1) * one ∧ |(st.2.1 : ℝ)| ≤ 2 ^ n * one ∧
    |(st.2.2 : ℝ) - one| ≤ ((n / 2 : ℕ) : ℝ) * (2 / 25 * one + 1)

theorem sHerm_pos {w : ℤ} {d : List ℤ} {g : ℕ} (hw0 : 0 ≤ w) (hgw : (g : ℝ) * w ≤ 1.09 * one)
    (h19 : (19 : ℝ) * w ≤ 0.155 * one)
    (hd : ∀ i < 11, 0 ≤ d.getD i 0 ∧ (d.getD i 0 : ℝ) ≤ one * (delList.getD i 0 : ℝ)) :
    0 < sHerm w d g := by
  have hone : (0 : ℝ) < one := by exact_mod_cast one_pos'
  have e1 : (one : ℝ) = 2 ^ 256 := one_real
  have hw0R : (0 : ℝ) ≤ w := by exact_mod_cast hw0
  have hg0 : (0 : ℝ) ≤ g := by positivity
  have key := foldl_range'_inv (hStep w d g) HInv 19 1 (one, (g : ℤ) * w, one) ?_ ?_
  · rw [sHerm_eq]
    obtain ⟨-, -, hs⟩ := key
    simp only [show (1 + 19) / 2 = 10 by norm_num] at hs
    have : (0 : ℝ) < ((List.range' 1 19).foldl (hStep w d g) (one, (g : ℤ) * w, one)).2.2 := by
      have := (abs_le.1 hs).1
      have e2 : ((10 : ℕ) : ℝ) = 10 := by norm_num
      rw [e2] at this
      have h1 : (10 : ℝ) * (2 / 25 * one + 1) < one := by rw [e1]; norm_num
      linarith
    exact_mod_cast this
  · refine ⟨by simp [abs_of_pos hone], ?_, by simp⟩
    simp only [pow_one]
    push_cast
    rw [abs_of_nonneg (mul_nonneg hg0 hw0R)]
    linarith
  · intro n st hn1 hn2 ⟨h0, h1, hs⟩
    have hn19 : (n : ℝ) ≤ 19 := by exact_mod_cast (by omega : n ≤ 19)
    have hnw : (n : ℝ) * w ≤ 0.155 * one := by nlinarith
    set X : ℤ := (g : ℤ) * st.2.1 - (n : ℤ) * st.1 with hX
    have hXw : |(X : ℝ)| * |(w : ℝ)| ≤ (1.09 * 2 ^ n + 0.155 * 2 ^ (n - 1)) * one * one := by
      rw [abs_of_nonneg hw0R]
      have hXa : |(X : ℝ)| ≤ g * |(st.2.1 : ℝ)| + n * |(st.1 : ℝ)| := by
        rw [hX]; push_cast
        calc |(g : ℝ) * st.2.1 - n * st.1| ≤ |(g : ℝ) * st.2.1| + |(n : ℝ) * st.1| := abs_sub _ _
          _ = g * |(st.2.1 : ℝ)| + n * |(st.1 : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hg0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
      have ha : 0 ≤ |(st.2.1 : ℝ)| := abs_nonneg _
      have hb : 0 ≤ |(st.1 : ℝ)| := abs_nonneg _
      calc |(X : ℝ)| * w ≤ (g * |(st.2.1 : ℝ)| + n * |(st.1 : ℝ)|) * w := mul_le_mul_of_nonneg_right hXa hw0R
        _ = |(st.2.1 : ℝ)| * (g * w) + |(st.1 : ℝ)| * (n * w) := by ring
        _ ≤ (2 ^ n * one) * (1.09 * one) + (2 ^ (n - 1) * one) * (0.155 * one) := by
            gcongr
        _ = (1.09 * 2 ^ n + 0.155 * 2 ^ (n - 1)) * one * one := by ring
    have hh2 : |(mulF X w : ℝ)| ≤ 2 ^ (n + 1) * one := by
      have := abs_mulF_le X w
      have hp : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h3 : |(X : ℝ)| * |(w : ℝ)| / 2 ^ 256 ≤ (1.09 * 2 ^ n + 0.155 * 2 ^ (n - 1)) * one := by
        rw [div_le_iff₀ (by positivity), ← e1]; linarith
      have h4 : (1.09 * 2 ^ n + 0.155 * 2 ^ (n - 1)) * (one : ℝ) + 1 ≤ 2 ^ (n + 1) * one := by
        rw [pow_succ, hp]
        have : (1 : ℝ) ≤ 2 ^ (n - 1) := one_le_pow₀ (by norm_num)
        nlinarith
      linarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [hStep, Nat.add_sub_cancel]; exact h1
    · simp only [hStep]; exact hh2
    · simp only [hStep]
      split_ifs with hodd
      ·
        have hk1 : 1 ≤ (n + 1) / 2 := by omega
        have hk10 : (n + 1) / 2 ≤ 10 := by omega
        have h2k : n + 1 = 2 * ((n + 1) / 2) := by omega
        obtain ⟨hdk0, hdk⟩ := hd ((n + 1) / 2) (by omega)
        have hdel := del_small' ((n + 1) / 2) hk1 hk10
        have hm := abs_mulF_le (d.getD ((n + 1) / 2) 0) (mulF X w)
        have hdabs : |(d.getD ((n + 1) / 2) 0 : ℝ)| ≤ one * (delList.getD ((n + 1) / 2) 0 : ℝ) := by
          rw [abs_of_nonneg (by exact_mod_cast hdk0)]; exact hdk
        have hdelR : (0 : ℝ) ≤ delList.getD ((n + 1) / 2) 0 := by
          have := (abs_nonneg (d.getD ((n + 1) / 2) 0 : ℝ)).trans hdabs
          exact le_of_mul_le_mul_left (by rw [mul_zero]; exact this) hone
        have h5 : |(d.getD ((n + 1) / 2) 0 : ℝ)| * |(mulF X w : ℝ)| / 2 ^ 256 ≤ 2 / 25 * one := by
          rw [div_le_iff₀ (by norm_num)]
          have h6 := mul_le_mul hdabs hh2 (abs_nonneg _) (by nlinarith)
          have e3 : (2 : ℝ) ^ (n + 1) = 4 ^ ((n + 1) / 2) := by
            rw [h2k, pow_mul]; norm_num
          rw [e3] at h6
          rw [← e1]
          have h7 : (one : ℝ) * (delList.getD ((n + 1) / 2) 0 : ℝ) * (4 ^ ((n + 1) / 2) * one) =
              ((delList.getD ((n + 1) / 2) 0 : ℝ) * 4 ^ ((n + 1) / 2)) * (one * one) := by ring
          have h8 : ((delList.getD ((n + 1) / 2) 0 : ℝ) * 4 ^ ((n + 1) / 2)) * (one * one) ≤ 2 / 25 * (one * one) :=
            mul_le_mul_of_nonneg_right hdel (by positivity)
          nlinarith
        have hpm : |(-1 : ℝ) ^ ((n + 1) / 2) * (mulF (d.getD ((n + 1) / 2) 0) (mulF X w) : ℝ)| ≤ 2 / 25 * one + 1 := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          linarith
        have hdiv : (((n + 1) / 2 : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) + 1 := by
          have : (n + 1) / 2 = n / 2 + 1 := by omega
          rw [this]; push_cast; ring
        push_cast
        rw [hdiv]
        calc |(st.2.2 : ℝ) + (-1) ^ ((n + 1) / 2) * (mulF (d.getD ((n + 1) / 2) 0) (mulF X w) : ℝ) - one|
            ≤ |(st.2.2 : ℝ) - one| + |(-1 : ℝ) ^ ((n + 1) / 2) * (mulF (d.getD ((n + 1) / 2) 0) (mulF X w) : ℝ)| := by
              rw [show (st.2.2 : ℝ) + (-1) ^ ((n + 1) / 2) * (mulF (d.getD ((n + 1) / 2) 0) (mulF X w) : ℝ) - one =
                ((st.2.2 : ℝ) - one) + (-1) ^ ((n + 1) / 2) * (mulF (d.getD ((n + 1) / 2) 0) (mulF X w) : ℝ) by ring]
              exact abs_add_le _ _
          _ ≤ ((n / 2 : ℕ) : ℝ) * (2 / 25 * one + 1) + (2 / 25 * one + 1) := by linarith
          _ = (((n / 2 : ℕ) : ℝ) + 1) * (2 / 25 * one + 1) := by ring
      · have hdiv : (n + 1) / 2 = n / 2 := by omega
        rw [hdiv]; exact hs

end Rime.Lemmas.Sampler.WAll
