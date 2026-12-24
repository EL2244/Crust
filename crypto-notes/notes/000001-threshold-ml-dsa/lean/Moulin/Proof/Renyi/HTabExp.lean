import Moulin.Proof.Renyi.HTabSpec

open Finset

namespace Moulin.Proof.Renyi.H.Hexp
open Moulin.Proof.Renyi.H.Htab

def st (P q e0 r0 n : ℕ) : List ℕ × ℕ × ℕ :=
  Nat.rec (motive := fun _ => List ℕ × ℕ × ℕ) ([], e0, r0) (fun _ s => expStep P q s) n

variable {P q e0 r0 : ℕ}

lemma expRev_eq (n : ℕ) : expRev P q n e0 r0 = (st P q e0 r0 n).1 := rfl

lemma st_zero_e : (st P q e0 r0 0).2.1 = e0 := rfl
lemma st_zero_r : (st P q e0 r0 0).2.2 = r0 := rfl
lemma st_succ_fst (n : ℕ) : (st P q e0 r0 (n + 1)).1 = (st P q e0 r0 n).2.1 :: (st P q e0 r0 n).1 := rfl
lemma st_succ_e (n : ℕ) :
    (st P q e0 r0 (n + 1)).2.1 = cdiv P ((st P q e0 r0 n).2.1 * (st P q e0 r0 n).2.2) := rfl
lemma st_succ_r (n : ℕ) : (st P q e0 r0 (n + 1)).2.2 = cdiv P ((st P q e0 r0 n).2.2 * q) := rfl

lemma length_st (n : ℕ) : (st P q e0 r0 n).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [st_succ_fst, List.length_cons, ih]

lemma rev_getD (n : ℕ) : ∀ t < n, (st P q e0 r0 n).1.reverse.getD t 0 = (st P q e0 r0 t).2.1 := by
  induction n with
  | zero => intro t ht; omega
  | succ n ih =>
    intro t ht
    rw [st_succ_fst, List.reverse_cons]
    by_cases h : t < n
    · rw [List.getD_append _ _ _ _ (by rw [List.length_reverse, length_st]; exact h)]
      exact ih t h
    · have ht' : t = n := by omega
      subst ht'
      rw [List.getD_append_right _ _ _ _ (by rw [List.length_reverse, length_st])]
      simp [List.length_reverse, length_st]

lemma cdiv_ge (x : ℕ) : x ≤ cdiv P x * 2 ^ P := by
  unfold cdiv
  rw [Nat.shiftRight_eq_div_pow]
  have hm : 0 < 2 ^ P := by positivity
  have h1 := Nat.div_add_mod (x + 2 ^ P - 1) (2 ^ P)
  have h2 := Nat.mod_lt (x + 2 ^ P - 1) hm
  have : 2 ^ P * ((x + 2 ^ P - 1) / 2 ^ P) = (x + 2 ^ P - 1) / 2 ^ P * 2 ^ P := mul_comm _ _
  omega

lemma cdiv_ge_real (x : ℕ) : (x : ℝ) / 2 ^ P ≤ (cdiv P x : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast cdiv_ge x

lemma inv (a : ℝ) (h0 : Real.exp a * 2 ^ P ≤ r0) (hq : Real.exp (2 * a) * 2 ^ P ≤ q) (k : ℕ) :
    Real.exp (a * k ^ 2) * 2 ^ P ≤ ((st P q (2 ^ P) r0 k).2.1 : ℝ) ∧
      Real.exp (a * (2 * k + 1)) * 2 ^ P ≤ ((st P q (2 ^ P) r0 k).2.2 : ℝ) := by
  induction k with
  | zero =>
    constructor
    · simp [st_zero_e]
    · simpa [st_zero_r] using h0
  | succ k ih =>
    obtain ⟨he, hr⟩ := ih
    have hP : (0 : ℝ) < 2 ^ P := by positivity
    have e1 : (0 : ℝ) ≤ Real.exp (a * k ^ 2) * 2 ^ P := by positivity
    have e2 : (0 : ℝ) ≤ Real.exp (a * (2 * k + 1)) * 2 ^ P := by positivity
    constructor
    · rw [st_succ_e]
      refine le_trans ?_ (cdiv_ge_real _)
      push_cast
      rw [le_div_iff₀ hP]
      calc Real.exp (a * ((k : ℝ) + 1) ^ 2) * 2 ^ P * 2 ^ P
          = (Real.exp (a * k ^ 2) * 2 ^ P) * (Real.exp (a * (2 * k + 1)) * 2 ^ P) := by
            rw [show a * ((k : ℝ) + 1) ^ 2 = a * k ^ 2 + a * (2 * k + 1) by ring, Real.exp_add]; ring
        _ ≤ _ := mul_le_mul he hr e2 (by positivity)
    · rw [st_succ_r]
      refine le_trans ?_ (cdiv_ge_real _)
      push_cast
      rw [le_div_iff₀ hP]
      calc Real.exp (a * (2 * ((k : ℝ) + 1) + 1)) * 2 ^ P * 2 ^ P
          = (Real.exp (a * (2 * k + 1)) * 2 ^ P) * (Real.exp (2 * a) * 2 ^ P) := by
            rw [show a * (2 * ((k : ℝ) + 1) + 1) = a * (2 * k + 1) + 2 * a by ring, Real.exp_add]; ring
        _ ≤ _ := mul_le_mul hr hq (by positivity) (by positivity)

lemma sym_getD (L : List ℕ) (n : ℕ) (hL : L.length = n + 1) (s : ℕ) (_hs : s ≤ 2 * n) :
    (L ++ L.reverse.tail).getD s 0 = L.reverse.getD ((s - n) + (n - s)) 0 := by
  by_cases h : s ≤ n
  · rw [List.getD_append _ _ _ _ (by omega), show (s - n) + (n - s) = n - s by omega]
    simp only [List.getD_eq_getElem?_getD]
    have hi : n - s < L.length := by rw [hL]; omega
    rw [List.getElem?_reverse hi, hL, show n + 1 - 1 - (n - s) = s by omega]
  · rw [List.getD_append_right _ _ _ _ (by omega), show (s - n) + (n - s) = s - n by omega]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_tail]
    rw [hL, show s - (n + 1) + 1 = s - n by omega]

lemma sym_length (L : List ℕ) (n : ℕ) (hL : L.length = n + 1) :
    (L ++ L.reverse.tail).length = 2 * n + 1 := by
  simp [List.length_append, List.length_reverse, hL]; omega

lemma sym_head (L : List ℕ) (n : ℕ) (hL : L.length = n + 1) :
    (L ++ L.reverse.tail).headD 0 = L.reverse.getD n 0 := by
  obtain ⟨x, l, rfl⟩ : ∃ x l, L = x :: l := by
    cases L with
    | nil => simp at hL
    | cons x l => exact ⟨x, l, rfl⟩
  have hl : l.length = n := by simpa using hL
  simp only [List.cons_append, List.headD_cons, List.reverse_cons, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [hl])]
  simp [hl]

end Moulin.Proof.Renyi.H.Hexp

namespace Moulin.Proof.Renyi.H
open Moulin.Proof.Renyi.H.Htab Moulin.Proof.Renyi.H.Hexp

theorem specExpRev : SpecExpRev := by
  intro P q r0 n a h0 hq t ht
  rw [expRev_eq, rev_getD n t ht]
  exact (inv a h0 hq t).1

theorem specSym : SpecSym := by
  refine ⟨fun P q r0 => ?_, fun P qg s0 D => ?_⟩
  · have hL : (expRev P q (T + 1) (2 ^ P) r0).length = T + 1 := by rw [expRev_eq, length_st]
    exact ⟨sym_length _ T hL, fun s hs => sym_getD _ T hL s hs⟩
  · have hL : (expRev P qg (D + 1) (2 ^ P) s0).length = D + 1 := by rw [expRev_eq, length_st]
    exact ⟨sym_length _ D hL, fun s hs => ⟨sym_getD _ D hL s hs, sym_head _ D hL⟩⟩

theorem specTaylor : SpecTaylor := by
  intro x h0 h1
  constructor
  · have h := Real.exp_bound' h0 h1 (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    nlinarith [pow_nonneg h0 5]
  · have hS := Real.sum_le_exp_of_nonneg h0 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hS
    norm_num at hS
    have hpos : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by positivity
    have hprod : 1 ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) *
        (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) := by
      nlinarith [pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8,
        pow_nonneg h0 9]
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
    nlinarith [Real.exp_pos x]

end Moulin.Proof.Renyi.H
