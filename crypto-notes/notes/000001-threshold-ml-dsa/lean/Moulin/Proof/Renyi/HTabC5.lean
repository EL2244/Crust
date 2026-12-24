import Moulin.Proof.Renyi.HTabC2
import Moulin.Proof.Renyi.HTabC3
import Moulin.Proof.Renyi.HTabC4
import Moulin.Proof.Renyi.NumTabLaw

open Finset Polynomial

set_option linter.constructorNameAsVariable false

namespace Moulin.Proof.Renyi.H
open Moulin.Proof.Renyi.H.Htab
open Moulin.Proof.Renyi.Tab (F2 D2 bconv F2_eq D2_eq sum_even)

namespace Hlaw

lemma pwF_eq : ∀ (f x n : ℕ), n < 2 ^ f → pwF f x n = x ^ n := by
  intro f
  induction f with
  | zero => intro x n hn; have : n = 0 := by simpa using hn
            subst this; simp [pwF]
  | succ f ih =>
    intro x n hn
    unfold pwF
    by_cases h0 : n = 0
    · simp [h0]
    · rw [if_neg h0]
      have h2 : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
      simp only [ih x (n / 2) h2]
      have := Nat.div_add_mod n 2
      split_ifs with h1
      · conv_rhs => rw [← this, h1]
        ring
      · have h1' : n % 2 = 0 := by omega
        conv_rhs => rw [← this, h1']
        ring

lemma geoQ_eq (W a n : ℕ) (hW : 1 ≤ W) (hn : 1 ≤ n) (hn' : n < 2 ^ 16) :
    geoQ W a n = ∑ i ∈ range n, a ^ i * 2 ^ (W * i) := by
  unfold geoQ
  split_ifs with ha
  · subst ha
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm, Finset.sum_range_succ']
    simp
  · have hm : 2 ≤ a * 2 ^ W := by
      have : 1 ≤ a := Nat.one_le_iff_ne_zero.2 ha
      have : 2 ≤ 2 ^ W := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
      nlinarith
    rw [pwF_eq _ _ _ hn', ← Nat.geomSum_eq hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul]

lemma momAcc_eq (W n : ℕ) : ∀ (l : List ℕ) (s acc : ℕ), momAcc W n l s acc =
    acc + ∑ k ∈ range l.length, l.getD k 0 * geoQ W (sqd (s + k) T) n := by
  intro l
  induction l with
  | nil => intro s acc; simp [momAcc]
  | cons c l ih =>
    intro s acc
    rw [momAcc, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    have e : ∀ k, s + 1 + k = s + (k + 1) := fun k => by ring
    simp only [e]
    split_ifs with hc
    · subst hc; simp
    · ring

def Mm (i : ℕ) : ℕ := ∑ s ∈ range (2 ^ 15), Nlit.getD s 0 * sqd s T ^ i

lemma momAcc_sum (W : ℕ) (hW : 1 ≤ W) (l : List ℕ) : momAcc W 41 l 0 0 =
    ∑ i ∈ range 41, (∑ s ∈ range l.length, l.getD s 0 * sqd s T ^ i) * 2 ^ (W * i) := by
  rw [momAcc_eq, zero_add]
  simp only [zero_add]
  rw [Finset.sum_congr rfl fun k _ => by rw [geoQ_eq W _ 41 hW (by norm_num) (by norm_num)]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring

lemma momG_eq : momG 1100 = ∑ i ∈ range 41, Mm i * 2 ^ (1100 * i) := by
  have h := momAcc_sum 1100 (by norm_num) Nlit
  rw [specCounts.1] at h
  exact h

lemma sqd_eq (s : ℕ) : (sqd s T : ℤ) = ((s : ℤ) - T) ^ 2 := by
  unfold sqd
  rcases le_total s T with h | h
  · rw [Nat.sub_eq_zero_of_le h]; push_cast [h]; ring
  · rw [Nat.sub_eq_zero_of_le h]; push_cast [h]; ring

lemma Nlit_zero (s : ℕ) (hs : 2 * T < s) : Nlit.getD s 0 = 0 := specCounts.2.1 s hs

lemma sum_N : ∑ s ∈ range (2 ^ 15), Nlit.getD s 0 = 2 ^ 17 := by
  have h := specCounts.2.2 (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ] at h
  have e : ∑ s ∈ range (2 ^ 15), Nlit.getD s 0 = ∑ s ∈ range (2 * T + 1), Nlit.getD s 0 := by
    symm; apply Finset.sum_subset (by intro x hx; simp at hx ⊢; unfold T at *; omega)
    intro x hx hx'; simp at hx hx'; exact Nlit_zero x (by omega)
  rw [e]
  have : ((∑ s ∈ range (2 * T + 1), Nlit.getD s 0 : ℕ) : ℝ) = 2 ^ 17 := by
    push_cast; rw [← h]; simp [Fintype.card_prod]; norm_num
  exact_mod_cast this

lemma Mm_lt (i : ℕ) (hi : i < 41) : Mm i < 2 ^ 1100 := by
  have hb : ∀ s ∈ range (2 ^ 15), Nlit.getD s 0 * sqd s T ^ i ≤ Nlit.getD s 0 * (T ^ 2) ^ i := by
    intro s hs
    by_cases h : 2 * T < s
    · rw [Nlit_zero s h]; simp
    · refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
      unfold sqd
      rcases le_total s T with h' | h'
      · rw [Nat.sub_eq_zero_of_le h']; simp; exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
      · rw [Nat.sub_eq_zero_of_le h']; simp; exact Nat.pow_le_pow_left (by omega) _
  calc Mm i ≤ ∑ s ∈ range (2 ^ 15), Nlit.getD s 0 * (T ^ 2) ^ i := Finset.sum_le_sum hb
    _ = 2 ^ 17 * (T ^ 2) ^ i := by rw [← Finset.sum_mul, sum_N]
    _ ≤ 2 ^ 17 * (T ^ 2) ^ 40 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold T; norm_num) (by omega))
    _ < 2 ^ 1100 := by unfold T; decide +kernel

lemma digit_Mm (i : ℕ) (hi : i < 41) : (momG 1100 >>> (1100 * i)) % 2 ^ 1100 = Mm i := by
  have hc : ∀ t, (fun t => if t < 41 then Mm t else 0) t < 2 ^ 1100 := by
    intro t
    by_cases ht : t < 41
    · simp only [if_pos ht]; exact Mm_lt t ht
    · simp only [if_neg ht]; exact Nat.two_pow_pos _
  have hs : momG 1100 = ∑ t ∈ range 41, (fun t => if t < 41 then Mm t else 0) t * 2 ^ (1100 * t) := by
    rw [momG_eq]; exact Finset.sum_congr rfl fun t ht => by simp only [if_pos (mem_range.1 ht)]
  rw [hs, digit_sum 1100 _ hc 41 i]
  simp only [if_pos hi]

lemma Mm_real (i : ℕ) : (Mm i : ℝ) = ∑ ω : Om, (tv ω : ℝ) ^ (2 * i) := by
  rw [specCounts.2.2 (fun t => (t : ℝ) ^ (2 * i)), Mm]
  push_cast
  rw [← Finset.sum_subset (s₁ := range (2 * T + 1)) (s₂ := range 32768)
    (by intro x hx; simp at hx ⊢; unfold T at *; omega)
    (fun x hx hx' => by simp at hx hx'; rw [Nlit_zero x (by omega)]; simp)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : (sqd s T : ℝ) = ((s : ℝ) - T) ^ 2 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (sqd_eq s); push_cast at this; exact this
  rw [e, ← pow_mul]

def mS (i : ℕ) : ℕ := Mm i * 2 ^ i

lemma gH_diff (l : ℕ) : (gEH l : ℝ) - gOH l = (-1) ^ l * D2 l * (Htab.V : ℝ) ^ l := by
  unfold gEH gOH
  rcases Nat.even_or_odd l with h | h
  · rw [if_pos (Nat.even_iff.1 h), if_pos (Nat.even_iff.1 h), h.neg_one_pow]; push_cast; ring
  · have : ¬ l % 2 = 0 := by have := Nat.odd_iff.1 h; omega
    rw [if_neg this, if_neg this, h.neg_one_pow]; push_cast; ring

lemma sum_He_om (n : ℕ) : ∑ ω : Om, He n ((tv ω : ℝ) / σ) = ∑ k ∈ range (n + 1),
    ((hermite n).coeff k : ℝ) * ((∑ ω : Om, (tv ω : ℝ) ^ k) / σ ^ k) := by
  unfold He
  simp only [aeval_eq_sum_range, natDegree_hermite, zsmul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, Finset.sum_div]; simp only [div_pow]

lemma VH : (Htab.V : ℝ) = V := rfl

theorem E_He (j : ℕ) : law.E (He (2 * j)) =
    ((bconv mS gEH j : ℝ) - bconv mS gOH j) / (2 ^ 17 * (Htab.V : ℝ) ^ j) := by
  have hV := V_pos
  have h1 : law.E (He (2 * j)) = 1 / 2 ^ 17 * ∑ k ∈ range (2 * j + 1),
      ((hermite (2 * j)).coeff k : ℝ) * ((∑ ω : Om, (tv ω : ℝ) ^ k) / σ ^ k) := by
    rw [law_E, ← Finset.mul_sum, ← sum_He_om]; rfl
  rw [h1, sum_even _ (fun k hk => by
    rw [coeff_hermite_of_odd_add ((even_two_mul j).add_odd hk), Int.cast_zero, zero_mul]), bconv, bconv]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := by have := mem_range.1 hi; omega
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hi'
  rw [coeff_hermite_of_even_add (by rw [← mul_add]; exact even_two_mul _), ← Mm_real, pow_mul σ,
    σ_sq, show i + l - i = l by omega, show (2 * (i + l) - 2 * i) / 2 = l by omega,
    show 2 * (i + l) - 2 * i - 1 = 2 * l - 1 by omega, ← D2_eq]
  have : (mS i : ℝ) * gEH l * ((2 * (i + l)).choose (2 * i) : ℝ)
      - mS i * gOH l * ((2 * (i + l)).choose (2 * i) : ℝ)
      = mS i * ((gEH l : ℝ) - gOH l) * ((2 * (i + l)).choose (2 * i) : ℝ) := by ring
  rw [this, gH_diff, mS, ← VH]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_pow, pow_add (Htab.V : ℝ)]
  have hV' : (0 : ℝ) < Htab.V := hV
  push_cast
  generalize (Htab.V : ℝ) = v at hV' ⊢
  generalize (Mm i : ℝ) = M
  generalize (D2 l : ℝ) = D
  generalize (((2 * (i + l)).choose (2 * i) : ℕ) : ℝ) = C
  have hv : v ≠ 0 := hV'.ne'
  field_simp

lemma lowOK_of (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ 40) : lowOK 1100 ub (momG 1100) j = true := by
  have h := low_ctl
  unfold lowCtl at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.1 (j - 2) (by omega)
  rwa [show j - 2 + 2 = j by omega] at this

theorem d_sq (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ 40) : law.d rho (2 * j) ^ 2 ≤ (ubq j : ℝ) := by
  have hok := lowOK_of j h2 hj
  have hm : ∀ i ∈ range (j + 1), ((momG 1100 >>> (1100 * i)) % 2 ^ 1100) * 2 ^ i = mS i :=
    fun i hi => by rw [digit_Mm i (by have := mem_range.1 hi; omega)]; rfl
  have hx : bconv (fun i => ((momG 1100 >>> (1100 * i)) % 2 ^ 1100) * 2 ^ i) gEH j = bconv mS gEH j := by
    unfold bconv; exact Finset.sum_congr rfl fun i hi => by beta_reduce; rw [hm i hi]
  have hy : bconv (fun i => ((momG 1100 >>> (1100 * i)) % 2 ^ 1100) * 2 ^ i) gOH j = bconv mS gOH j := by
    unfold bconv; exact Finset.sum_congr rfl fun i hi => by beta_reduce; rw [hm i hi]
  unfold lowOK at hok
  simp only at hok
  rw [hx, hy, Nat.ble_eq] at hok
  unfold ubq
  generalize ub.getD j (0, 0) = ue at hok ⊢
  obtain ⟨mm, ee⟩ := ue
  simp only at hok ⊢
  set P := bconv mS gEH j
  set N := bconv mS gOH j
  have hV := V_pos
  have habs : (((P - N + (N - P) : ℕ) : ℝ)) ^ 2 = ((P : ℝ) - N) ^ 2 := by
    rcases le_total P N with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle, zero_add, Nat.cast_sub hle]; ring
    · rw [Nat.sub_eq_zero_of_le hle, add_zero, Nat.cast_sub hle]
  have h' := (Nat.cast_le (α := ℝ)).2 hok
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow _ 2, habs] at h'
  push_cast at h'
  have hE : law.E (Renyi.h (2 * j)) = law.E (He (2 * j)) / √((2 * j).factorial : ℝ) := by
    unfold Law.E Renyi.h; rw [Finset.sum_div]; simp only [mul_div_assoc]
  have hr : rho ^ (2 * j) = (160 / 161) ^ j := by rw [pow_mul, rho_sq]
  have hf : (0 : ℝ) < (2 * j).factorial := by exact_mod_cast Nat.factorial_pos _
  unfold Law.d Law.c
  rw [if_neg (by omega), hE, E_He, hr]
  rw [F2_eq j] at h'
  push_cast
  have hsq : (√((2 * j).factorial : ℝ)) ^ 2 = (2 * j).factorial := Real.sq_sqrt hf.le
  generalize ((2 * j).factorial : ℝ) = F at hf hsq h' ⊢
  generalize √F = r at hsq ⊢
  generalize ((P : ℝ) - N) = x at h' ⊢
  have hV' : (0 : ℝ) < Htab.V := hV
  generalize (Htab.V : ℝ) = v at hV' h' ⊢
  have hr0 : r ≠ 0 := by rintro rfl; simp at hsq; linarith
  have e160 : (160 : ℝ) ^ (2 * j) = ((160 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
  have e161 : (161 : ℝ) ^ (2 * j) = ((161 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
  have ev : v ^ (2 * j) = (v ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [e160, e161, ev] at h'
  rw [div_pow (160 : ℝ) 161 j]
  have hA : (0 : ℝ) < 160 ^ j := pow_pos (by norm_num) j
  have hB : (0 : ℝ) < 161 ^ j := pow_pos (by norm_num) j
  have hC : (0 : ℝ) < v ^ j := pow_pos hV' j
  generalize (160 : ℝ) ^ j = A at hA h' ⊢
  generalize (161 : ℝ) ^ j = B at hB h' ⊢
  generalize v ^ j = c at hC h' ⊢
  have key : (A / B * (x / (2 ^ 17 * c) / r)) ^ 2 = A ^ 2 * x ^ 2 / (B ^ 2 * 2 ^ 34 * c ^ 2 * F) := by
    rw [← hsq]; field_simp
  have hD : (0 : ℝ) < B ^ 2 * 2 ^ 34 * c ^ 2 * F :=
    mul_pos (mul_pos (mul_pos (pow_pos hB 2) (by norm_num)) (pow_pos hC 2)) hf
  rw [key, div_le_div_iff₀ hD (pow_pos (by norm_num) _)]
  exact h'.trans (le_of_eq (by ring))

end Hlaw

theorem specLow : SpecLow := fun j h2 hj => Hlaw.d_sq j h2 hj

end Moulin.Proof.Renyi.H
