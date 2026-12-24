import Moulin.Proof.Nonce.TabCnt
import Moulin.Proof.Nonce.TabLowChk
import Moulin.Proof.Nonce.TabMeh
import Moulin.Proof.Renyi.NumTabLaw
open Moulin.Proof.Renyi

open Finset Polynomial
open Moulin.Proof.Renyi (Law He)

set_option linter.constructorNameAsVariable false

namespace Moulin.Proof.Nonce
open Moulin.Proof.Nonce.Htab Moulin.Proof.Nonce.Hcnt
open Moulin.Proof.Renyi.Tab (packT mapD chk F2 D2 nrmz mulP small smallF S bconv Bd mulP_eq packT_eq smallF_sound small_sound chk_sound0 mom Ev plus sum_even F2_eq D2_eq q_pos)

def SpecLow : Prop := ∀ j, 2 ≤ j → j ≤ 40 → law.d rho (2 * j) ^ 2 ≤ (ubq j : ℝ)

namespace Hlow

def rowMom : List ℕ → ℕ → ℕ
  | [] => one0
  | r :: rs => bconv (twoPt r) (rowMom rs)

def Mu (i : ℕ) : ℕ := ∑ c ∈ range 8, wts.getD c 0 * rowMom (rowsAbs.getD c []) i

lemma rowQ_eq {W d hb J : ℕ} (hW : 2 * hb + d ≤ W) : ∀ l : List ℕ, rowOK W d hb J l = true →
    rowQ W d J l = S W (nrmz J (rowMom l)) 0 (2 ^ d) ∧ Bd d hb (nrmz J (rowMom l))
  | [], h => ⟨packT_eq _ _ _ _, smallF_sound h⟩
  | r :: rs, h => by
    rw [rowOK, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨e1, b1⟩ := rowQ_eq hW rs h1
    obtain ⟨e2, w2⟩ := mulP_eq hW (smallF_sound h2) b1
    have e : rowQ W d J (r :: rs) = S W (nrmz J (rowMom (r :: rs))) 0 (2 ^ d) := by
      rw [rowQ, packT_eq, e1]; exact e2
    rw [e] at h3
    exact ⟨e, (small_sound w2 w2 h3).1⟩

lemma list_sum_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma nrmz_Mu (J k : ℕ) :
    nrmz J Mu k = ∑ c ∈ range 8, wts.getD c 0 * nrmz J (rowMom (rowsAbs.getD c [])) k := by
  unfold nrmz Mu
  split_ifs
  · rw [sum_mul]; exact sum_congr rfl fun c _ => mul_assoc _ _ _
  · exact (sum_eq_zero fun c _ => mul_zero _).symm

lemma sum_wts : ∑ c ∈ range 8, wts.getD c 0 = 128 := by decide

theorem lowChk_sound {W d hb J : ℕ} (hW : 2 * hb + d ≤ W) (hW7 : hb + 8 ≤ W) (hJ : J < 2 ^ d)
    {ub : List (ℕ × ℕ)} (h : lowChk W d hb J ub = true) (j : ℕ) (hj : j ≤ J) :
    lowOK J ub j (nrmz J (bconv Mu gE4) j) (nrmz J (bconv Mu gO4) j) = true := by
  unfold lowChk lowFin at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, packT_eq] at h
  obtain ⟨hrows, ⟨⟨hE, hO⟩, hm⟩, hfin⟩ := h
  have hmix : mixQ W d J = S W (nrmz J Mu) 0 (2 ^ d) := by
    unfold mixQ
    rw [list_sum_range, sum_congr rfl fun c hc => by rw [(rowQ_eq hW _ (hrows c (mem_range.1 hc))).1]]
    unfold S
    simp only [nrmz_Mu, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun c _ => (mul_assoc _ _ _).symm
  have hwM : Bd d W (nrmz J Mu) := by
    intro k hk
    rw [nrmz_Mu]
    calc ∑ c ∈ range 8, wts.getD c 0 * nrmz J (rowMom (rowsAbs.getD c [])) k
        ≤ ∑ c ∈ range 8, wts.getD c 0 * 2 ^ hb := sum_le_sum fun c hc =>
          Nat.mul_le_mul_left _ ((rowQ_eq hW _ (hrows c (mem_range.1 hc))).2 k hk).le
      _ = 2 ^ (hb + 7) := by rw [← sum_mul, sum_wts, pow_add]; ring
      _ < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_of_succ_le hW7)
  rw [hmix] at hm hfin
  have bM := (small_sound hwM hwM hm).1
  obtain ⟨eE, wE⟩ := mulP_eq hW bM (smallF_sound hE)
  obtain ⟨eO, wO⟩ := mulP_eq hW bM (smallF_sound hO)
  rw [eE, eO] at hfin
  exact chk_sound0 wE wO hfin j (lt_of_le_of_lt hj hJ)

lemma ev_two (a : ℤ) : Ev (fun b : Bool => a * sg b) (twoPt a.natAbs) := by
  constructor
  · intro i
    unfold mom twoPt sg
    rw [Fintype.sum_bool]
    push_cast
    rw [(even_two_mul i).pow_abs, mul_neg, (even_two_mul i).neg_pow]
    simp only [if_true, mul_one]
    ring
  · intro k hk
    unfold mom sg
    rw [Fintype.sum_bool]
    simp only [if_true, mul_one, Bool.false_eq_true, if_false, mul_neg, hk.neg_pow]
    ring

lemma ev_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) {X : β → ℤ} {Y : α → ℤ} {u : ℕ → ℕ}
    (hXY : ∀ a, Y a = X (e a)) (h : Ev Y u) : Ev X u := by
  have hm : ∀ k, mom X k = mom Y k := fun k => by
    unfold mom
    rw [← Equiv.sum_comp e]
    exact sum_congr rfl fun a _ => by rw [hXY]
  exact ⟨fun i => by rw [hm]; exact h.1 i, fun k hk => by rw [hm]; exact h.2 k hk⟩

theorem ev_signs : ∀ (n : ℕ) (r : Fin n → ℤ),
    Ev (fun η : Fin n → Bool => ∑ k, r k * sg (η k)) (rowMom (List.ofFn fun k => (r k).natAbs))
  | 0, r => by
    constructor
    · intro i
      unfold mom
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; simp [rowMom, one0]
      · simp [rowMom, one0, h.ne']
    · intro k hk
      unfold mom
      simp [hk.pos.ne']
  | n + 1, r => by
    rw [List.ofFn_succ]
    refine ev_equiv (Fin.consEquiv fun _ => Bool) (fun p => ?_)
      ((ev_two (r 0)).plus (ev_signs n fun k => r k.succ))
    rw [Fin.sum_univ_succ]
    rfl

lemma two_tv_row (ω : Om) : 2 * tv ω = ∑ k, (M k + (pc ω.2 : ℤ) * V k) * sg (ω.1 k) := by
  rw [two_tv, lc_eq]
  unfold dot
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem Mu_eq (i : ℕ) : ∑ ω : Om, (2 * tv ω) ^ (2 * i) = (Mu i : ℤ) := by
  have hs : ∑ ω : Om, (2 * tv ω) ^ (2 * i) = ∑ β : Fin 7 → Bool,
      (fun c : ℕ => mom (fun η : Fin 14 → Bool => ∑ k, (M k + (c : ℤ) * V k) * sg (η k)) (2 * i)) (pc β) := by
    rw [Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun β _ => sum_congr rfl fun η _ => by rw [two_tv_row]
  rw [hs, sum_pc (fun c : ℕ =>
    mom (fun η : Fin 14 → Bool => ∑ k, (M k + (c : ℤ) * V k) * sg (η k)) (2 * i)), Mu, Nat.cast_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [(ev_signs 14 fun k => M k + (c : ℤ) * V k).1 i, rowsAbs_eq c (mem_range.1 hc), nsmul_eq_mul,
    Nat.cast_mul]

lemma V4t_pos : (0 : ℝ) < V4t := by unfold V4t; norm_num

lemma mom_real (i : ℕ) : (∑ ω : Om, (tv ω : ℝ) ^ (2 * i)) / σ ^ (2 * i) = (Mu i : ℝ) / (V4t : ℝ) ^ i := by
  have h := congrArg (fun x : ℤ => (x : ℝ)) (Mu_eq i)
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, mul_pow,
    ← mul_sum] at h
  have hV := V4t_pos
  have e : (V4 : ℝ) = V4t := rfl
  rw [← h, pow_mul σ, σ_sq, e, pow_mul (2 : ℝ), div_pow]
  generalize (∑ ω : Om, (tv ω : ℝ) ^ (2 * i)) = Z
  field_simp
  norm_num

lemma g_diff (l : ℕ) : (gE4 l : ℝ) - gO4 l = (-1) ^ l * D2 l * (V4t : ℝ) ^ l := by
  unfold gE4 gO4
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

theorem E_He (j : ℕ) : law.E (He (2 * j)) =
    ((bconv Mu gE4 j : ℝ) - bconv Mu gO4 j) / (2 ^ 21 * (V4t : ℝ) ^ j) := by
  have hV := V4t_pos
  have h1 : law.E (He (2 * j)) = 1 / 2 ^ 21 * ∑ k ∈ range (2 * j + 1),
      ((hermite (2 * j)).coeff k : ℝ) * ((∑ ω : Om, (tv ω : ℝ) ^ k) / σ ^ k) := by
    rw [Hmeh.law_E, ← Finset.mul_sum, ← sum_He_om]; rfl
  rw [h1, sum_even _ (fun k hk => by
    rw [coeff_hermite_of_odd_add ((even_two_mul j).add_odd hk), Int.cast_zero, zero_mul]), bconv, bconv]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hi)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hi'
  rw [coeff_hermite_of_even_add (by rw [← mul_add]; exact even_two_mul _), mom_real,
    show i + l - i = l by omega, show (2 * (i + l) - 2 * i) / 2 = l by omega,
    show 2 * (i + l) - 2 * i - 1 = 2 * l - 1 by omega, ← D2_eq]
  have : (Mu i : ℝ) * gE4 l * ((2 * (i + l)).choose (2 * i) : ℝ)
      - Mu i * gO4 l * ((2 * (i + l)).choose (2 * i) : ℝ)
      = Mu i * ((gE4 l : ℝ) - gO4 l) * ((2 * (i + l)).choose (2 * i) : ℝ) := by ring
  rw [this, g_diff, pow_add (V4t : ℝ)]
  push_cast
  generalize (V4t : ℝ) = v at hV ⊢
  generalize (Mu i : ℝ) = A
  generalize (D2 l : ℝ) = D
  generalize (((2 * (i + l)).choose (2 * i) : ℕ) : ℝ) = C
  have hv : v ≠ 0 := hV.ne'
  field_simp

theorem d_sq_of_ok {J : ℕ} {ub : List (ℕ × ℕ)} {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ J)
    (h : lowOK J ub j (nrmz J (bconv Mu gE4) j) (nrmz J (bconv Mu gO4) j) = true) :
    law.d rho (2 * j) ^ 2 ≤ ((ub.getD j (0, 0)).1 : ℝ) / 2 ^ (ub.getD j (0, 0)).2 := by
  have hV := V4t_pos
  unfold lowOK nrmz at h
  rw [if_pos ⟨h2, hj⟩, if_pos hj, if_pos hj, Nat.ble_eq] at h
  have qpos : (0 : ℝ) < (F2 J / F2 j : ℕ) := by exact_mod_cast q_pos hj
  have hE : law.E (Renyi.h (2 * j)) = law.E (He (2 * j)) / √((2 * j).factorial : ℝ) := by
    unfold Law.E Renyi.h; rw [sum_div]; simp only [mul_div_assoc]
  have hr : rho ^ (2 * j) = (160 / 161) ^ j := by rw [pow_mul, rho_sq]
  have hf : (0 : ℝ) < (2 * j).factorial := by exact_mod_cast Nat.factorial_pos _
  unfold Law.d Law.c
  rw [if_neg (by omega), hE, E_He, hr]
  generalize F2 J / F2 j = q at h qpos
  rw [F2_eq j] at h
  generalize bconv Mu gE4 j = P at h ⊢
  generalize bconv Mu gO4 j = N at h ⊢
  generalize ub.getD j (0, 0) = ue at h ⊢
  obtain ⟨mm, ee⟩ := ue
  simp only at h ⊢
  have habs : (((P * q - N * q + (N * q - P * q) : ℕ) : ℝ)) ^ 2 = ((P : ℝ) - N) ^ 2 * q ^ 2 := by
    rcases le_total (P * q) (N * q) with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle, zero_add, Nat.cast_sub hle]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le hle, add_zero, Nat.cast_sub hle]; push_cast; ring
  have h' := (Nat.cast_le (α := ℝ)).2 h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow _ 2, habs] at h'
  push_cast at h'
  have hsq : (√((2 * j).factorial : ℝ)) ^ 2 = (2 * j).factorial := Real.sq_sqrt hf.le
  generalize ((2 * j).factorial : ℝ) = F at hf hsq h' ⊢
  generalize √F = r at hsq ⊢
  generalize ((P : ℝ) - N) = x at h' ⊢
  generalize (V4t : ℝ) = v at hV h' ⊢
  have hr0 : r ≠ 0 := by rintro rfl; simp at hsq; linarith
  have e160 : (160 : ℝ) ^ (2 * j) = ((160 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
  have e161 : (161 : ℝ) ^ (2 * j) = ((161 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
  have ev : v ^ (2 * j) = (v ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [e160, e161, ev] at h'
  rw [div_pow (160 : ℝ) 161 j]
  have hA : (0 : ℝ) < 160 ^ j := pow_pos (by norm_num) j
  have hB : (0 : ℝ) < 161 ^ j := pow_pos (by norm_num) j
  have hC : (0 : ℝ) < v ^ j := pow_pos hV j
  generalize (160 : ℝ) ^ j = A at hA h' ⊢
  generalize (161 : ℝ) ^ j = B at hB h' ⊢
  generalize v ^ j = c at hC h' ⊢
  have key : (A / B * (x / (2 ^ 21 * c) / r)) ^ 2 = A ^ 2 * x ^ 2 / (B ^ 2 * 2 ^ 42 * c ^ 2 * F) := by
    rw [← hsq]; field_simp
  have hD : (0 : ℝ) < B ^ 2 * 2 ^ 42 * c ^ 2 * F :=
    mul_pos (mul_pos (mul_pos (pow_pos hB 2) (by norm_num)) (pow_pos hC 2)) hf
  rw [key, div_le_div_iff₀ hD (pow_pos (by norm_num) _)]
  refine le_of_mul_le_mul_right ?_ (pow_pos qpos 2)
  calc A ^ 2 * x ^ 2 * 2 ^ ee * (q : ℝ) ^ 2 = A ^ 2 * (x ^ 2 * q ^ 2) * 2 ^ ee := by ring
    _ ≤ _ := h'
    _ = _ := by ring

end Hlow

theorem specLow : SpecLow := by
  intro j h2 hj
  have h := Hlow.d_sq_of_ok h2 hj
    (Hlow.lowChk_sound (by norm_num) (by norm_num) (by norm_num) low_ok j hj)
  unfold ubq
  push_cast
  exact h

end Moulin.Proof.Nonce
