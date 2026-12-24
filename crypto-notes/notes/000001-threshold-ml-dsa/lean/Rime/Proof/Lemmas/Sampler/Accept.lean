import Rime.Proof.Lemmas.Sampler.AcceptDefs

open scoped BigOperators
open Finset

namespace Rime.Lemmas.Sampler.Rime

theorem fdiv_bounds (a : ℤ) {m : ℤ} (hm : 0 < m) :
    (a : ℝ) / m - 1 < ((Int.fdiv a m : ℤ) : ℝ) ∧ ((Int.fdiv a m : ℤ) : ℝ) ≤ (a : ℝ) / m := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hm.le]
  have h1 := Int.mul_ediv_add_emod a m
  have h2 := Int.emod_nonneg a hm.ne'
  have h3 := Int.emod_lt_of_pos a hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (a : ℝ) = m * ((a / m : ℤ) : ℝ) + ((a % m : ℤ) : ℝ) := by exact_mod_cast h1.symm
  have h2' : (0 : ℝ) ≤ ((a % m : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((a % m : ℤ) : ℝ) < m := by exact_mod_cast h3
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hm']; nlinarith
  · rw [le_div_iff₀ hm']; nlinarith

theorem fdiv_pow2 (a : ℤ) (k : ℕ) :
    (a : ℝ) / 2 ^ k - 1 < ((Int.fdiv a (2 ^ k) : ℤ) : ℝ) ∧
      ((Int.fdiv a (2 ^ k) : ℤ) : ℝ) ≤ (a : ℝ) / 2 ^ k := by
  have h := fdiv_bounds a (m := 2 ^ k) (by positivity)
  have e : (((2 : ℤ) ^ k : ℤ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
  rw [e] at h; exact h

def pSeq (Z : ℕ) : ℕ → ℤ
  | 0 => trialsP0 Z
  | j + 1 => Int.fdiv (pSeq Z j * pSeq Z j) (2 ^ 256)

theorem trials_fold (Z n : ℕ) :
    (List.range n).foldl (fun (st : ℤ × List ℤ) _ =>
      (Int.fdiv (st.1 * st.1) (2 ^ 256), Int.fdiv st.1 (2 ^ 192) :: st.2)) (trialsP0 Z, []) =
      (pSeq Z n, ((List.range n).map fun j => Int.fdiv (pSeq Z j) (2 ^ 192)).reverse) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [pSeq]

theorem trials_getD (Z : ℕ) {j : ℕ} (hj : j < 64) :
    (trials Z).getD j 0 = Int.fdiv (pSeq Z j) (2 ^ 192) := by
  unfold trials
  rw [trials_fold, List.reverse_reverse, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

def uSeq (Z : ℕ) : ℕ → ℤ
  | 0 => 2 ^ 256
  | i + 1 => Int.fdiv (-uSeq Z i) ((Z : ℤ) * ((i + 1 : ℕ) : ℤ))

theorem p0_fold (Z n : ℕ) :
    (List.range' 1 n).foldl (fun (pu : ℤ × ℤ) (i : ℕ) =>
      (pu.1 + Int.fdiv (-pu.2) ((Z : ℤ) * i), Int.fdiv (-pu.2) ((Z : ℤ) * i))) (2 ^ 256, 2 ^ 256) =
      (∑ i ∈ range (n + 1), uSeq Z i, uSeq Z n) := by
  induction n with
  | zero => simp [uSeq]
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Finset.sum_range_succ _ (n + 1)]
    simp [uSeq]
    rw [add_comm (1 : ℤ) (n : ℤ)]

theorem trialsP0_eq (Z : ℕ) : trialsP0 Z = ∑ i ∈ range 9, uSeq Z i - 32 := by
  unfold trialsP0; rw [p0_fold]

noncomputable def uHat (Z : ℕ) (i : ℕ) : ℝ := 2 ^ 256 * (-(1 / (Z : ℝ))) ^ i / i.factorial

theorem uSeq_err (Z : ℕ) (hZ : 2 ≤ Z) : ∀ i, |(uSeq Z i : ℝ) - uHat Z i| ≤ 2
  | 0 => by norm_num [uSeq, uHat]
  | i + 1 => by
    have ih := uSeq_err Z hZ i
    have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
    have hm : (0 : ℤ) < (Z : ℤ) * ((i + 1 : ℕ) : ℤ) := by positivity
    obtain ⟨hlo, hhi⟩ := fdiv_bounds (-uSeq Z i) hm
    have hmr : ((((Z : ℤ) * ((i + 1 : ℕ) : ℤ)) : ℤ) : ℝ) = (Z : ℝ) * (i + 1) := by push_cast; ring
    rw [hmr] at hlo hhi
    have hden : (2 : ℝ) ≤ (Z : ℝ) * (i + 1) := by nlinarith
    have hpos : (0 : ℝ) < (Z : ℝ) * (i + 1) := by linarith
    have hZ0 : (Z : ℝ) ≠ 0 := by positivity
    have hhat : uHat Z (i + 1) = -uHat Z i / ((Z : ℝ) * (i + 1)) := by
      unfold uHat
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      field_simp
      simp
      have h := mul_inv_cancel₀ hZ0
      linear_combination (-(-(Z : ℝ)⁻¹) ^ i) * h
    simp only [uSeq]
    rw [hhat]
    push_cast at hlo hhi ⊢
    rw [abs_le] at ih ⊢
    have e1 : -(uSeq Z i : ℝ) / (Z * (i + 1)) - -uHat Z i / (Z * (i + 1)) =
        -((uSeq Z i : ℝ) - uHat Z i) / (Z * (i + 1)) := by ring
    have b1 : |-((uSeq Z i : ℝ) - uHat Z i) / (Z * (i + 1))| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos hpos, div_le_one hpos]
      linarith [abs_le.2 ih]
    rw [abs_le] at b1
    constructor <;> linarith

theorem sum_uHat (Z : ℕ) :
    ∑ i ∈ range 9, uHat Z i = 2 ^ 256 * ∑ m ∈ range 9, (-(1 / (Z : ℝ))) ^ m / m.factorial := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; unfold uHat; ring

theorem p0_bounds (Z : ℕ) (hZ : 2 ^ 30 ≤ Z) :
    (2 : ℝ) ^ 256 * Real.exp (-(1 / (Z : ℝ))) - 51 ≤ (trialsP0 Z : ℝ) ∧
      (trialsP0 Z : ℝ) ≤ 2 ^ 256 * Real.exp (-(1 / (Z : ℝ))) := by
  have hZ2 : 2 ≤ Z := le_trans (by norm_num) hZ
  have hZr : (2 : ℝ) ^ 30 ≤ Z := by exact_mod_cast hZ
  have hZp : (0 : ℝ) < Z := by linarith [show (0 : ℝ) < 2 ^ 30 by positivity]
  have hx : |(-(1 / (Z : ℝ)))| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by positivity), div_le_one hZp]; linarith [show (1 : ℝ) ≤ 2 ^ 30 by norm_num]
  have ht := Real.exp_bound hx (n := 9) (by norm_num)
  rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / Z)] at ht
  have hsmall : (1 / (Z : ℝ)) ^ 9 * ((Nat.succ 9 : ℕ) / ((Nat.factorial 9 : ℕ) * (9 : ℕ)) : ℝ) ≤ 1 / 2 ^ 256 := by
    have h1 : (1 / (Z : ℝ)) ≤ 1 / 2 ^ 30 := one_div_le_one_div_of_le (by positivity) hZr
    have h2 : (1 / (Z : ℝ)) ^ 9 ≤ (1 / 2 ^ 30) ^ 9 := pow_le_pow_left₀ (by positivity) h1 9
    have h3 : ((Nat.succ 9 : ℕ) / ((Nat.factorial 9 : ℕ) * (9 : ℕ)) : ℝ) ≤ 1 := by
      norm_num [Nat.factorial]
    calc (1 / (Z : ℝ)) ^ 9 * ((Nat.succ 9 : ℕ) / ((Nat.factorial 9 : ℕ) * (9 : ℕ)) : ℝ)
        ≤ (1 / 2 ^ 30) ^ 9 * 1 := mul_le_mul h2 h3 (by positivity) (by positivity)
      _ ≤ 1 / 2 ^ 256 := by norm_num
  have htay : |(2 : ℝ) ^ 256 * Real.exp (-(1 / (Z : ℝ))) - ∑ i ∈ range 9, uHat Z i| ≤ 1 := by
    rw [sum_uHat, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
    have := le_trans ht hsmall
    calc (2 : ℝ) ^ 256 * |Real.exp (-(1 / (Z : ℝ))) - ∑ m ∈ range 9, (-(1 / (Z : ℝ))) ^ m / m.factorial|
        ≤ 2 ^ 256 * (1 / 2 ^ 256) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := by norm_num
  have herr : |(∑ i ∈ range 9, (uSeq Z i : ℝ)) - ∑ i ∈ range 9, uHat Z i| ≤ 18 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i ∈ range 9, ((uSeq Z i : ℝ) - uHat Z i)| ≤ ∑ i ∈ range 9, |(uSeq Z i : ℝ) - uHat Z i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range 9, (2 : ℝ) := Finset.sum_le_sum fun i _ => uSeq_err Z hZ2 i
      _ = 18 := by norm_num
  rw [trialsP0_eq]
  push_cast
  rw [abs_le] at htay herr
  constructor <;> linarith [htay.1, htay.2, herr.1, herr.2]

noncomputable def aE (Z : ℕ) (j : ℕ) : ℝ := Real.exp (-(2 : ℝ) ^ j / Z)

theorem aE_sq (Z j : ℕ) : aE Z j * aE Z j = aE Z (j + 1) := by
  unfold aE; rw [← Real.exp_add]; congr 1; rw [pow_succ]; ring

theorem aE_le_one (Z j : ℕ) : aE Z j ≤ 1 := by
  unfold aE; rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)

theorem aE_pos (Z j : ℕ) : 0 < aE Z j := Real.exp_pos _

theorem pSeq_bounds (Z : ℕ) (hZ : 2 ^ 30 ≤ Z) : ∀ j : ℕ,
    0 ≤ (pSeq Z j : ℝ) ∧ (pSeq Z j : ℝ) ≤ 2 ^ 256 * aE Z j ∧
      2 ^ 256 * aE Z j - (52 * 2 ^ j - 1) ≤ (pSeq Z j : ℝ)
  | 0 => by
    obtain ⟨h1, h2⟩ := p0_bounds Z hZ
    have ha : aE Z 0 = Real.exp (-(1 / (Z : ℝ))) := by unfold aE; congr 1; ring
    have hZr : (2 : ℝ) ^ 30 ≤ Z := by exact_mod_cast hZ
    have hZp : (0 : ℝ) < Z := by linarith [show (0 : ℝ) < 2 ^ 30 by positivity]
    have hlow : (1 : ℝ) / 2 ≤ Real.exp (-(1 / (Z : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (Z : ℝ)))
      have h1Z : 1 / (Z : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hZp (by norm_num)]; linarith [show (2 : ℝ) ≤ 2 ^ 30 by norm_num]
      linarith
    simp only [pSeq, ha, pow_zero, mul_one]
    refine ⟨?_, h2, by linarith⟩
    nlinarith [show (0 : ℝ) < 2 ^ 256 by positivity]
  | j + 1 => by
    obtain ⟨h0, hup, hlow⟩ := pSeq_bounds Z hZ j
    obtain ⟨flo, fhi⟩ := fdiv_pow2 (pSeq Z j * pSeq Z j) 256
    rw [Int.cast_mul] at flo fhi
    simp only [pSeq]
    have ha1 := aE_le_one Z j
    have ha0 := (aE_pos Z j).le
    have hsq := aE_sq Z j
    have hBp : (0 : ℝ) < 2 ^ 256 := by positivity
    set B : ℝ := 2 ^ 256
    set p : ℝ := (pSeq Z j : ℝ)
    set a : ℝ := aE Z j
    set c : ℝ := 52 * 2 ^ j - 1
    have hc : 0 ≤ c := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      simp only [c]; linarith
    have hsqlow : B ^ 2 * a ^ 2 - 2 * B * a * c ≤ p * p := by
      by_cases hcase : 0 ≤ B * a - c
      · nlinarith
      · push Not at hcase
        nlinarith [mul_nonneg hBp.le ha0]
    have hsqup : p * p ≤ (B * a) * (B * a) := mul_self_le_mul_self h0 hup
    refine ⟨?_, ?_, ?_⟩
    ·
      have hgt : (-1 : ℝ) < ((Int.fdiv (pSeq Z j * pSeq Z j) (2 ^ 256) : ℤ) : ℝ) := by
        have : 0 ≤ p * p / B := div_nonneg (mul_self_nonneg p) hBp.le
        calc (-1 : ℝ) ≤ p * p / B - 1 := by linarith
          _ < _ := flo
      have : (-1 : ℤ) < Int.fdiv (pSeq Z j * pSeq Z j) (2 ^ 256) := by exact_mod_cast hgt
      have : (0 : ℤ) ≤ Int.fdiv (pSeq Z j * pSeq Z j) (2 ^ 256) := by omega
      exact_mod_cast this
    · calc _ ≤ p * p / B := fhi
        _ ≤ (B * a) * (B * a) / B := div_le_div_of_nonneg_right hsqup hBp.le
        _ = B * aE Z (j + 1) := by rw [← hsq]; field_simp
    · have : B * aE Z (j + 1) - (52 * 2 ^ (j + 1) - 1) = (B ^ 2 * a ^ 2 - 2 * B * c) / B - 1 := by
        rw [← hsq]; field_simp; simp only [c]; ring
      rw [this]
      have h2 : (B ^ 2 * a ^ 2 - 2 * B * c) / B ≤ p * p / B := by
        apply div_le_div_of_nonneg_right _ hBp.le
        nlinarith [mul_le_mul_of_nonneg_left ha1 (mul_nonneg hBp.le hc)]
      linarith

theorem T_bounds (Z : ℕ) (hZ : 2 ^ 30 ≤ Z) {j : ℕ} (hj : j < 64) :
    0 ≤ (trials Z).getD j 0 ∧ (trials Z).getD j 0 ≤ 2 ^ 64 ∧
      (((trials Z).getD j 0 : ℤ) : ℝ) ≤ 2 ^ 64 * aE Z j ∧
      2 ^ 64 * aE Z j - 1 - 1 / 2 ^ 123 ≤ (((trials Z).getD j 0 : ℤ) : ℝ) := by
  rw [trials_getD Z hj]
  obtain ⟨h0, hup, hlow⟩ := pSeq_bounds Z hZ j
  obtain ⟨flo, fhi⟩ := fdiv_pow2 (pSeq Z j) 192
  have ha1 := aE_le_one Z j
  have ha0 := (aE_pos Z j).le
  have hcj : (52 : ℝ) * 2 ^ j - 1 ≤ 2 ^ 69 := by
    have : (2 : ℝ) ^ j ≤ 2 ^ 63 := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have hup' : ((Int.fdiv (pSeq Z j) (2 ^ 192) : ℤ) : ℝ) ≤ 2 ^ 64 * aE Z j := by
    calc _ ≤ (pSeq Z j : ℝ) / 2 ^ 192 := fhi
      _ ≤ 2 ^ 256 * aE Z j / 2 ^ 192 := div_le_div_of_nonneg_right hup (by positivity)
      _ = 2 ^ 64 * aE Z j := by ring
  have hlo' : 2 ^ 64 * aE Z j - 1 - 1 / 2 ^ 123 ≤ ((Int.fdiv (pSeq Z j) (2 ^ 192) : ℤ) : ℝ) := by
    have : 2 ^ 64 * aE Z j - 1 / 2 ^ 123 ≤ (pSeq Z j : ℝ) / 2 ^ 192 := by
      rw [le_div_iff₀ (by positivity)]
      have : (2 : ℝ) ^ 64 * aE Z j * 2 ^ 192 = 2 ^ 256 * aE Z j := by ring
      have h123 : (1 : ℝ) / 2 ^ 123 * 2 ^ 192 = 2 ^ 69 := by norm_num
      nlinarith
    linarith
  refine ⟨?_, ?_, hup', hlo'⟩
  · have hgt : (-1 : ℝ) < ((Int.fdiv (pSeq Z j) (2 ^ 192) : ℤ) : ℝ) := by
      have : 0 ≤ (pSeq Z j : ℝ) / 2 ^ 192 := div_nonneg h0 (by positivity)
      calc (-1 : ℝ) ≤ (pSeq Z j : ℝ) / 2 ^ 192 - 1 := by linarith
        _ < _ := flo
    have : (-1 : ℤ) < Int.fdiv (pSeq Z j) (2 ^ 192) := by exact_mod_cast hgt
    omega
  · have : ((Int.fdiv (pSeq Z j) (2 ^ 192) : ℤ) : ℝ) ≤ 2 ^ 64 := by nlinarith
    exact_mod_cast this

theorem card_val_lt (N k : ℕ) (hk : k ≤ N) : (univ.filter fun v : Fin N => (v : ℕ) < k).card = k := by
  have : (univ.filter fun v : Fin N => (v : ℕ) < k).map Fin.valEmbedding = range k := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_map, this, card_range]

theorem accept_iff (T : List ℤ) (E : ℤ) (hE : 0 < E) (u : Fin 64 → Fin (2 ^ 64)) :
    accept T E (fun j => if h : j < 64 then (u ⟨j, h⟩ : ℕ) else 0) = true ↔
      ∀ j : Fin 64, (E.toNat.testBit j = true → (((u j : ℕ) : ℤ) < T.getD j 0)) := by
  unfold accept
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_le.2 hE, false_or, List.all_eq_true,
    List.mem_range]
  constructor
  · intro h j hb
    have := h j j.2
    simpa [hb, j.2] using this
  · intro h j hj
    have := h ⟨j, hj⟩
    by_cases hb : E.toNat.testBit j = true
    · simpa [hb, hj] using this hb
    · simp [hb]

theorem accProb_pos (T : List ℤ) (E : ℤ) (hE : 0 < E)
    (hT : ∀ j < 64, 0 ≤ T.getD j 0 ∧ T.getD j 0 ≤ 2 ^ 64) :
    accProb T E = ∏ j : Fin 64,
      (if E.toNat.testBit j = true then (((T.getD j 0 : ℤ) : ℝ) / 2 ^ 64) else 1) := by
  classical
  unfold accProb
  have hset : (univ.filter fun u : Fin 64 → Fin (2 ^ 64) =>
      accept T E (fun j => if h : j < 64 then (u ⟨j, h⟩ : ℕ) else 0) = true) =
      Fintype.piFinset fun j : Fin 64 => univ.filter fun v : Fin (2 ^ 64) =>
        (E.toNat.testBit j = true → ((v : ℕ) : ℤ) < T.getD j 0) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact accept_iff T E hE u
  have hcard : ∀ j : Fin 64, ((univ.filter fun v : Fin (2 ^ 64) =>
      (E.toNat.testBit j = true → ((v : ℕ) : ℤ) < T.getD j 0)).card : ℝ) =
      if E.toNat.testBit j = true then ((T.getD j 0 : ℤ) : ℝ) else 2 ^ 64 := by
    intro j
    obtain ⟨h0, h1⟩ := hT j j.2
    by_cases hb : E.toNat.testBit j = true
    · simp only [hb, true_implies, if_true]
      have : (univ.filter fun v : Fin (2 ^ 64) => ((v : ℕ) : ℤ) < T.getD j 0) =
          univ.filter fun v : Fin (2 ^ 64) => (v : ℕ) < (T.getD j 0).toNat := by
        ext v; simp only [mem_filter, mem_univ, true_and]; exact (Int.lt_toNat).symm
      rw [this, card_val_lt _ _ (by omega)]
      rw [show (((T.getD j 0).toNat : ℕ) : ℝ) = (((T.getD j 0).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg h0]
    · simp [hb]; norm_num
  rw [hset, Fintype.card_piFinset, Nat.cast_prod]
  rw [show (2 : ℝ) ^ (64 * 64) = ∏ _j : Fin 64, (2 : ℝ) ^ 64 by
    rw [Finset.prod_const, card_univ, Fintype.card_fin, ← pow_mul]]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj := hcard j
  split_ifs with hb
  · rw [if_pos hb] at hj; rw [hj]
  · rw [if_neg hb] at hj; rw [hj]; simp

theorem sum_testBit (k : ℕ) : ∀ n : ℕ, n < 2 ^ k →
    ∑ j ∈ range k, (if n.testBit j = true then (2 : ℕ) ^ j else 0) = n := by
  induction k with
  | zero => intro n hn; simp at hn; simp [hn]
  | succ k ih =>
    intro n hn
    rw [Finset.sum_range_succ']
    have h2 : n / 2 < 2 ^ k := by rw [pow_succ] at hn; omega
    have e : ∀ j ∈ range k, (if n.testBit (j + 1) = true then (2 : ℕ) ^ (j + 1) else 0) =
        2 * (if (n / 2).testBit j = true then 2 ^ j else 0) := by
      intro j _
      rw [Nat.testBit_add_one]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ih (n / 2) h2, Nat.testBit_zero]
    by_cases h : n % 2 = 1 <;> simp [h] <;> omega

theorem prod_sub_prod_le {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) :
    ∏ i ∈ s, g i - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (g i - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi))
      (fun i hi => hg1 i (mem_insert_of_mem hi))
    have hfa := h0 a (mem_insert_self a s)
    have hga := hfg a (mem_insert_self a s)
    have hg1a := hg1 a (mem_insert_self a s)
    have hPg1 : ∏ i ∈ s, g i ≤ 1 := prod_le_one₀ (fun i hi => (h0 i (mem_insert_of_mem hi)).trans
      (hfg i (mem_insert_of_mem hi))) fun i hi => hg1 i (mem_insert_of_mem hi)
    have hPfg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      prod_le_prod₀ (fun i hi => h0 i (mem_insert_of_mem hi)) fun i hi => hfg i (mem_insert_of_mem hi)
    have hPf0 : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    nlinarith

theorem sum_bits_real (n : ℕ) (hn : n < 2 ^ 64) :
    ∑ j : Fin 64, (if n.testBit j = true then (2 : ℝ) ^ (j : ℕ) else 0) = n := by
  have hs := sum_testBit 64 n hn
  rw [← Fin.sum_univ_eq_sum_range (fun j => if n.testBit j = true then (2 : ℕ) ^ j else 0)] at hs
  have := congrArg (Nat.cast : ℕ → ℝ) hs
  rw [Nat.cast_sum] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem prod_bits_exp (Z n : ℕ) (hn : n < 2 ^ 64) :
    ∏ j : Fin 64, (if n.testBit j = true then aE Z j else 1) = Real.exp (-(n : ℝ) / Z) := by
  have e : ∀ j : Fin 64, (if n.testBit j = true then aE Z j else 1) =
      Real.exp (-(if n.testBit j = true then (2 : ℝ) ^ (j : ℕ) else 0) / Z) := by
    intro j; split_ifs <;> simp [aE]
  rw [Finset.prod_congr rfl fun j _ => e j, ← Real.exp_sum]
  congr 1
  rw [← sum_bits_real n hn, ← Finset.sum_neg_distrib, Finset.sum_div]

theorem sum_lt58 (d : ℝ) : ∑ j : Fin 64, (if (j : ℕ) < 58 then d else 0) = 58 * d := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < 58 then d else 0), Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1

theorem accept_claim (Z : ℕ) (hZ : 2 ^ 30 ≤ Z) : AcceptClaim Z := by
  intro E hE58
  have hZr : (2 : ℝ) ^ 30 ≤ Z := by exact_mod_cast hZ
  have hZp : (0 : ℝ) < Z := by linarith [show (0 : ℝ) < 2 ^ 30 by positivity]
  by_cases hE : E ≤ 0
  · have hacc : accProb (trials Z) E = 1 := by
      unfold accProb
      have : (univ.filter fun u : Fin 64 → Fin (2 ^ 64) =>
          accept (trials Z) E (fun j => if h : j < 64 then (u ⟨j, h⟩ : ℕ) else 0) = true) = univ := by
        ext u; simp [accept, hE]
      rw [this, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      exact div_self (by positivity)
    have hmin : min 1 (Real.exp (-(E : ℝ) / Z)) = 1 := by
      refine min_eq_left (Real.one_le_exp ?_)
      have : (E : ℝ) ≤ 0 := by exact_mod_cast hE
      exact div_nonneg (by linarith) hZp.le
    rw [hacc, hmin]
    have : (0 : ℝ) < 2 ^ (-58 : ℤ) := by positivity
    exact ⟨le_rfl, by linarith⟩
  · push Not at hE
    have hT := fun j (hj : j < 64) => T_bounds Z hZ hj
    rw [accProb_pos _ E hE fun j hj => ⟨(hT j hj).1, (hT j hj).2.1⟩]
    have hnE : ((E.toNat : ℕ) : ℝ) = E := by
      have : ((E.toNat : ℤ) : ℝ) = E := by rw [Int.toNat_of_nonneg hE.le]
      exact_mod_cast this
    have hn58 : E.toNat < 2 ^ 58 := by omega
    have hg := prod_bits_exp Z E.toNat (lt_of_lt_of_le hn58 (by norm_num))
    rw [hnE] at hg
    have hmin : min 1 (Real.exp (-(E : ℝ) / Z)) = Real.exp (-(E : ℝ) / Z) := by
      refine min_eq_right (Real.exp_le_one_iff.2 ?_)
      have : (0 : ℝ) < E := by exact_mod_cast hE
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hZp.le
    rw [hmin, ← hg]
    have hfg : ∀ j ∈ (univ : Finset (Fin 64)),
        (if E.toNat.testBit j = true then (((trials Z).getD j 0 : ℤ) : ℝ) / 2 ^ 64 else 1) ≤
          (if E.toNat.testBit j = true then aE Z j else 1) := by
      intro j _; split_ifs
      · rw [div_le_iff₀ (by positivity)]; linarith [(hT j j.2).2.2.1]
      · exact le_rfl
    have hf0 : ∀ j ∈ (univ : Finset (Fin 64)),
        0 ≤ (if E.toNat.testBit j = true then (((trials Z).getD j 0 : ℤ) : ℝ) / 2 ^ 64 else 1) := by
      intro j _; split_ifs
      · exact div_nonneg (by exact_mod_cast (hT j j.2).1) (by positivity)
      · exact zero_le_one
    have hg1 : ∀ j ∈ (univ : Finset (Fin 64)), (if E.toNat.testBit j = true then aE Z j else 1) ≤ 1 := by
      intro j _; split_ifs
      · exact aE_le_one Z j
      · exact le_rfl
    constructor
    · exact prod_le_prod₀ hf0 hfg
    · have hdiff := prod_sub_prod_le univ _ _ hf0 hfg hg1
      have hterm : ∀ j ∈ (univ : Finset (Fin 64)),
          (if E.toNat.testBit j = true then aE Z j else 1) -
            (if E.toNat.testBit j = true then (((trials Z).getD j 0 : ℤ) : ℝ) / 2 ^ 64 else 1) ≤
          if (j : ℕ) < 58 then 1 / 2 ^ 64 + 1 / 2 ^ 187 else 0 := by
        intro j _
        by_cases hb : E.toNat.testBit j = true
        · have hj58 : (j : ℕ) < 58 := by
            by_contra hc
            push Not at hc
            have h2 : E.toNat < 2 ^ (j : ℕ) := lt_of_lt_of_le hn58 (Nat.pow_le_pow_right (by norm_num) hc)
            rw [Nat.testBit_eq_false_of_lt h2] at hb
            exact Bool.false_ne_true hb
          rw [if_pos hb, if_pos hb, if_pos hj58]
          have hlo := (hT j j.2).2.2.2
          have h2 : (2 : ℝ) ^ 64 * (1 / 2 ^ 64 + 1 / 2 ^ 187) = 1 + 1 / 2 ^ 123 := by norm_num
          have h3 : aE Z j - (((trials Z).getD j 0 : ℤ) : ℝ) / 2 ^ 64 =
              (2 ^ 64 * aE Z j - (((trials Z).getD j 0 : ℤ) : ℝ)) / 2 ^ 64 := by ring
          have h4 : (1 / 2 ^ 64 + 1 / 2 ^ 187 : ℝ) * 2 ^ 64 = 1 + 1 / 2 ^ 123 := by norm_num
          rw [h3, div_le_iff₀ (by positivity), h4]
          linarith
        · rw [if_neg hb, if_neg hb, sub_self]
          split_ifs <;> norm_num
      have hsum := (Finset.sum_le_sum hterm).trans (le_of_eq (sum_lt58 _))
      have hfin : (58 : ℝ) * (1 / 2 ^ 64 + 1 / 2 ^ 187) ≤ 2 ^ (-58 : ℤ) := by norm_num
      linarith

end Rime.Lemmas.Sampler.Rime
