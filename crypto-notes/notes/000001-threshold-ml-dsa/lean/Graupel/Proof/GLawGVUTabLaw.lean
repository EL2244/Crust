import Graupel.Proof.GLawGVUTabKron
import Graupel.Proof.GLawGVUTabRows
import Graupel.Proof.Rejection.Defs
import Graupel.Proof.Rejection.NumTabLaw

open Finset Polynomial
namespace Mldsa.LawG.VU
open Mldsa.LawG.Tab (F F2 D2 F1 nq nrmz mT bconv Pair negP mom Ev plus sum_even sum_expand ev_layout exp_le_partial bq q_pos F2_eq F1_eq D2_eq)

lemma evA : Ev tA mA := ev_layout 33 rowsA lenA
lemma evB : Ev tB mB := ev_layout 33 rowsB lenB

def tC : Pair → ℤ := plus tA tB
abbrev Om := Pair × Pair
def t4 : Om → ℤ := plus tC tC

lemma ev4 : Ev t4 m4 := (evA.plus evB).plus (evA.plus evB)

noncomputable def σ : ℝ := √((V : ℝ) / 769)
lemma V_pos : (0 : ℝ) < V := by unfold V; norm_num
lemma σ_sq : σ ^ 2 = (V : ℝ) / 769 := Real.sq_sqrt (by have := V_pos; positivity)
lemma σ_pos : 0 < σ := Real.sqrt_pos.2 (by have := V_pos; positivity)

lemma tC_neg (p : Pair) : tC (negP p) = -tC p := by
  simp only [tC, plus, negP, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Fin.revPerm_apply,
    tA_rev, tB_rev]; ring

lemma m4_one : m4 1 = 769 ^ 3 * V := by decide +kernel

lemma sum_pow_real {α : Type} [Fintype α] (X : α → ℤ) (k : ℕ) :
    ∑ a, ((X a : ℝ) / σ) ^ k = (mom X k : ℝ) / σ ^ k := by
  unfold mom; push_cast; rw [sum_div]; simp only [div_pow]

noncomputable def LU : Law Om where
  w _ := 1 / 769 ^ 4
  val ω := (t4 ω : ℝ) / σ
  w_nonneg _ := by positivity
  sum_w := by
    rw [sum_const, card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  neg := Equiv.prodCongr negP negP
  w_neg _ := rfl
  val_neg ω := by
    have : t4 (Equiv.prodCongr negP negP ω) = -t4 ω := by
      simp only [t4, plus, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, tC_neg]; ring
    rw [this]; push_cast; ring
  var := by
    rw [← mul_sum, sum_pow_real, show (2 : ℕ) = 2 * 1 from rfl, ev4.1, m4_one,
      show 2 * 1 = 2 from rfl, σ_sq]
    have := V_pos
    push_cast; field_simp; norm_num

lemma LU_E (f : ℝ → ℝ) : LU.E f = ∑ ω : Om, 1 / 769 ^ 4 * f ((t4 ω : ℝ) / σ) := rfl

noncomputable def rho : ℝ := √(96 / 97)

lemma g_diff (l : ℕ) : (gE l : ℝ) - gO l = (-1) ^ l * D2 l * (V : ℝ) ^ l := by
  unfold gE gO
  rcases Nat.even_or_odd l with h | h
  · rw [if_pos (Nat.even_iff.1 h), if_pos (Nat.even_iff.1 h), h.neg_one_pow]; push_cast; ring
  · have : ¬ l % 2 = 0 := by have := Nat.odd_iff.1 h; omega
    rw [if_neg this, if_neg this, h.neg_one_pow]; push_cast; ring

lemma sum_He {α : Type} [Fintype α] (X : α → ℤ) (n : ℕ) :
    ∑ a, He' n ((X a : ℝ) / σ) = ∑ k ∈ range (n + 1),
      ((hermite n).coeff k : ℝ) * ((mom X k : ℝ) / σ ^ k) := by
  unfold He'
  simp only [aeval_eq_sum_range, natDegree_hermite, zsmul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, sum_pow_real]

theorem E_He (j : ℕ) : LU.E (He' (2 * j)) =
    ((bconv mS gE j : ℝ) - bconv mS gO j) / (769 ^ 4 * (V : ℝ) ^ j) := by
  have hV := V_pos
  have h1 : LU.E (He' (2 * j)) = 1 / 769 ^ 4 * ∑ k ∈ range (2 * j + 1),
      ((hermite (2 * j)).coeff k : ℝ) * ((mom t4 k : ℝ) / σ ^ k) := by
    rw [LU_E, ← mul_sum, sum_He]
  rw [h1, sum_even _ (fun k hk => by rw [ev4.2 k hk]; simp), bconv, bconv]
  push_cast
  rw [← sum_sub_distrib, sum_div, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := by have := mem_range.1 hi; omega
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hi'
  rw [coeff_hermite_of_even_add (by rw [← mul_add]; exact even_two_mul _), ev4.1, pow_mul σ, σ_sq,
    show i + l - i = l by omega, show (2 * (i + l) - 2 * i) / 2 = l by omega,
    show 2 * (i + l) - 2 * i - 1 = 2 * l - 1 by omega, ← D2_eq]
  have : (mS i : ℝ) * gE l * ((2 * (i + l)).choose (2 * i) : ℝ)
      - mS i * gO l * ((2 * (i + l)).choose (2 * i) : ℝ)
      = mS i * ((gE l : ℝ) - gO l) * ((2 * (i + l)).choose (2 * i) : ℝ) := by ring
  rw [this, g_diff, mS]
  push_cast
  rw [div_pow, pow_add (V : ℝ)]
  field_simp

theorem d_sq_of_ok {J : ℕ} {ub : List (ℕ × ℕ)} {j : ℕ} (hJ : J < 1024) (h2 : 2 ≤ j) (hj : j ≤ J)
    (h : hermOK J ub j (nrmz J (bconv mS gE) j) (nrmz J (bconv mS gO) j) = true) :
    (LU.d rho (2 * j)) ^ 2 ≤ (bq ub j : ℝ) := by
  have hV := V_pos
  unfold hermOK nrmz at h
  rw [if_pos ⟨h2, hj⟩, if_pos hj, if_pos hj, Nat.ble_eq] at h
  set q := nq J j with hq
  have qpos : (0 : ℝ) < q := by exact_mod_cast q_pos hJ hj
  set P := bconv mS gE j
  set N := bconv mS gO j
  have habs : (((P * q - N * q + (N * q - P * q) : ℕ) : ℝ)) ^ 2 = ((P : ℝ) - N) ^ 2 * q ^ 2 := by
    rcases le_total (P * q) (N * q) with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle, zero_add, Nat.cast_sub hle]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le hle, add_zero, Nat.cast_sub hle]; push_cast; ring
  have h' := (Nat.cast_le (α := ℝ)).2 h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow _ 2, habs] at h'
  push_cast at h'
  have hE : LU.E (LawG.h' (2 * j)) = LU.E (He' (2 * j)) / √((2 * j).factorial : ℝ) := by
    unfold Law.E LawG.h'; rw [sum_div]; simp only [mul_div_assoc]
  have hr : rho ^ (2 * j) = (96 / 97) ^ j := by
    rw [pow_mul, rho, Real.sq_sqrt (by norm_num)]
  have hf : (0 : ℝ) < (2 * j).factorial := by exact_mod_cast Nat.factorial_pos _
  unfold Law.d Law.c bq
  rw [if_neg (by omega), hE, E_He, hr]
  rw [F2_eq j] at h'
  have e : ((96 / 97 : ℝ) ^ j * (((P : ℝ) - N) / (769 ^ 4 * (V : ℝ) ^ j)
      / √((2 * j).factorial : ℝ))) ^ 2
      = (96 ^ (2 * j) * (((P : ℝ) - N) ^ 2 * q ^ 2) * 2 ^ (ub.getD j (0, 0)).2)
        / (97 ^ (2 * j) * 769 ^ 8 * (V : ℝ) ^ (2 * j) * ((2 * j).factorial : ℝ) * q ^ 2)
        / 2 ^ (ub.getD j (0, 0)).2 := by
    simp only [mul_pow, div_pow, Real.sq_sqrt hf.le]
    rw [mul_comm 2 j, pow_mul (V : ℝ), pow_mul (96 : ℝ), pow_mul (97 : ℝ)]
    rw [mul_comm 2 j] at hf
    field_simp
  rw [e]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  refine h'.trans (le_of_eq ?_)
  ring

theorem exp_of_ok {α : Type} [Fintype α] {X : α → ℤ} {u : ℕ → ℕ} (hX : Ev X u) {n : ℕ}
    (hc : Fintype.card α = 769 ^ n) (hb : ∀ a, |X a| ≤ 678) {ub : List (ℕ × ℕ)}
    (h : ∀ j ≤ 100, expOK 100 n ub j (nrmz 100 u j) = true) :
    ∑ a, 1 / 769 ^ n * Real.exp (((X a : ℝ) / σ) ^ 2 / 2)
      ≤ ((∑ j ∈ range 101, bq ub j : ℚ) : ℝ) + 1 / 2 ^ 90 := by
  have hV := V_pos
  have h1 : ∀ a, Real.exp (((X a : ℝ) / σ) ^ 2 / 2) ≤
      ∑ j ∈ range 101, ((X a : ℝ) / σ) ^ (2 * j) / (2 ^ j * j.factorial) + 1 / 2 ^ 90 := by
    intro a
    have ha : ((X a : ℝ)) ^ 2 ≤ 678 ^ 2 := by
      have : |(X a : ℝ)| ≤ 678 := by exact_mod_cast hb a
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    refine (exp_le_partial (by positivity) ?_).trans (le_of_eq ?_)
    · rw [div_pow, σ_sq, div_div, div_le_iff₀ (by positivity)]
      unfold V; push_cast; linarith
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [div_pow, ← pow_mul, div_div]
  calc _ ≤ ∑ a, 1 / 769 ^ n * (∑ j ∈ range 101, ((X a : ℝ) / σ) ^ (2 * j) / (2 ^ j * j.factorial)
        + 1 / 2 ^ 90) := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) (by positivity)
    _ = ∑ j ∈ range 101, (u j : ℝ) * 769 ^ j / (769 ^ n * (2 * V) ^ j * j.factorial) + 1 / 2 ^ 90 := by
      rw [← mul_sum, sum_add_distrib, sum_const, card_univ, hc, sum_comm, mul_add, mul_sum]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        rw [← sum_div, sum_pow_real, hX.1, pow_mul σ, σ_sq, div_pow, mul_pow]
        push_cast; field_simp
      · rw [nsmul_eq_mul]; push_cast; field_simp
    _ ≤ _ := by
      push_cast
      refine add_le_add_left (sum_le_sum fun j hj => ?_) _
      have hj' : j ≤ 100 := by have := mem_range.1 hj; omega
      have hk := h j hj'
      unfold expOK nrmz at hk
      rw [if_pos hj', if_pos hj', Nat.ble_eq, F1_eq] at hk
      have qpos : (0 : ℝ) < (nq 100 j : ℕ) := Nat.cast_pos.2 (q_pos (by omega) hj')
      generalize nq 100 j = q at hk qpos
      have hk' := (Nat.cast_le (α := ℝ)).2 hk
      push_cast at hk'
      unfold bq; push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      refine le_of_mul_le_mul_right ?_ qpos
      calc _ = (u j : ℝ) * q * 769 ^ j * 2 ^ (ub.getD j (0, 0)).2 := by ring
        _ ≤ _ := hk'
        _ = _ := by ring

end Mldsa.LawG.VU
