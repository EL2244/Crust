import Moulin.Proof.Nonce.TabAsm
import Moulin.Proof.Nonce.TabLow
import Moulin.Proof.Nonce.TabX10
import Moulin.Proof.Nonce.TabX11
import Moulin.Proof.Nonce.TabX12
import Moulin.Proof.Nonce.TabX13
import Moulin.Proof.Nonce.TabX5
import Moulin.Proof.Nonce.TabX6
import Moulin.Proof.Nonce.TabX7
import Moulin.Proof.Nonce.TabX8
import Moulin.Proof.Nonce.TabX9

open Finset

namespace Moulin.Proof.Nonce
open Moulin.Proof.Nonce.Htab Moulin.Proof.Nonce.Hasm

namespace Htop

lemma pt_5 : PtOK (9 / 10) 14 13 340282368836180904321461409694759358321 340282365005696033385022352714402291404 340282348782466469810192251983046927722 2972014851730157282641912248884528320 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V4]

lemma pt_6 : PtOK (93 / 100) 14 12 340282368869358657050206080356166715555 340282364972518281032987305831563944111 340282341208181216127849902622160749180 3481005693883193732938263760463494822 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V4]

lemma pt_7 : PtOK (19 / 20) 14 10 340282368890911829751123887467340205108 340282364950965108580256947106111859515 340282331680305726690904513210182070699 4032105920761173315993509145696760149 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V4]

lemma pt_8 : PtOK (97 / 100) 13 13 340282368912028758603631738687542712261 340282364929848179973561124129497411704 340282311651022852083670828822905425223 4997242514623650319328027219648082486 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V4]

lemma pt_9 : PtOK (49 / 50) 13 12 340282368922427749684722106711464294167 340282364919449189014483540568807272119 340282290197191366768503502694466879158 5857654659350838305342146447758889220 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V4]

lemma pt_10 : PtOK (99 / 100) 13 10 340282368932722555507955534474273709198 340282364909154383312666541618309331996 340282242345100550748348777005480213981 7426278392837886075609533437289623712 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V4]

lemma pt_11 : PtOK (199 / 200) 12 12 340282368937831377011231039528385427738 340282364904045561869875485756799706804 340282186521120661129462888652928842922 8914119244583641442706689663260790359 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V4]

lemma pt_12 : PtOK (499 / 500) 12 12 340282368940884434741365314810689650987 340282364900992504175960254571569893730 340282120548830372294526037762674911048 10401655181026228869096555281551064919 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V4]

lemma pt_13 : PtOK (1 / 1) 12 11 340282368942914733983725225242200390099 340282364898962204957716526434044135312 340282041382915593242643194408842156220 11944633796394530136900675391569970052 := by
  constructor <;> norm_num [up, dn, aa, gg, zz, V4]

theorem X_low {d : ℕ → ℝ} (d0 : d 0 = 0) (d2 : d 2 = 0) (odd : ∀ k, Odd k → d k = 0)
    (le : ∀ j, 2 ≤ j → j ≤ 40 → d (2 * j) ^ 2 ≤ (ubq j : ℝ)) {X1 : ℝ}
    (hX : ∀ n, ∑ k ∈ range n, d k ^ 2 ≤ X1) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (n : ℕ) :
    ∑ k ∈ range n, d k ^ 2 * y ^ k ≤ ∑ j ∈ Icc 2 40, (ubq j : ℝ) * y ^ (2 * j) + y ^ 82 * X1 := by
  have hlow : ∑ k ∈ range 82, d k ^ 2 * y ^ k ≤ ∑ j ∈ Icc 2 40, (ubq j : ℝ) * y ^ (2 * j) := by
    rw [show 82 = 2 * 40 + 1 + 1 from rfl, sum_range_succ, odd _ (by decide),
      Renyi.Tab.sum_even _ (fun k hk => by rw [odd k hk]; ring)]
    rw [← sum_subset (s₁ := Icc 2 40) (fun j hj => by
        have := mem_Icc.1 hj; exact mem_range.2 (by omega)) (fun j hj hj' => by
        have h40 := mem_range.1 hj
        have : j = 0 ∨ j = 1 := by rw [mem_Icc] at hj'; omega
        rcases this with rfl | rfl
        · rw [d0]; ring
        · rw [d2]; ring)]
    rw [zero_pow two_ne_zero, zero_mul, add_zero]
    exact sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (le j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2) (pow_nonneg h0 _)
  have hhigh : ∑ i ∈ range n, d (82 + i) ^ 2 * y ^ (82 + i) ≤ y ^ 82 * X1 := by
    have h := hX (82 + n)
    rw [sum_range_add] at h
    have h82 : 0 ≤ ∑ k ∈ range 82, d k ^ 2 := sum_nonneg fun k _ => sq_nonneg _
    calc ∑ i ∈ range n, d (82 + i) ^ 2 * y ^ (82 + i) ≤ ∑ i ∈ range n, y ^ 82 * d (82 + i) ^ 2 :=
          sum_le_sum fun i _ => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 (Nat.le_add_right _ _))
              (sq_nonneg _)
      _ = y ^ 82 * ∑ i ∈ range n, d (82 + i) ^ 2 := (mul_sum _ _ _).symm
      _ ≤ y ^ 82 * X1 := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg h0 _)
  calc ∑ k ∈ range n, d k ^ 2 * y ^ k ≤ ∑ k ∈ range (82 + n), d k ^ 2 * y ^ k :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_add_left _ _))
          fun k _ _ => mul_nonneg (sq_nonneg _) (pow_nonneg h0 _)
    _ = _ := sum_range_add _ _ _
    _ ≤ _ := add_le_add hlow hhigh

def lowB (i : ℕ) : ℚ := ∑ j ∈ Icc 2 40, ubq j * zq.getD i 0 ^ (2 * j) + zq.getD i 0 ^ 82 * Xq 13

theorem low_pts : ∀ i < 5, 0 ≤ zq.getD i 0 ∧ zq.getD i 0 ≤ 1 ∧ lowB i ≤ Xq i := by decide +kernel

theorem X_high (i : ℕ) (h5 : 5 ≤ i) (h13 : i ≤ 13) (n : ℕ) :
    ∑ k ∈ range n, law.d rho k ^ 2 * ((zq.getD i 0 : ℚ) : ℝ) ^ k ≤ (Xq i : ℝ) := by
  interval_cases i
  · have h := Xbound pt_5 mehler_ok_5 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound pt_6 mehler_ok_6 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound pt_7 mehler_ok_7 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound pt_8 mehler_ok_8 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound pt_9 mehler_ok_9 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound pt_10 mehler_ok_10 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound pt_11 mehler_ok_11 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound pt_12 mehler_ok_12 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h
  · have h := Xbound pt_13 mehler_ok_13 n
    simp only [zq, Xq, Xl, List.getD_cons_succ, List.getD_cons_zero]
    push_cast at h ⊢
    exact h

theorem dbh_X : ∀ i < zq.length, ∀ n,
    ∑ k ∈ range n, law.d rho k ^ 2 * ((zq.getD i 0 : ℚ) : ℝ) ^ k ≤ (Xq i : ℝ) := by
  intro i hi n
  have hl : zq.length = 14 := rfl
  rcases Nat.lt_or_ge i 5 with h | h
  · obtain ⟨h0, h1, h2⟩ := low_pts i h
    have hX : ∀ n, ∑ k ∈ range n, law.d rho k ^ 2 ≤ (Xq 13 : ℝ) := fun n => by
      have h13 := X_high 13 (by norm_num) le_rfl n
      have e : ((zq.getD 13 0 : ℚ) : ℝ) = 1 := by
        simp only [zq, List.getD_cons_succ, List.getD_cons_zero]; norm_num
      simpa only [e, one_pow, mul_one] using h13
    refine (X_low dbh_d0 dbh_d2 dbh_odd specLow hX (by exact_mod_cast h0) (by exact_mod_cast h1) n).trans ?_
    have h' := (Rat.cast_le (K := ℝ)).2 h2
    unfold lowB at h'
    simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow] using h'
  · exact X_high i h (by omega) n

end Htop

theorem dbh : DBH (law.d rho) where
  d0 := dbh_d0
  d2 := dbh_d2
  odd := dbh_odd
  le := specLow
  X := Htop.dbh_X

end Moulin.Proof.Nonce
