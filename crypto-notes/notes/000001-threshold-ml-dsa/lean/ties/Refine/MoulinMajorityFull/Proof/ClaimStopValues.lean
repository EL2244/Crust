import Refine.MoulinMajorityFull.Proof.ClaimCoordinatorRareAudit
import Refine.MoulinMajorityFull.Proof.ClaimStopSums
import Refine.MoulinMajorityFull.Proof.ClaimStopsBall
import Refine.MoulinMajorityFull.Proof.ClaimStopsSpent
/-! # Values of the bound on stops

StopValues bounds stops v M + clashes k of Proof.ClaimSpec for each M that Reach allows under the game's caps, so for
M below 2^52 and at most 2^20 hosts. It takes one premise of its own, that two uniform seeds give one host key with
chance at most 2^-200. No theorem shows this for ML-KEM-1024. Its public key depends on 32 bytes of the seed, so this
chance is at least 2^-256, and the premise leaves a factor of 2^56 for values that give one key. The proof bounds the
chance of a spent stream by 2^-2000, of a spent draw of the audit by 2^-1000 and of a short answer of H by 2^-310. Among its terms the search for a short
answer leads in the first three values, and blank keys of draws, near 2^-158, in the last. -/
open Common Moulin MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

set_option exponentiation.threshold 2100 in
theorem mu3_le : spentChance Moulin.P + spentChance q + auditChance ≤ 3 * (1 / 2 ^ 1000) := by
  have h1 := spentChance_le Moulin.P (Or.inl rfl)
  have h2 := spentChance_le q (Or.inr rfl)
  have h3 := auditChance_le
  have e : (1 : ℝ) / 2 ^ 2000 ≤ 1 / 2 ^ 1000 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  linarith
theorem mu3_nonneg : 0 ≤ spentChance Moulin.P + spentChance q + auditChance :=
  add_nonneg (add_nonneg (spentChance_nonneg Moulin.P) (spentChance_nonneg q)) auditChance_nonneg

theorem M_le52 (k : Kit G) (M : ℕ) (hc : Caps k (sent M)) (hr : Reach k M) : (M : ℝ) ≤ 2 ^ 52 := by
  have h1 : 32 * sent M ≤ G.maxAttempts := hr.2.2.1
  have h2 : G.maxAttempts ≤ 2 ^ 60 := hc.2.2.1
  have : M ≤ 2 ^ 52 := by unfold sent at h1; norm_num at h2 ⊢; omega
  exact_mod_cast this

theorem stops_leS (v : Gains) (M : ℕ) (A B C E : ℝ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hA : v.search 2 (calls (sent M)) (spentChance Moulin.P + spentChance q + auditChance) ≤ A)
    (hB : v.search 2 (calls (sent M)) ballChance ≤ B) (hC : v.collide 2 (calls (sent M)) (1 / 2 ^ 512) ≤ C)
    (hE : blankB v M ≤ E) : stops v M ≤ A + B + C + M * (3 / 2 ^ 512) + E := by
  unfold stops
  exact add_le_add (add_le_add (add_le_add (add_le_add (max_le hA0 hA) (max_le hB0 hB)) (max_le hC0 hC)) le_rfl) hE
theorem blankB_le_of (v : Gains) (M : ℕ) (B0 E X : ℝ) (hB : (M : ℝ) * (2 ^ 43 * (2 / 2 ^ 255)) ≤ B0)
    (hE : v.freshE 2 (calls (sent M)) M (3 / 2 ^ 512) ≤ E) (hX0 : 0 ≤ v.freshX 2 (calls (sent M)) M (3 / 2 ^ 512))
    (hX : v.freshX 2 (calls (sent M)) M (3 / 2 ^ 512) ≤ X) : blankB v M ≤ (√(B0 + E) + X) ^ 2 := by
  unfold blankB
  exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) hX0)
    (add_le_add (Real.sqrt_le_sqrt (add_le_add hB hE)) hX) 2

set_option exponentiation.threshold 1100 in
theorem mixed180S (k : Kit G) (M : ℕ) (hc : Caps k (sent M)) (hr : Reach k M) (hk : keyClash k ≤ 1 / 2 ^ 200) :
    stops (Mix.mixed (2 ^ 180) (2 ^ 32) (2 ^ 180)) M + clashes k ≤ 1 / 2 ^ 93 := by
  have hn := calls_le96 k M hc hr
  have hM : (M : ℝ) ≤ 2 ^ 52 := M_le52 k M hc hr
  have hn' : ((calls (sent M) : ℕ) : ℝ) + 2 * ((2 ^ 180 : ℕ) : ℝ) ≤ 2 ^ 96 + 2 * 2 ^ 180 := by push_cast; linarith
  have hA := qsearch_le (2 ^ 180) (2 ^ 32) (2 ^ 180) (calls (sent M)) _ (3 * (1 / 2 ^ 1000)) (1 / 2 ^ 400) (1 / 2 ^ 390)
    mu3_nonneg mu3_le (by positivity) (by positivity)
    ((mul_le_mul_of_nonneg_right hn' (by positivity)).trans (by norm_num)) (by push_cast; norm_num)
  have hB := qsearch_le (2 ^ 180) (2 ^ 32) (2 ^ 180) (calls (sent M)) _ (1 / 2 ^ 310) (1 / 2 ^ 64) (1 / 2 ^ 48)
    ballChance_nonneg ballChance_le310 (by positivity) (by positivity)
    ((mul_le_mul_of_nonneg_right hn' (by positivity)).trans (by norm_num)) (by push_cast; norm_num)
  have hC := qcollide_le (2 ^ 180) (2 ^ 32) (2 ^ 180) (calls (sent M)) (1 / 2 ^ 512) (17 / 4 * 2 ^ 106) (5 * 2 ^ 90)
    (1 / 2 ^ 329) (by positivity) (by positivity) (by positivity) (by push_cast; norm_num)
    (by push_cast; push_cast at hn'; nlinarith) (by
      have : 3 * (((2 ^ 180 : ℕ) : ℝ)) + (((calls (sent M) : ℕ) : ℝ) + 2 * ((2 ^ 180 : ℕ) : ℝ)) ≤ 2 ^ 183 := by
        push_cast at hn' ⊢; linarith
      calc _ ≤ (2 : ℝ) ^ 183 * (1 / 2 ^ 512) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = 1 / 2 ^ 329 := by norm_num)
  have hF : (2 * ((2 ^ 180 : ℕ) : ℝ) + (((calls (sent M) : ℕ) : ℝ) + 2 * ((2 ^ 180 : ℕ) : ℝ))) * (M : ℝ) * (3 / 2 ^ 512) ≤
      (2 ^ (-115 : ℤ) : ℝ) ^ 2 := by
    have h1 : 2 * ((2 ^ 180 : ℕ) : ℝ) + (((calls (sent M) : ℕ) : ℝ) + 2 * ((2 ^ 180 : ℕ) : ℝ)) ≤ 2 ^ 183 := by
      push_cast at hn' ⊢; linarith
    calc _ ≤ (2 : ℝ) ^ 183 * 2 ^ 52 * (3 / 2 ^ 512) := by gcongr
      _ ≤ _ := by norm_num
  have hE := blankB_le_of (Mix.mixed (2 ^ 180) (2 ^ 32) (2 ^ 180)) M (2 ^ 52 * (2 ^ 43 * (2 / 2 ^ 255))) ((2 ^ (-115 : ℤ) : ℝ) ^ 2)
    (2 ^ (-115 : ℤ)) (by gcongr) (by simp only [Mix.mixed, Gains.quantum]; push_cast at hF ⊢; linarith)
    (by simp only [Mix.mixed, Gains.quantum]; exact Real.sqrt_nonneg _)
    (by simp only [Mix.mixed, Gains.quantum]; exact (Real.sqrt_le_left (by positivity)).2 (by push_cast at hF ⊢; linarith))
  have hsq : √((2 : ℝ) ^ 52 * (2 ^ 43 * (2 / 2 ^ 255)) + (2 ^ (-115 : ℤ)) ^ 2) ≤ 2 ^ (-79 : ℤ) :=
    (Real.sqrt_le_left (by positivity)).2 (by norm_num)
  have hE' : blankB (Mix.mixed (2 ^ 180) (2 ^ 32) (2 ^ 180)) M ≤ (2 ^ (-79 : ℤ) + 2 ^ (-115 : ℤ) : ℝ) ^ 2 :=
    hE.trans (pow_le_pow_left₀ (by positivity) (add_le_add hsq le_rfl) 2)
  have hs := stops_leS _ M _ _ _ _ (by positivity) (by positivity) (by positivity) hA hB hC hE'
  have hD : (M : ℝ) * (3 / 2 ^ 512) ≤ 2 ^ 52 * (3 / 2 ^ 512) := mul_le_mul_of_nonneg_right hM (by positivity)
  have hK := clashes_le k hc hk
  have num : ((1 : ℝ) / 2 ^ 400 + 2 * (1 / 2 ^ 390)) ^ 2 + (1 / 2 ^ 64 + 2 * (1 / 2 ^ 48)) ^ 2 +
      (8 * (17 / 4 * 2 ^ 106) + 5 * 2 ^ 90) ^ 2 * (1 / 2 ^ 329) + 2 ^ 52 * (3 / 2 ^ 512) +
      (2 ^ (-79 : ℤ) + 2 ^ (-115 : ℤ)) ^ 2 + 1 / 2 ^ 160 ≤ 1 / 2 ^ 93 := by
    norm_num
  linarith

set_option exponentiation.threshold 1100 in
theorem mixed128S (k : Kit G) (M : ℕ) (hc : Caps k (sent M)) (hr : Reach k M) (hk : keyClash k ≤ 1 / 2 ^ 200) :
    stops (Mix.mixed (2 ^ 128) (2 ^ 32) (2 ^ 128)) M + clashes k ≤ 1 / 2 ^ 145 := by
  have hn := calls_le96 k M hc hr
  have hM : (M : ℝ) ≤ 2 ^ 52 := M_le52 k M hc hr
  have hn' : ((calls (sent M) : ℕ) : ℝ) + 2 * ((2 ^ 128 : ℕ) : ℝ) ≤ 2 ^ 96 + 2 * 2 ^ 128 := by push_cast; linarith
  have hA := qsearch_le (2 ^ 128) (2 ^ 32) (2 ^ 128) (calls (sent M)) _ (3 * (1 / 2 ^ 1000)) (1 / 2 ^ 430) (1 / 2 ^ 418)
    mu3_nonneg mu3_le (by positivity) (by positivity)
    ((mul_le_mul_of_nonneg_right hn' (by positivity)).trans (by norm_num)) (by push_cast; norm_num)
  have hB := qsearch_le (2 ^ 128) (2 ^ 32) (2 ^ 128) (calls (sent M)) _ (1 / 2 ^ 310) (1 / 2 ^ 90) (1 / 2 ^ 74)
    ballChance_nonneg ballChance_le310 (by positivity) (by positivity)
    ((mul_le_mul_of_nonneg_right hn' (by positivity)).trans (by norm_num)) (by push_cast; norm_num)
  have hC := qcollide_le (2 ^ 128) (2 ^ 32) (2 ^ 128) (calls (sent M)) (1 / 2 ^ 512) (17 / 4 * 2 ^ 80) (5 * 2 ^ 96)
    (1 / 2 ^ 381) (by positivity) (by positivity) (by positivity) (by push_cast; norm_num)
    (by push_cast; push_cast at hn'; nlinarith) (by
      have : 3 * (((2 ^ 128 : ℕ) : ℝ)) + (((calls (sent M) : ℕ) : ℝ) + 2 * ((2 ^ 128 : ℕ) : ℝ)) ≤ 2 ^ 131 := by
        push_cast at hn' ⊢; linarith
      calc _ ≤ (2 : ℝ) ^ 131 * (1 / 2 ^ 512) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = 1 / 2 ^ 381 := by norm_num)
  have hF : (2 * ((2 ^ 128 : ℕ) : ℝ) + (((calls (sent M) : ℕ) : ℝ) + 2 * ((2 ^ 128 : ℕ) : ℝ))) * (M : ℝ) * (3 / 2 ^ 512) ≤
      (2 ^ (-115 : ℤ) : ℝ) ^ 2 := by
    have h1 : 2 * ((2 ^ 128 : ℕ) : ℝ) + (((calls (sent M) : ℕ) : ℝ) + 2 * ((2 ^ 128 : ℕ) : ℝ)) ≤ 2 ^ 131 := by
      push_cast at hn' ⊢; linarith
    calc _ ≤ (2 : ℝ) ^ 131 * 2 ^ 52 * (3 / 2 ^ 512) := by gcongr
      _ ≤ _ := by norm_num
  have hE := blankB_le_of (Mix.mixed (2 ^ 128) (2 ^ 32) (2 ^ 128)) M (2 ^ 52 * (2 ^ 43 * (2 / 2 ^ 255))) ((2 ^ (-115 : ℤ) : ℝ) ^ 2)
    (2 ^ (-115 : ℤ)) (by gcongr) (by simp only [Mix.mixed, Gains.quantum]; push_cast at hF ⊢; linarith)
    (by simp only [Mix.mixed, Gains.quantum]; exact Real.sqrt_nonneg _)
    (by simp only [Mix.mixed, Gains.quantum]; exact (Real.sqrt_le_left (by positivity)).2 (by push_cast at hF ⊢; linarith))
  have hsq : √((2 : ℝ) ^ 52 * (2 ^ 43 * (2 / 2 ^ 255)) + (2 ^ (-115 : ℤ)) ^ 2) ≤ 2 ^ (-79 : ℤ) :=
    (Real.sqrt_le_left (by positivity)).2 (by norm_num)
  have hE' : blankB (Mix.mixed (2 ^ 128) (2 ^ 32) (2 ^ 128)) M ≤ (2 ^ (-79 : ℤ) + 2 ^ (-115 : ℤ) : ℝ) ^ 2 :=
    hE.trans (pow_le_pow_left₀ (by positivity) (add_le_add hsq le_rfl) 2)
  have hs := stops_leS _ M _ _ _ _ (by positivity) (by positivity) (by positivity) hA hB hC hE'
  have hD : (M : ℝ) * (3 / 2 ^ 512) ≤ 2 ^ 52 * (3 / 2 ^ 512) := mul_le_mul_of_nonneg_right hM (by positivity)
  have hK := clashes_le k hc hk
  have num : ((1 : ℝ) / 2 ^ 430 + 2 * (1 / 2 ^ 418)) ^ 2 + (1 / 2 ^ 90 + 2 * (1 / 2 ^ 74)) ^ 2 +
      (8 * (17 / 4 * 2 ^ 80) + 5 * 2 ^ 96) ^ 2 * (1 / 2 ^ 381) + 2 ^ 52 * (3 / 2 ^ 512) +
      (2 ^ (-79 : ℤ) + 2 ^ (-115 : ℤ)) ^ 2 + 1 / 2 ^ 160 ≤ 1 / 2 ^ 145 := by
    norm_num
  linarith

set_option exponentiation.threshold 1100 in
theorem counted_atS (k : Kit G) (M a : ℕ) (ha : a ≤ 180) (hc : Caps k (sent M)) (hr : Reach k M)
    (hk : keyClash k ≤ 1 / 2 ^ 200) : stops (Gains.counted (2 ^ a)) M + clashes k ≤
      (2 * 2 ^ a + 2 ^ 96) * (3 * (1 / 2 ^ 1000)) + (2 * 2 ^ a + 2 ^ 96) * (1 / 2 ^ 310) +
        (2 * 2 ^ a + 2 ^ 96) ^ 2 * (1 / 2 ^ 512) + 2 ^ 52 * (3 / 2 ^ 512) + (2 ^ (-79 : ℤ)) ^ 2 + 1 / 2 ^ 160 := by
  have hn := calls_le96 k M hc hr
  have hM : (M : ℝ) ≤ 2 ^ 52 := M_le52 k M hc hr
  have hpa : ((2 ^ a : ℕ) : ℝ) ≤ 2 ^ 180 := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) ha
  have hn' : 2 * (((2 ^ a : ℕ) : ℝ)) + ((calls (sent M) : ℕ) : ℝ) ≤ 2 * 2 ^ a + 2 ^ 96 := by push_cast; linarith
  have h182 : (2 : ℝ) * 2 ^ a + 2 ^ 96 ≤ 2 ^ 182 := by
    have : (2 : ℝ) ^ 96 ≤ 2 ^ 180 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have e : (2 : ℝ) ^ 182 = 4 * 2 ^ 180 := by norm_num
    push_cast at hpa; linarith
  have h0 : (0 : ℝ) ≤ 2 * (((2 ^ a : ℕ) : ℝ)) + ((calls (sent M) : ℕ) : ℝ) := by positivity
  have hA := csearch_le (2 ^ a) (calls (sent M)) _ (3 * (1 / 2 ^ 1000)) _ mu3_nonneg mu3_le
    (mul_le_mul_of_nonneg_right hn' (by positivity))
  have hB := csearch_le (2 ^ a) (calls (sent M)) _ (1 / 2 ^ 310) _ ballChance_nonneg ballChance_le310
    (mul_le_mul_of_nonneg_right hn' (by positivity))
  have hC := ccollide_le (2 ^ a) (calls (sent M)) (1 / 2 ^ 512) ((2 * 2 ^ a + 2 ^ 96) ^ 2 * (1 / 2 ^ 512)) (by positivity)
    (by rw [sq]; exact mul_le_mul_of_nonneg_right (mul_le_mul hn' hn' h0 (by positivity)) (by positivity))
  have hF : (2 * ((2 ^ a : ℕ) : ℝ) + ((calls (sent M) : ℕ) : ℝ)) * (M : ℝ) * (3 / 2 ^ 512) ≤ (2 ^ (-115 : ℤ) : ℝ) ^ 2 := by
    calc _ ≤ (2 : ℝ) ^ 182 * 2 ^ 52 * (3 / 2 ^ 512) := by gcongr; exact hn'.trans h182
      _ ≤ _ := by norm_num
  have hE := blankB_le_of (Gains.counted (2 ^ a)) M (2 ^ 52 * (2 ^ 43 * (2 / 2 ^ 255))) ((2 ^ (-115 : ℤ) : ℝ) ^ 2) 0
    (by gcongr) (by simp only [Gains.counted]; push_cast at hF ⊢; linarith) (by simp [Gains.counted]) (by simp [Gains.counted])
  have hsq : √((2 : ℝ) ^ 52 * (2 ^ 43 * (2 / 2 ^ 255)) + (2 ^ (-115 : ℤ)) ^ 2) ≤ 2 ^ (-79 : ℤ) :=
    (Real.sqrt_le_left (by positivity)).2 (by norm_num)
  have hE' : blankB (Gains.counted (2 ^ a)) M ≤ (2 ^ (-79 : ℤ) : ℝ) ^ 2 :=
    hE.trans (pow_le_pow_left₀ (by positivity) (by simpa using hsq) 2)
  have hs := stops_leS _ M _ _ _ _ (by positivity) (by positivity) (by positivity) hA hB hC hE'
  have hD : (M : ℝ) * (3 / 2 ^ 512) ≤ 2 ^ 52 * (3 / 2 ^ 512) := mul_le_mul_of_nonneg_right hM (by positivity)
  have hK := clashes_le k hc hk
  linarith
set_option exponentiation.threshold 1100 in
theorem counted180S (k : Kit G) (M : ℕ) (hc : Caps k (sent M)) (hr : Reach k M) (hk : keyClash k ≤ 1 / 2 ^ 200) :
    stops (Gains.counted (2 ^ 180)) M + clashes k ≤ 1 / 2 ^ 128 :=
  (counted_atS k M 180 le_rfl hc hr hk).trans (by norm_num)
set_option exponentiation.threshold 1100 in
theorem counted128S (k : Kit G) (M : ℕ) (hc : Caps k (sent M)) (hr : Reach k M) (hk : keyClash k ≤ 1 / 2 ^ 200) :
    stops (Gains.counted (2 ^ 128)) M + clashes k ≤ 1 / 2 ^ 157 :=
  (counted_atS k M 128 (by norm_num) hc hr hk).trans (by norm_num)

/-- The stops cost at most 2^-93 against 2^180 quantum calls in depth 2^32 beside 2^180 classical calls, and 2^-145 at
2^128 calls of each kind in the same depth. Against classical attackers they cost at most 2^-128 at 2^180 calls and
2^-157 at 2^128. -/
def StopValues : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), Caps k (sent M) → Reach k M → keyClash k ≤ 1 / 2 ^ 200 →
  stops (Mix.mixed (2 ^ 180) (2 ^ 32) (2 ^ 180)) M + clashes k ≤ 1 / 2 ^ 93 ∧
  stops (Mix.mixed (2 ^ 128) (2 ^ 32) (2 ^ 128)) M + clashes k ≤ 1 / 2 ^ 145 ∧
  stops (Gains.counted (2 ^ 180)) M + clashes k ≤ 1 / 2 ^ 128 ∧
  stops (Gains.counted (2 ^ 128)) M + clashes k ≤ 1 / 2 ^ 157
theorem stopValues : StopValues := fun _ k M hc hr hk =>
  ⟨mixed180S k M hc hr hk, mixed128S k M hc hr hk, counted180S k M hc hr hk, counted128S k M hc hr hk⟩
end Refine.MoulinMajorityFull
