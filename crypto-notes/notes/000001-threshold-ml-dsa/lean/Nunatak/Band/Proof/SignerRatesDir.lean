import Nunatak.Band.Proof.SignerOpen
/-! # The mean moduli of the windows of a signer's opened attempts

Outside the band a coefficient of the nonce is known up to a window whose length is read from the sent value alone: a full
coarse cell gives 32,768 values, and the last cell, which is shorter, gives 31,744 or 31,745. On the band it is known up to a
window of 8 values, or 1 at the single value q - 1. The commitment has windows of 8,192 (7,680 or 7,681 in the last cell)
and of 4. The sent value is uniform, so the mean modulus over the lengths is the envelope of Env. -/
noncomputable section
set_option maxRecDepth 100000
namespace Nunatak.Band
open Classical Finset Common Common.Regularity Common.Regularity.Windows
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

/-- The lengths of the coarse and the fine window of a coefficient of the nonce, and of the commitment, from its sent value. -/
def lZ0 (v : Fq) : ℕ := winZ0 (2 ^ 18 * (v.val / 2 ^ 18) + v.val % 8)
def lZ1 (v : Fq) : ℕ := winZ1 (64 * (v.val / 64) + v.val % 8)
def lR0 (v : Fq) : ℕ := winR0 (2 ^ 17 * (v.val / 2 ^ 17) + v.val % 16)
def lR1 (v : Fq) : ℕ := winR1 (64 * (v.val / 64) + v.val % 16)

theorem zOfSent_eq (x : ModPair) :
    zOfSent x = (fun i => (lZ0 (x.1 i), lZ1 (x.1 i)), fun k => (lR0 (x.2 k), lR1 (x.2 k))) := rfl

theorem lZ0_le (v : Fq) : lZ0 v ≤ q := by
  unfold lZ0 winZ0
  have := min_le_right (2 ^ 18 * ((2 ^ 18 * (v.val / 2 ^ 18) + v.val % 8) / 2 ^ 18 + 1)) q
  omega
theorem lZ1_le (v : Fq) : lZ1 v ≤ q := by
  unfold lZ1 winZ1
  have := min_le_right (64 * ((64 * (v.val / 64) + v.val % 8) / 64 + 1)) q
  omega
theorem lR0_le (v : Fq) : lR0 v ≤ q := by
  unfold lR0 winR0
  have := min_le_right (2 ^ 17 * ((2 ^ 17 * (v.val / 2 ^ 17) + v.val % 16) / 2 ^ 17 + 1)) q
  omega
theorem lR1_le (v : Fq) : lR1 v ≤ q := by
  unfold lR1 winR1
  have := min_le_right (64 * ((64 * (v.val / 64) + v.val % 16) / 64 + 1)) q
  omega

/-! ## The modulus of a window -/

theorem norm_meanChar_span {L : ℕ} (hL : L ≤ q) (x : Fq) : ‖meanChar (Regularity.span 0 L) x‖ = dir L x := by
  rw [meanChar, norm_div, Complex.norm_natCast, card_span 0 hL]
  rfl

theorem dir_nonneg (W : ℕ) (x : Fq) : 0 ≤ dir W x := div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)

theorem dir_le_one (W : ℕ) (x : Fq) : dir W x ≤ 1 := by
  unfold dir
  refine div_le_one_of_le₀ ((Num.norm_hat_le_card _ x).trans ?_) (Nat.cast_nonneg _)
  have : #(Regularity.span 0 W) ≤ W := by
    unfold Regularity.span
    exact card_image_le.trans (card_range W).le
  exact_mod_cast this

theorem hat_neg (S : Finset Fq) (x : Fq) : hat S (-x) = (starRingEnd ℂ) (hat S x) := by
  simp only [hat, map_sum, neg_mul, AddChar.map_neg_eq_conj]

theorem dir_neg (W : ℕ) (x : Fq) : dir W (-x) = dir W x := by
  unfold dir
  rw [hat_neg, Complex.norm_conj]

theorem modZ_neg (x : Fq) : Env.modZ (-x) = Env.modZ x := by
  simp only [Env.modZ, Env.lenZ, Env.dirLZ, dir_neg]
theorem modR_neg (x : Fq) : Env.modR (-x) = Env.modR x := by
  simp only [Env.modR, Env.lenR, Env.dirLR, dir_neg]
theorem sqZ_neg (w : Env.Weights) (x : Fq) : Env.sqZ w (-x) = Env.sqZ w x := by
  simp only [Env.sqZ, Env.lenZ2, Env.dirLZ, dir_neg]
theorem sqR_neg (w : Env.Weights) (x : Fq) : Env.sqR w (-x) = Env.sqR w x := by
  simp only [Env.sqR, Env.lenR2, Env.dirLR, dir_neg]

/-! ## Sums over the sent value -/

/-- A sum over Fq of a function of the value is a sum over the first q numbers. -/
theorem sum_fq (g : ℕ → ℝ) : ∑ v : Fq, g v.val = ∑ u ∈ range q, g u := by
  refine sum_nbij (fun v : Fq => v.val) (fun v _ => mem_range.2 (ZMod.val_lt v))
    (fun a _ b _ h => ZMod.val_injective q h) (fun u hu => ?_) (fun _ _ => rfl)
  refine ⟨(u : Fq), mem_coe.2 (mem_univ _), ?_⟩
  exact ZMod.val_natCast_of_lt (mem_range.1 hu)

theorem expect_fq (g : ℕ → ℝ) : 𝔼 v : Fq, g v.val = (∑ u ∈ range q, g u) / q := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, sum_fq]

/-- A sum over the first q numbers of a function that is a below m and at most b above. -/
theorem sum_split_le (g : ℕ → ℝ) {m : ℕ} (hm : m ≤ q) (a b : ℝ) (ha : ∀ u < m, g u = a)
    (hb : ∀ u, m ≤ u → u < q → g u ≤ b) : ∑ u ∈ range q, g u ≤ m * a + ((q - m : ℕ) : ℝ) * b := by
  rw [← sum_range_add_sum_Ico g hm]
  have e : ∑ u ∈ range m, g u = m * a := by
    rw [sum_congr rfl fun u hu => ha u (mem_range.1 hu), sum_const, card_range, nsmul_eq_mul]
  have l : ∑ u ∈ Ico m q, g u ≤ ((q - m : ℕ) : ℝ) * b := by
    refine (sum_le_sum fun u hu => hb u (mem_Ico.1 hu).1 (mem_Ico.1 hu).2).trans (le_of_eq ?_)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  linarith

/-! ## The lengths -/

theorem winZ0_full {u : ℕ} (h : u < 8126464) : winZ0 (2 ^ 18 * (u / 2 ^ 18) + u % 8) = 32768 := by
  unfold winZ0; simp only [q]; omega
theorem winZ0_last {u : ℕ} (h0 : 8126464 ≤ u) (h1 : u < q) :
    winZ0 (2 ^ 18 * (u / 2 ^ 18) + u % 8) = 31744 ∨ winZ0 (2 ^ 18 * (u / 2 ^ 18) + u % 8) = 31745 := by
  unfold winZ0; simp only [q] at *; omega
theorem winZ1_full {u : ℕ} (h : u < 8380416) : winZ1 (64 * (u / 64) + u % 8) = 8 := by
  unfold winZ1; simp only [q]; omega
theorem winR0_full {u : ℕ} (h : u < 8257536) : winR0 (2 ^ 17 * (u / 2 ^ 17) + u % 16) = 8192 := by
  unfold winR0; simp only [q]; omega
theorem winR0_last {u : ℕ} (h0 : 8257536 ≤ u) (h1 : u < q) :
    winR0 (2 ^ 17 * (u / 2 ^ 17) + u % 16) = 7680 ∨ winR0 (2 ^ 17 * (u / 2 ^ 17) + u % 16) = 7681 := by
  unfold winR0; simp only [q] at *; omega
theorem winR1_full {u : ℕ} (h : u < 8380416) : winR1 (64 * (u / 64) + u % 16) = 4 := by
  unfold winR1; simp only [q]; omega

/-! ## The means over the sent value -/

theorem q_real : (q : ℝ) = 8380417 := by norm_num [q]

/-- The mean over the coarse lengths, against a bound F that is monotone in the modulus. -/
theorem mean_coarse (F : ℝ → ℝ) (hF : Monotone F) (L L1 L2 : ℕ) (m : ℕ) (hm : m ≤ q) (x : Fq) (len : ℕ → ℕ)
    (hfull : ∀ u < m, len u = L) (hlast : ∀ u, m ≤ u → u < q → len u = L1 ∨ len u = L2) :
    𝔼 v : Fq, F (dir (len v.val) x) ≤
      (m * F (dir L x) + ((q - m : ℕ) : ℝ) * F (max (dir L1 x) (dir L2 x))) / q := by
  rw [expect_fq (fun u => F (dir (len u) x))]
  refine div_le_div_of_nonneg_right (sum_split_le _ hm _ _ (fun u hu => by rw [hfull u hu]) fun u h0 h1 => ?_)
    (Nat.cast_nonneg _)
  rcases hlast u h0 h1 with e | e <;> rw [e] <;> exact hF (by simp)

theorem mean_dirZ0 (x : Fq) : 𝔼 v : Fq, dir (lZ0 v) x ≤ Env.lenZ x := by
  have h := mean_coarse id monotone_id 32768 31744 31745 8126464 (by norm_num [q]) x
    (fun u => winZ0 (2 ^ 18 * (u / 2 ^ 18) + u % 8)) (fun u hu => winZ0_full hu) (fun u h0 h1 => winZ0_last h0 h1)
  refine h.trans (le_of_eq ?_)
  simp only [id, Env.lenZ, Env.lastZ, Env.dirLZ, q_real]
  have e : ((q - 8126464 : ℕ) : ℝ) = 253953 := by norm_num [q]
  rw [e]
  field_simp
  ring

theorem mean_dirZ0_sq (x : Fq) : 𝔼 v : Fq, dir (lZ0 v) x ^ 2 ≤ Env.lenZ2 x := by
  have h := mean_coarse (fun t => (max t 0) ^ 2) (fun a b hab => pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max hab le_rfl) 2) 32768 31744 31745 8126464 (by norm_num [q]) x
    (fun u => winZ0 (2 ^ 18 * (u / 2 ^ 18) + u % 8)) (fun u hu => winZ0_full hu) (fun u h0 h1 => winZ0_last h0 h1)
  have m0 (W : ℕ) : max (dir W x) 0 = dir W x := max_eq_left (dir_nonneg W x)
  have m1 : max (max (dir 31744 x) (dir 31745 x)) 0 = max (dir 31744 x) (dir 31745 x) :=
    max_eq_left ((dir_nonneg _ x).trans (le_max_left _ _))
  simp only [m0, m1] at h
  refine h.trans (le_of_eq ?_)
  simp only [Env.lenZ2, Env.lastZ, Env.dirLZ, q_real]
  have e : ((q - 8126464 : ℕ) : ℝ) = 253953 := by norm_num [q]
  rw [e]
  field_simp
  ring

theorem mean_dirR0 (x : Fq) : 𝔼 v : Fq, dir (lR0 v) x ≤ Env.lenR x := by
  have h := mean_coarse id monotone_id 8192 7680 7681 8257536 (by norm_num [q]) x
    (fun u => winR0 (2 ^ 17 * (u / 2 ^ 17) + u % 16)) (fun u hu => winR0_full hu) (fun u h0 h1 => winR0_last h0 h1)
  refine h.trans (le_of_eq ?_)
  simp only [id, Env.lenR, Env.lastR, Env.dirLR, q_real]
  have e : ((q - 8257536 : ℕ) : ℝ) = 122881 := by norm_num [q]
  rw [e]
  field_simp
  ring

theorem mean_dirR0_sq (x : Fq) : 𝔼 v : Fq, dir (lR0 v) x ^ 2 ≤ Env.lenR2 x := by
  have h := mean_coarse (fun t => (max t 0) ^ 2) (fun a b hab => pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max hab le_rfl) 2) 8192 7680 7681 8257536 (by norm_num [q]) x
    (fun u => winR0 (2 ^ 17 * (u / 2 ^ 17) + u % 16)) (fun u hu => winR0_full hu) (fun u h0 h1 => winR0_last h0 h1)
  have m0 (W : ℕ) : max (dir W x) 0 = dir W x := max_eq_left (dir_nonneg W x)
  have m1 : max (max (dir 7680 x) (dir 7681 x)) 0 = max (dir 7680 x) (dir 7681 x) :=
    max_eq_left ((dir_nonneg _ x).trans (le_max_left _ _))
  simp only [m0, m1] at h
  refine h.trans (le_of_eq ?_)
  simp only [Env.lenR2, Env.lastR, Env.dirLR, q_real]
  have e : ((q - 8257536 : ℕ) : ℝ) = 122881 := by norm_num [q]
  rw [e]
  field_simp
  ring

/-- The mean over the fine lengths: one window of W values, except at the single value q - 1. -/
theorem mean_fine_sq (W : ℕ) (x : Fq) (len : ℕ → ℕ) (hfull : ∀ u < 8380416, len u = W) :
    𝔼 v : Fq, dir (len v.val) x ^ 2 ≤ dir W x ^ 2 + 1 / q := by
  rw [expect_fq (fun u => dir (len u) x ^ 2)]
  have h := sum_split_le (fun u => dir (len u) x ^ 2) (m := 8380416) (by norm_num [q]) (dir W x ^ 2) 1
    (fun u hu => by simp only [hfull u hu]) fun u _ _ => pow_le_one₀ (dir_nonneg _ x) (dir_le_one _ x)
  have e : ((q - 8380416 : ℕ) : ℝ) = 1 := by norm_num [q]
  rw [e] at h
  rw [q_real]
  have hs : 0 ≤ dir W x ^ 2 := sq_nonneg _
  rw [div_le_iff₀ (by norm_num)]
  have : (dir W x ^ 2 + 1 / 8380417) * 8380417 = 8380417 * dir W x ^ 2 + 1 := by field_simp
  rw [this]
  push_cast at h
  linarith

theorem mean_dirZ1_sq (x : Fq) : 𝔼 v : Fq, dir (lZ1 v) x ^ 2 ≤ dir 8 x ^ 2 + 1 / q :=
  mean_fine_sq 8 x (fun u => winZ1 (64 * (u / 64) + u % 8)) fun u hu => winZ1_full hu

theorem mean_dirR1_sq (x : Fq) : 𝔼 v : Fq, dir (lR1 v) x ^ 2 ≤ dir 4 x ^ 2 + 1 / q :=
  mean_fine_sq 4 x (fun u => winR1 (64 * (u / 64) + u % 16)) fun u hu => winR1_full hu

/-! ## The envelopes -/

theorem chiZ_le_one : Env.chiZ ≤ 1 := by
  unfold Env.chiZ; rw [q_real, div_le_one (by norm_num)]; norm_num
theorem chiR_le_one : Env.chiR ≤ 1 := by
  unfold Env.chiR; rw [q_real, div_le_one (by norm_num)]; norm_num

theorem mean_modZ (x : Fq) : 𝔼 v : Fq, ((1 - Env.chiZ) * dir (lZ0 v) x + Env.chiZ) ≤ Env.modZ x := by
  rw [expect_add_distrib, ← mul_expect, Fintype.expect_const, Env.modZ]
  exact add_le_add (mul_le_mul_of_nonneg_left (mean_dirZ0 x) (sub_nonneg.2 chiZ_le_one)) le_rfl

theorem mean_modR (x : Fq) : 𝔼 v : Fq, ((1 - Env.chiR) * dir (lR0 v) x + Env.chiR) ≤ Env.modR x := by
  rw [expect_add_distrib, ← mul_expect, Fintype.expect_const, Env.modR]
  exact add_le_add (mul_le_mul_of_nonneg_left (mean_dirR0 x) (sub_nonneg.2 chiR_le_one)) le_rfl

theorem shapeOf_zero (z : ℕ × ℕ) : shapeOf z 0 = Regularity.span 0 z.1 := by simp [shapeOf]
theorem shapeOf_one (z : ℕ × ℕ) : shapeOf z 1 = Regularity.span 0 z.2 := by simp [shapeOf]

theorem norm_sq_le_one (S : Finset Fq) (x : Fq) : ‖meanChar S x‖ ^ 2 ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (norm_meanChar_le S x)

/-- One coefficient's weighted sum of squared moduli, at a sent value. -/
theorem sq_point (a0 a1 a2 : ℝ) (h1 : 0 ≤ a2) (z : ℕ × ℕ) (hz0 : z.1 ≤ q) (hz1 : z.2 ≤ q) (x : Fq) :
    ∑ τ : Fin 3, ![a0, a1, a2] τ * ‖meanChar (shapeOf z τ) x‖ ^ 2 ≤
      a0 * dir z.1 x ^ 2 + a1 * dir z.2 x ^ 2 + a2 := by
  rw [Fin.sum_univ_three]
  have e0 : (![a0, a1, a2] : Fin 3 → ℝ) 0 = a0 := rfl
  have e1 : (![a0, a1, a2] : Fin 3 → ℝ) 1 = a1 := rfl
  have e2 : (![a0, a1, a2] : Fin 3 → ℝ) 2 = a2 := rfl
  rw [e0, e1, e2, shapeOf_zero, shapeOf_one, norm_meanChar_span hz0, norm_meanChar_span hz1]
  have := mul_le_mul_of_nonneg_left (norm_sq_le_one (shapeOf z 2) x) h1
  linarith

theorem mean_sqZ (w : Env.Weights) (hw : w.Ok) (x : Fq) :
    𝔼 v : Fq, ∑ τ, aw w τ * ‖meanChar (shapeOf (lZ0 v, lZ1 v) τ) x‖ ^ 2 ≤ Env.sqZ w x := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hw
  have c0 : 0 ≤ 1 - w.th := by linarith
  have c1 : 0 ≤ w.th * (1 - w.th3) := mul_nonneg h1.le (by linarith)
  have c2 : 0 ≤ w.th * w.th3 := mul_nonneg h1.le h3.le
  calc _ ≤ 𝔼 v : Fq, ((1 - w.th) * dir (lZ0 v) x ^ 2 + w.th * (1 - w.th3) * dir (lZ1 v) x ^ 2 + w.th * w.th3) :=
        expect_le_expect fun v _ => sq_point _ _ _ c2 (lZ0 v, lZ1 v) (lZ0_le v) (lZ1_le v) x
    _ = (1 - w.th) * 𝔼 v : Fq, dir (lZ0 v) x ^ 2 + w.th * (1 - w.th3) * 𝔼 v : Fq, dir (lZ1 v) x ^ 2 +
        w.th * w.th3 := by
        rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, Fintype.expect_const]
    _ ≤ _ := by
        unfold Env.sqZ
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mean_dirZ0_sq x) c0)
          (mul_le_mul_of_nonneg_left (mean_dirZ1_sq x) c1)) le_rfl

theorem mean_sqR (w : Env.Weights) (hw : w.Ok) (x : Fq) :
    𝔼 v : Fq, ∑ τ, a'w w τ * ‖meanChar (shapeOf (lR0 v, lR1 v) τ) x‖ ^ 2 ≤ Env.sqR w x := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4, -⟩ := hw
  have c0 : 0 ≤ 1 - w.th' := by linarith
  have c1 : 0 ≤ w.th' * (1 - w.th3') := mul_nonneg h1.le (by linarith)
  have c2 : 0 ≤ w.th' * w.th3' := mul_nonneg h1.le h3.le
  calc _ ≤ 𝔼 v : Fq, ((1 - w.th') * dir (lR0 v) x ^ 2 + w.th' * (1 - w.th3') * dir (lR1 v) x ^ 2 + w.th' * w.th3') :=
        expect_le_expect fun v _ => sq_point _ _ _ c2 (lR0 v, lR1 v) (lR0_le v) (lR1_le v) x
    _ = (1 - w.th') * 𝔼 v : Fq, dir (lR0 v) x ^ 2 + w.th' * (1 - w.th3') * 𝔼 v : Fq, dir (lR1 v) x ^ 2 +
        w.th' * w.th3' := by
        rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, Fintype.expect_const]
    _ ≤ _ := by
        unfold Env.sqR
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mean_dirR0_sq x) c0)
          (mul_le_mul_of_nonneg_left (mean_dirR1_sq x) c1)) le_rfl

end Nunatak.Band
