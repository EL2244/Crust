import Refine.GraupelKeygen.Proof.Program.Meaning
import Refine.GraupelKeygen.Proof.Program.Matrices
import Refine.GraupelKeygen.Proof.Program.SizesRoots
/-! # The secrets are small integers -/
noncomputable section
namespace Refine.GraupelKeygen.Program
open _root_.Moulin Refine.MoulinUnaided Finset
namespace Sizes
variable (x y : ℕ → Val) (τ : ℕ → Fp) {b k r n t A B : ℕ}

theorem ntt_at (hn : n < 256) :
    ntt x (256 * b + n) τ = ∑ u ∈ range 256, psi ^ ((2 * n + 1) * u) * x (256 * b + u) τ := by
  rw [ntt, show (256 * b + n) % 256 = n by omega, show (256 * b + n) / 256 = b by omega, Finset.sum_apply]; rfl
theorem intt_at (ht : t < 256) : intt x (256 * b + t) τ =
    ∑ n ∈ range 256, ((256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * n + 1) * t)) * x (256 * b + n) τ := by
  rw [intt, show (256 * b + t) % 256 = t by omega, show (256 * b + t) / 256 = b by omega, Finset.sum_apply]; rfl
theorem small_at (hn : n < 256) :
    smallPoints x (256 * k + n) τ = ∑ j ∈ range 60, entry toPoints k j * ntt x (256 * j + n) τ := by
  rw [smallPoints, show (256 * k + n) % 256 = n by omega, show (256 * k + n) / 256 = k by omega, Finset.sum_apply]; rfl
theorem main_at (hr : r < 4) (hn : n < 256) : mainPoints x (1024 * k + 256 * r + n) τ =
    ∑ j ∈ range 60, entry toPoints k j * ∑ a ∈ range 4, entry toParts r a * ntt x (256 * (60 * a + j) + n) τ := by
  rw [mainPoints, show (1024 * k + 256 * r + n) % 256 = n by omega, show (1024 * k + 256 * r + n) / 1024 = k by omega,
    show (1024 * k + 256 * r + n) / 256 % 4 = r by omega, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact congrArg _ (sum_congr rfl fun a _ => by rw [show 15360 * a + 256 * j + n = 256 * (60 * a + j) + n by ring]; rfl)
variable {x y τ}
/-- One product of runs through the transform. -/
theorem runs {j l : ℕ} (hx : ∀ u < 256, Small A (x (256 * j + u) τ)) (hy : ∀ u < 256, Small B (y (256 * l + u) τ)) (t : ℕ) :
    Small (256 * (A * B)) (∑ n ∈ range 256, ((256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * n + 1) * t)) *
      (ntt x (256 * j + n) τ * ntt y (256 * l + n) τ)) := by
  rw [sum_congr rfl fun n hn => by rw [ntt_at x τ (mem_range.1 hn), ntt_at y τ (mem_range.1 hn)]]
  simpa only [one_mul] using conv hx hy t 1
theorem small_product (h : Multiplies) (hx : ∀ i < 15360, Small 1 (x i τ)) (hy : ∀ i < 15360, Small 1 (y i τ)) {i : ℕ}
    (hi : i < 15360) : Small (209 * 256) (fromSmall (fun n => smallPoints x n * smallPoints y n) i τ) := by
  obtain ⟨J, t, hJ, ht, rfl⟩ : ∃ J t, J < 60 ∧ t < 256 ∧ i = 256 * J + t := ⟨i / 256, i % 256, by omega, by omega, by omega⟩
  have e (n : ℕ) (hn : n < 256) : (∑ k ∈ range 119, entry fromPoints ((256 * J + n) / 256) k •
      (smallPoints x (256 * k + (256 * J + n) % 256) * smallPoints y (256 * k + (256 * J + n) % 256))) τ =
      ∑ j ∈ range 60, ∑ l ∈ range 60, (units J j l : Fp) * (ntt x (256 * j + n) τ * ntt y (256 * l + n) τ) := by
    rw [show (256 * J + n) % 256 = n by omega, show (256 * J + n) / 256 = J by omega, Finset.sum_apply,
      ← bilinear fun j hj l hl => points h hJ hj hl]
    exact sum_congr rfl fun k _ => by rw [Pi.smul_apply, Pi.mul_apply, small_at x τ hn, small_at y τ hn, smul_eq_mul]
  rw [fromSmall, intt_at _ τ ht, sum_congr rfl fun n hn => by rw [e n (mem_range.1 hn)], swap]
  exact small_form (units_count J hJ) fun j hj l hl =>
    runs (fun u hu => hx _ (by omega)) (fun u hu => hy _ (by omega)) t
theorem main_square (h : Multiplies) (hx : ∀ i < 61440, Small 1 (x i τ)) {i : ℕ} (hi : i < 61440) :
    Small (209 * (7 * 256)) (fromMain (fun n => mainPoints x n * mainPoints x n) i τ) := by
  obtain ⟨c, J, t, hc, hJ, ht, rfl⟩ : ∃ c J t, c < 4 ∧ J < 60 ∧ t < 256 ∧ i = 256 * (60 * c + J) + t :=
    ⟨i / 15360, i / 256 % 60, i % 256, by omega, by omega, by omega, by omega⟩
  have e (n : ℕ) (hn : n < 256) : (∑ r ∈ range 4, entry fromParts ((256 * (60 * c + J) + n) / 15360) r •
      ∑ k ∈ range 119, entry fromPoints ((256 * (60 * c + J) + n) / 256 % 60) k •
        (mainPoints x (1024 * k + 256 * r + (256 * (60 * c + J) + n) % 256) *
          mainPoints x (1024 * k + 256 * r + (256 * (60 * c + J) + n) % 256))) τ =
      ∑ j ∈ range 60, ∑ l ∈ range 60, (units J j l : Fp) * ∑ a ∈ range 4, ∑ b ∈ range 4, (coord 5 2 c (2 ^ a + 2 ^ b) : Fp) *
        (ntt x (256 * (60 * a + j) + n) τ * ntt x (256 * (60 * b + l) + n) τ) := by
    rw [show (256 * (60 * c + J) + n) % 256 = n by omega, show (256 * (60 * c + J) + n) / 15360 = c by omega,
      show (256 * (60 * c + J) + n) / 256 % 60 = J by omega, Finset.sum_apply]
    simp only [← bilinear fun a ha b hb => parts h.1 hc ha hb]
    rw [← swap]
    refine sum_congr rfl fun r hr => ?_
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← bilinear fun j hj l hl => points h hJ hj hl]
    exact congrArg _ (sum_congr rfl fun k _ => by rw [Pi.smul_apply, Pi.mul_apply, main_at x τ (mem_range.1 hr) hn, smul_eq_mul])
  rw [fromMain, intt_at _ τ ht, sum_congr rfl fun n hn => by rw [e n (mem_range.1 hn)], swap]
  refine small_form (units_count J hJ) fun j hj l hl => ?_
  rw [swap]
  exact small_form (parts_count c hc) fun a ha b hb => runs (fun u hu => hx _ (by omega)) (fun u hu => hx _ (by omega)) t
theorem mirrored (hx : ∀ i < 2816, Small 4 (x i τ)) (hk : k < 128) :
    Small (2 ^ 20) (intt (fun n => ∑ b ∈ range 11, (if b < 5 then 1 else 36 : Fp) •
      (ntt x (256 * b + n) * ntt x (256 * b + (255 - n)))) k τ) := by
  have at' := intt_at (fun n => ∑ b ∈ range 11, (if b < 5 then 1 else 36 : Fp) •
    (ntt x (256 * b + n) * ntt x (256 * b + (255 - n)))) τ (b := 0) (t := k) (by omega)
  simp only [mul_zero, zero_add] at at'
  have turn (n v : ℕ) (hn : n < 256) : psi ^ ((2 * (255 - n) + 1) * v) = psi ^ ((2 * n + 1) * (511 * v)) := by
    have e : (2 * n + 1) * 511 = 512 * (2 * n) + (2 * (255 - n) + 1) := by omega
    have e' : (2 * n + 1) * (511 * v) = 512 * (2 * n * v) + (2 * (255 - n) + 1) * v := by rw [← mul_assoc, e]; ring
    rw [e', pow_add psi (512 * _), pow_mul psi 512, psi_full, one_pow, one_mul]
  have e (n : ℕ) (hn : n ∈ range 256) : ((256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * n + 1) * k)) * (∑ b ∈ range 11, (if b < 5 then 1 else 36 : Fp) •
      (ntt x (256 * b + n) * ntt x (256 * b + (255 - n)))) τ =
      ∑ b ∈ range 11, (if b < 5 then 1 else 36 : Fp) * (((256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * n + 1) * k)) *
        ((∑ u ∈ range 256, psi ^ ((2 * n + 1) * u) * x (256 * b + u) τ) *
          ∑ v ∈ range 256, psi ^ ((2 * n + 1) * (511 * v)) * x (256 * b + v) τ)) := by
    have hn := mem_range.1 hn
    rw [Finset.sum_apply, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ntt_at x τ hn, ntt_at x τ (show 255 - n < 256 by omega), mul_left_comm]
    simp only [turn n _ hn]
  rw [at', sum_congr rfl e, sum_comm]
  refine (small_sum (C := fun b => (if b < 5 then 1 else 36) * (256 * (4 * 4))) _ fun b hb => ?_).mono (by decide +kernel)
  have hb := mem_range.1 hb
  rw [← mul_sum]
  refine Small.mul ?_ (conv (fun u hu => hx _ (by omega)) (fun u hu => hx _ (by omega)) k 511)
  split_ifs
  exacts [⟨1, by norm_num, by norm_num⟩, ⟨36, by norm_num, by norm_num⟩]
end Sizes
open Sizes

theorem sizes : Sizes := fun τ V T => by
  obtain ⟨-, -, -, hter, sign, square, lock, corr, -⟩ := means τ V T
  have one (k : ℕ) (hk : k < 61440 ∨ 122880 ≤ k ∧ k < 143040) : Small 1 (secret V k τ) := small_of (hter k hk)
  have sk1 (i : ℕ) (hi : i < 61440) : Small 1 (sk V 3 i τ) := by
    have := one i (.inl hi); rwa [secret, if_pos hi] at this
  have ok1 (i : ℕ) (hi : i < 15360) : Small 1 (okey V i τ) := by
    have := one (122880 + i) (by omega)
    rwa [secret, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left] at this
  have g1 (i : ℕ) (hi : i < 4800) : Small 1 (lockKey V i τ) := by
    have := one (138240 + i) (by omega)
    rwa [secret, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left] at this
  have s4 (i : ℕ) (hi : i < 2816) : Small 4 (signing V i τ) := small_of (sign i hi)
  have a20 (k : ℕ) (hk : k < 128) : Small (2 ^ 20) (gram V k τ) := corr k hk ▸ mirrored s4 hk
  have all (k : ℕ) (hk : k < 222784) : Small (2 ^ 20) (secret V k τ) := by
    rw [secret]
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact (sk1 k h1).mono (by norm_num)
    · rw [square _ (by omega)]; exact (main_square multiplies sk1 (by omega)).mono (by norm_num)
    · exact (ok1 _ (by omega)).mono (by norm_num)
    · exact (g1 _ (by omega)).mono (by norm_num)
    · rw [lock _ (by omega) _ (by omega)]
      refine (small_product multiplies (fun i hi => ?_) ok1 (by omega)).mono (by norm_num)
      rw [spread]
      split_ifs
      exacts [g1 _ (by omega), small_zero 1]
    · exact (s4 _ (by omega)).mono (by norm_num)
    · exact a20 _ (by omega)
  refine ⟨(sum_le_card_nsmul _ _ (2 ^ 20) fun k hk => by exact_mod_cast (all k (mem_range.1 hk)).abs).trans ?_,
    fun k hk => by exact_mod_cast (a20 k hk).abs⟩
  rw [card_range]; norm_num
end Refine.GraupelKeygen.Program
