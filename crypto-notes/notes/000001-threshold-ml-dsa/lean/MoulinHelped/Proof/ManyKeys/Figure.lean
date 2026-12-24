import MoulinMajority.Proof.MixTop
import MoulinHelped.Model.Bytes.ManyKeys
import MoulinHelped.Proof.ManyKeys.Num
open MoulinMajority
noncomputable section
namespace MoulinHelped.ManyKeys
open Classical Finset Shared.Games Moulin.Proof MoulinHelped
open MoulinHelped.Byte (near_final pair_small)
set_option exponentiation.threshold 6000

theorem x_small {q d n : ℝ} (q0 : 0 ≤ q) (hq : q ≤ 2 ^ 180) (hd : d ≤ 2 ^ 32) (n0 : 0 ≤ n) (hn : n ≤ 2 ^ 121) :
    max 0 (2 * √(2 * d * q * (2 / 2 ^ 256))) + 3 * max 0 (2 * √(2 * d * q * (n / 2 ^ 512))) ≤ 1 / 2 ^ 19 := by
  have a1 : 2 * d * q * (2 / 2 ^ 256) ≤ (1 / 2 ^ 21) ^ 2 :=
    calc _ ≤ 2 * 2 ^ 32 * 2 ^ 180 * (2 / 2 ^ 256 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have a2 : 2 * d * q * (n / 2 ^ 512) ≤ (1 / 2 ^ 85) ^ 2 :=
    calc _ ≤ 2 * 2 ^ 32 * 2 ^ 180 * (2 ^ 121 / 2 ^ 512 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have s1 := (Real.sqrt_le_sqrt a1).trans_eq (Real.sqrt_sq (by norm_num))
  have s2 := (Real.sqrt_le_sqrt a2).trans_eq (Real.sqrt_sq (by norm_num))
  have p1 := Real.sqrt_nonneg (2 * d * q * (2 / 2 ^ 256))
  have p2 := Real.sqrt_nonneg (2 * d * q * (n / 2 ^ 512))
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  have : (2 : ℝ) * (1 / 2 ^ 21) + 3 * (2 * (1 / 2 ^ 85)) ≤ 1 / 2 ^ 19 := by norm_num
  linarith
theorem e_small {c n p : ℝ} (hc : c ≤ 2 ^ 182) (n0 : 0 ≤ n) (hn : n ≤ 2 ^ 121) (hp : p ≤ 1 / 2 ^ 100) :
    max 0 (c * (2 / 2 ^ 256)) + 3 * max 0 (c * (n / 2 ^ 512)) + max 0 p + 3 * n / 2 ^ 256 + 3 * n ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 72 := by
  have t1 : c * (2 / 2 ^ 256) ≤ 2 ^ 182 * (2 / 2 ^ 256) := by gcongr
  have t2 : c * (n / 2 ^ 512) ≤ 2 ^ 182 * (2 ^ 121 / 2 ^ 512) := by gcongr
  have t3 : 3 * n / 2 ^ 256 ≤ 3 * 2 ^ 121 / 2 ^ 256 := by gcongr
  have t4 : 3 * n ^ 2 / 2 ^ 512 ≤ 3 * (2 ^ 121) ^ 2 / 2 ^ 512 := by gcongr
  have num : (2 : ℝ) ^ 182 * (2 / 2 ^ 256) + 3 * (2 ^ 182 * (2 ^ 121 / 2 ^ 512)) + 1 / 2 ^ 100 +
      3 * 2 ^ 121 / 2 ^ 256 + 3 * (2 ^ 121) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 72 := by norm_num
  have m1 := max_le (show (0 : ℝ) ≤ 2 ^ 182 * (2 / 2 ^ 256) by positivity) t1
  have m2 := max_le (show (0 : ℝ) ≤ 2 ^ 182 * (2 ^ 121 / 2 ^ 512) by positivity) t2
  have m3 := max_le (show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity) hp
  linarith
theorem figure_of (rb : Bound') : Concrete' := by
  intro G k M hk
  have c0 : (0 : ℝ) ≤ calls M := Nat.cast_nonneg _
  have num : (1 : ℝ) / 2 ^ 89 + 1 / 2 ^ 100 + 1 / 2 ^ 72 ≤ 1 / 2 ^ 70 := by norm_num
  have two : (2 : ℝ) * 2 ^ 180 + 2 ^ 121 ≤ 2 ^ 182 := by norm_num
  refine ⟨fun A n d h hA hn hd hh hnb hR hB hN hS hM b Y Z hZ hY => ?_, fun A hA hnb hR hB hN hS hM b Y Z hZ hY => ?_⟩
  · have C := (rb G k 4096 hk (by norm_num) (by norm_num)).1 A.shadow (Mix.mixed n d h) M
      (Mix.claim _ _ _ _ _ A n d h hA) hS
    simp only at C
    have bq := bound_mixed (k := k) (d := d) A.shadow hn hh hnb hR hB hN hM hY
    have hc := calls_le hM
    have hh' : (h : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hh
    have es := e_small (c := calls M + 2 * h) (by linarith) c0 hc (price_small (Q := n) (D := d) (H := h) (N := calls M)
      (Nat.cast_nonneg _) (by exact_mod_cast hn) (Nat.cast_nonneg _) (by exact_mod_cast hd) (Nat.cast_nonneg _) hh' c0 (hc.trans (by norm_num)))
    have hx := x_small (q := n) (d := d) (Nat.cast_nonneg _) (by exact_mod_cast hn) (by exact_mod_cast hd) c0 hc
    obtain ⟨C1, C2⟩ := C
    unfold Close' at C1 C2
    have es' : max 0 ((Mix.mixed n d h).hideE 2 (calls M) (2 / 2 ^ 256)) +
        3 * max 0 ((Mix.mixed n d h).hideE 2 (calls M) ((calls M : ℝ) / 2 ^ 512)) +
        max 0 ((Mix.mixed n d h).collide 2 (calls M) (1 / 2 ^ 512)) + 3 * (calls M : ℝ) / 2 ^ 256 +
        3 * (calls M : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 72 := by
      simp only [Mix.mixed, Common.Gains.quantum, Nat.cast_ofNat, show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num]; exact es
    have hx' : max 0 ((Mix.mixed n d h).hideX 2 (calls M) (2 / 2 ^ 256)) +
        3 * max 0 ((Mix.mixed n d h).hideX 2 (calls M) ((calls M : ℝ) / 2 ^ 512)) ≤ 1 / 2 ^ 19 := by
      simp only [Mix.mixed, Common.Gains.quantum, Nat.cast_ofNat]; exact hx
    cases b
    · refine near_final C2 (Byte.chance_nonneg _ _) hx' ?_ hZ
      refine (add_le_add (add_le_add bq (u_collide_mixed hn hd hh hM)) es').trans ?_
      linarith
    · refine near_final C1 (Byte.chance_nonneg _ _) hx' ?_ hZ
      refine (add_le_add bq es').trans ?_
      linarith [show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity]
  · have C := (rb G k 4096 hk (by norm_num) (by norm_num)).2.1 A (2 ^ 180) M hA hS
    simp only at C
    have bc := bound_counted (k := k) A (n := 2 ^ 180) le_rfl hnb hR hB hN hM hY
    have hc := calls_le hM
    have hx : (2 : ℝ) * 2 ^ 180 + calls M ≤ 2 ^ 182 := by linarith
    have small : (1 : ℝ) / 2 ^ 140 ≤ 1 / 2 ^ 100 := by norm_num
    have es := e_small hx c0 hc ((pair_small (by positivity) hx).trans small)
    obtain ⟨C1, C2⟩ := C
    unfold Close' at C1 C2
    have es' : max 0 ((Common.Gains.counted (2 ^ 180)).hideE 2 (calls M) (2 / 2 ^ 256)) +
        3 * max 0 ((Common.Gains.counted (2 ^ 180)).hideE 2 (calls M) ((calls M : ℝ) / 2 ^ 512)) +
        max 0 ((Common.Gains.counted (2 ^ 180)).collide 2 (calls M) (1 / 2 ^ 512)) + 3 * (calls M : ℝ) / 2 ^ 256 +
        3 * (calls M : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 72 := by
      simp only [Common.Gains.counted, Nat.cast_ofNat, Nat.cast_pow]; exact es
    have hx' : max 0 ((Common.Gains.counted (2 ^ 180)).hideX 2 (calls M) (2 / 2 ^ 256)) +
        3 * max 0 ((Common.Gains.counted (2 ^ 180)).hideX 2 (calls M) ((calls M : ℝ) / 2 ^ 512)) ≤ 0 := by
      simp only [Common.Gains.counted, max_self, mul_zero, add_zero, le_refl]
    cases b
    · refine near_final C2 (Byte.chance_nonneg _ _) hx' ?_ hZ
      refine (add_le_add (add_le_add bc ((uc_counted hM).trans small)) es').trans ?_
      linarith
    · refine near_final C1 (Byte.chance_nonneg _ _) hx' ?_ hZ
      refine (add_le_add bc es').trans ?_
      linarith [show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity]
end MoulinHelped.ManyKeys
