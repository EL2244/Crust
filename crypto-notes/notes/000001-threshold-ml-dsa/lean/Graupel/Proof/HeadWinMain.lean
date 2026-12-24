import Graupel.Proof.HeadWinSums
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Win
open Finset Real Mldsa.LawG.VG
open Graupel.Proof.Plan (Windows)

def Covers (l : ℕ) (a : ℤ) (O : ℕ → ℤ) : Prop := ∀ f : ℤ → ℝ,
  ∑ i, (if signingPlan.accepts l i = true then f (signingPlan.arg l i) else 0) = ∑ j ∈ range 2688, f (a + O j)
def share : ℝ := 1 / 2 ^ signingPlan.maskBits
theorem share_pos : 0 < share := one_div_pos.2 (pow_pos two_pos _)

variable {l : ℕ} {a b : ℤ} {O : ℕ → ℤ}
theorem acc_run (R : Covers l a O) (s : ℤ) : TestPlan.acceptedSum signingPlan noiseChance (TestPlan.uniformWeight _) l s = share * got (a - s) O 2688 := by
  rw [got, mul_sum]
  exact (R fun x => share * noiseChance (x - s)).trans (sum_congr rfl fun j _ => by rw [add_sub_right_comm])
theorem start_run (R : Covers l a O) : TestPlan.acceptedMass signingPlan noiseChance l = share * got a O 2688 := by
  rw [TestPlan.acceptedMass, acc_run R, sub_zero]
theorem cut_run (R : Covers l a O) (s k : ℤ) (g : ℤ → ℝ) :
    ∑ i, (if signingPlan.accepts l i = true ∧ k ≤ signingPlan.arg l i - s then g (signingPlan.arg l i - s) else 0) =
      ∑ j ∈ range 2688, if k ≤ a - s + O j then g (a - s + O j) else 0 := by
  simp only [ite_and]
  exact (R fun x => if k ≤ x - s then g (x - s) else 0).trans (sum_congr rfl fun j _ => by rw [add_sub_right_comm])
theorem ref_run (R : Covers l a O) (s k : ℤ) : refSum signingPlan (1 / natScale) l s k =
    ∑ j ∈ range 2688, if k ≤ a - s + O j then share * exp (-(((a - s + O j : ℤ) : ℝ) / natScale)) else 0 := by
  rw [← cut_run R s k fun x => share * exp (-((x : ℝ) / natScale))]
  simp only [refSum, Int.cast_sub, one_div_mul_eq_div, share]
theorem ref_start (R : Covers l a O) (E : Even O 2688) (h : 36137856928 ≤ a) :
    refSum signingPlan (1 / natScale) l 0 signingPlan.low = share * weight a O 2688 := by
  rw [ref_run R, weight, mul_sum, sub_zero]
  refine sum_congr rfl fun j hj => if_pos ?_
  have r := E.range (mem_range.1 hj)
  show ((36052479040 : ℕ) : ℤ) ≤ _
  omega

theorem tail_run (z : ∀ j < 2688, |4096 * O j - j * P4| ≤ 16384) (z0 : O 0 = 0) (h : -28691563072 ≤ b)
    (h' : b ≤ 47506772152) : ∃ (c : ℤ) (P : ℕ → ℤ) (n : ℕ), Even P n ∧ 2319 ≤ n ∧ 2771423214 ≤ c ∧ c ≤ 47506772152 ∧
      ∀ g : ℤ → ℝ, ∑ j ∈ range 2688, (if 2771423214 ≤ b + O j then g (b + O j) else 0) = ∑ j ∈ range n, g (c + P j) := by
  simp only [tt_int, abs_le] at z
  have w : 2771423214 ≤ b + O 369 := by have := z 369 (by norm_num); omega
  have ex : ∃ j, 2771423214 ≤ b + O j := ⟨369, w⟩
  have le := Nat.find_min' ex w
  have top := Nat.find_spec ex
  have less := fun j => Nat.find_min ex (m := j)
  generalize Nat.find ex = k at le top less
  have zk := z k (by omega)
  refine ⟨b + O k, fun j => O (k + j) - O k, 2688 - k, ⟨by omega, by simp, fun j hj => ?_⟩, by omega, top, ?_, fun g => ?_⟩
  · have := z (k + j) (by omega)
    rw [tt_int, abs_le]; push_cast at this; omega
  · rcases k with _ | k
    · omega
    · have := less k (by omega)
      have := z k (by omega)
      push_cast at zk; omega
  · rw [show range 2688 = range (k + (2688 - k)) by congr 1; omega, sum_range_add,
      sum_eq_zero fun j hj => if_neg (less j (mem_range.1 hj)), zero_add]
    refine sum_congr rfl fun j hj => ?_
    have := z (k + j) (by have := mem_range.1 hj; omega)
    rw [if_pos (by push_cast at this; rcases j with _ | j <;> [exact top; (push_cast at this; omega)]), add_add_sub_cancel]

theorem kept_run (T : Tails) (N : Near) (S : Smooth) (A : Curve) (R : Covers l a O)
    (z : ∀ j < 2688, |4096 * O j - j * P4| ≤ 16384) (z0 : O 0 = 0) (h : 36137856928 ≤ a) (h' : a ≤ 47506772152)
    {s : ℤ} (lo : 0 ≤ s) (hi : s ≤ 64829420000) :
    scale * (1 - 34 / 10 ^ 12) * refSum signingPlan (1 / natScale) l s signingPlan.floor ≤
      keptSum signingPlan noiseChance (TestPlan.uniformWeight _) l s signingPlan.floor := by
  obtain ⟨c, P, n, E, hn, c1, c2, e⟩ := tail_run (b := a - s) z z0 (by omega) (by omega)
  have e1 : refSum signingPlan (1 / natScale) l s signingPlan.floor = share * weight c P n := by
    rw [ref_run R, weight, mul_sum]
    exact e fun x => share * exp (-((x : ℝ) / natScale))
  have e2 : keptSum signingPlan noiseChance (TestPlan.uniformWeight _) l s signingPlan.floor = share * got c P n := by
    rw [got, mul_sum]
    exact (cut_run R s _ fun x => share * noiseChance x).trans (e fun x => share * noiseChance x)
  have g := mul_le_mul_of_nonneg_left (got_lower T N S A E hn c1 c2) share_pos.le
  have p := mul_nonneg share_pos.le (main_nonneg (b := c) (O := P) (n := n) T)
  rw [e1, e2, scale]
  unfold main at g p
  linarith
end Graupel.Proof.Head.Win

namespace Graupel.Proof.Head
open Graupel.Proof.Head.Win Real Mldsa.LawG.VG
open Graupel.Proof.Plan (Windows)
theorem windows_of : Tails → Near → Smooth → Run → Curve → Steady → Windows noiseChance scale := by
  intro T N S R A H
  have even {O : ℕ → ℤ} (z0 : O 0 = 0) (z : ∀ j < 2688, |4096 * O j - j * P4| ≤ 16384) : Head.Win.Even O 2688 :=
    ⟨le_rfl, z0, fun j hj => (z j hj).trans (by norm_num)⟩
  refine ⟨scale_ok T, fun l hl s lo hi => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl s lo hi => ?_,
    fun l hl s lo hi => ?_⟩ <;> obtain ⟨a, O, h, h', z0, z, C⟩ := R l hl <;> have E := even z0 z
  · rw [entry5, le_div_iff₀ nat_pos] at lo
    rw [entry6, div_le_div_iff_of_pos_right nat_pos] at hi
    have lo' : ((-64829419588 : ℤ) : ℝ) ≤ s := by push_cast; linarith [nat_hi]
    have g := mul_le_mul_of_nonneg_left
      (got_shift T N S A H E (by norm_num) h h' (Int.cast_le.1 lo') (by exact_mod_cast hi)) share_pos.le
    rw [← abs_of_pos share_pos, ← abs_mul, abs_of_pos share_pos] at g
    rw [entry3, entry4, acc_run C, start_run C]
    rw [mul_left_comm (exp _) share, ← mul_sub, mul_left_comm _ share]
    exact g
  · have g := mul_le_mul_of_nonneg_left (got_lower T N S A E (by norm_num) (b := a) (by omega) h') share_pos.le
    have p := mul_nonneg share_pos.le (main_nonneg (b := a) (O := O) (n := 2688) T)
    rw [entry8, start_run C, ref_start C E h, scale]
    unfold main at g p
    linarith
  · have g := mul_le_mul_of_nonneg_left (got_upper T N S A E (by norm_num) (b := a) (by omega) h') share_pos.le
    have p := mul_nonneg share_pos.le (main_nonneg (b := a) (O := O) (n := 2688) T)
    rw [entry9, start_run C, ref_start C E h, scale]
    unfold main at g p
    linarith
  · rw [entry11] at hi
    rw [entry10]
    exact kept_run T N S A C z z0 h h' lo (by exact_mod_cast hi)
  · rw [entry11] at hi
    have hi' : s ≤ 64829420000 := by exact_mod_cast hi
    have g := mul_le_mul_of_nonneg_left (got_upper T N S A E (by norm_num) (b := a - s) (by omega) (by omega)) share_pos.le
    have p := mul_nonneg share_pos.le (main_nonneg (b := a - s) (O := O) (n := 2688) T)
    rw [main_shift] at g p
    rw [entry12, acc_run C, ref_start C E h, scale]
    unfold main at g p
    linarith
end Graupel.Proof.Head
