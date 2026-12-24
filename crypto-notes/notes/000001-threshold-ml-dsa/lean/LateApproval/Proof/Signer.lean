import LateApproval.Proof.Ball
import LateApproval.Proof.Figures
import MoulinTables.Proof.Balls
import MoulinTables.Proof.Spread

/-! # From the signer with rules to the bound -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical MoulinTables
open MoulinCores (Chal bits smoothFactor Good)
open MoulinCores.Join

theorem stages_ok (r : Row) (N : Counts) : ∀ s ∈ stages r N, s.Ok := by
  have := bits_pos 340; have := bits_pos r.farBits; have := one_le_smoothFactor; have := bits_pos 500; have := rest_pos r
  simp only [stages, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨one_pos, one_pos, le_rfl, by positivity⟩, ⟨Real.exp_pos _, by norm_num, by norm_num, by positivity⟩,
    ⟨by positivity, one_pos, le_rfl, by positivity⟩, by positivity, one_pos, le_rfl, le_rfl⟩
theorem unspread : ((ideal Stock.key).toOuterMeasure {k | ¬ Spread k.1.2}).toReal ≤ bits 300 := by
  refine ENNReal.toReal_le_of_le_ofReal (bits_pos _).le ?_
  rw [← mean_ind]
  simp only [ideal, mean_bind', mean_pure', mean_const, mean_unif_prod]
  rw [mean_ind]; exact mostSpread

set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 600 in
theorem stepSigner : StepSigner := by
  intro S X excused r Q h m B hQ N key fresh step step' fix fit close c1 c2
  have s1 : 1 ≤ smoothFactor ^ Q := one_le_pow₀ one_le_smoothFactor
  have s2 : smoothFactor ^ Q ≤ 2 := smoothFactor_pow_le_two (hQ.trans (by norm_num))
  have none : KeyOnly.spoilt S (fun _ => True) = 0 := by simp [KeyOnly.spoilt]
  have u := (no_test_on_attempts S _ _ B fresh).2 excused
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have adv : 0 ≤ World.rom.nma65 true (toNmaStrict (caps m) X B) := ENNReal.toReal_nonneg
  have b512 := bits_pos 512; have b500 := bits_pos 500; have b340 := bits_pos 340; have b160 := bits_pos r.farBits; have b300 := bits_pos 300
  have b491 := bits_pos 491
  have up (x y : ℝ) (n : ℕ) (e : y = x + n) : bits y = bits x / 2 ^ n := e ▸ bits_add x n
  set n : ℝ := h + 2 ^ 22 * (m + 1) with hn
  have n0 : 2 ^ 22 * ((m : ℝ) + 1) ≤ n := by linarith
  have k1 : (Gains.counted (h + 544 * m)).collide 1 (32 * m * (272 * (16 + 272 + 3)) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 ≤ n ^ 2 * bits 512 := by
    rw [bits_ofNat, hn]
    simp only [Gains.counted]; push_cast
    have : (0 : ℝ) < 1 / 2 ^ 512 := by positivity
    generalize (1 : ℝ) / 2 ^ 512 = u at *
    rw [← add_one_mul]
    gcongr
    nlinarith [mul_nonneg hm hh]
  have fresh' (w : ℕ) (z : ℝ) (hw : (h : ℝ) + 544 * m + w ≤ z) :
      (Gains.counted (h + 544 * m)).freshE 1 w (512 * m + 16) (bits 500) ≤ z * (m + 1) * bits 491 := by
    simp only [Gains.counted]; push_cast
    have : (0 : ℝ) ≤ w := Nat.cast_nonneg _
    calc _ ≤ z * (512 * (m + 1)) * bits 500 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)) b500.le
      _ = _ := by rw [up 491 500 9 (by norm_num)]; ring
  have k0 (w : ℕ) : 0 ≤ (Gains.counted (h + 544 * m)).freshE 1 w (512 * m + 16) (bits 500) := by simp only [Gains.counted]; positivity
  let y : ℝ := World.rom.nma65 true (toNmaStrict (caps m) X B) + (n ^ 2 * bits 512 + n * (m + 1) * bits 491 + bits 300)
  have ypos : 0 < y := by simp only [y]; positivity
  have near := releasedBall S (caps m) X excused Stock.key (fun k ball => GoodKey k → GoodBall k.2 ball) (fun k => Spread k.1.2)
    (⟨smoothFactor ^ Q, 1, 0⟩ :: stages r N) (bits 300) y B (.counted (h + 544 * m)) (32 * m) 272
    (List.forall_mem_cons.2 ⟨⟨zero_lt_one.trans_le s1, one_pos, le_rfl, le_rfl⟩, stages_ok _ _⟩) key close b300.le
    (fun k => by
      by_cases g : GoodKey k
      · simpa only [g, true_imp_iff] using mostBalls k.2 g.2.2.1 g.2.2.2.1 g.2.2.2.2
      · simp [g])
    b500.le step step' fix fit (fun _ => c2) ((Hop.meets _ _ _ _ _).1 _ _ fun _ => c1) ypos (by
      have a := fresh' (((16 + 272 + 2) * 272 + 7) * (32 * m + 2)) n (by rw [hn]; push_cast; linarith)
      have b := k0 (((16 + 272 + 2) * 272 + 7) * (32 * m + 2))
      have c : 0 ≤ (Gains.counted (h + 544 * m)).collide 1 (32 * m * (272 * (16 + 272 + 3)) + 3) (1 / 2 ^ 512) := by
        simp only [Gains.counted]; push_cast
        exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) zero_le_two) (by positivity)
      have d := unspread
      have e : 0 ≤ ((ideal Stock.key).toOuterMeasure {k | ¬ Spread k.1.2}).toReal := ENNReal.toReal_nonneg
      have z : (Gains.counted (h + 544 * m)).freshX 1 (((16 + 272 + 2) * 272 + 7) * (32 * m + 2)) (512 * m + 16) (bits 500) = 0 := rfl
      have adv' : 0 ≤ World.rom.nma true Stock.key 55 (toNmaStrict (caps m) X B) := adv
      simp only [caps, z, add_zero] at adv' ⊢
      rw [Real.sq_sqrt (by positivity)]
      have : World.rom.nma65 true (toNmaStrict (caps m) X B) = World.rom.nma true Stock.key 55 (toNmaStrict ⟨512 * m + 16, 16, bits 500⟩ X B) := rfl
      simp only [y]
      linarith)
  rw [none, add_zero] at u
  generalize Pr (KeyOnly.strict S (caps m) excused B) = G at u near
  have E := Real.exp_pos (Q * r.loss)
  have k2 := fresh' (((16 + 2) * 272 + 7) * (32 * m + 2)) ((h : ℝ) + 2 ^ 18 * (m + 1)) (by push_cast; linarith)
  have k0' := k0 (((16 + 2) * 272 + 7) * (32 * m + 2))
  have r0 := rest_pos r
  have r1 : 1 ≤ 1 / (1 - most r) := by rw [le_div_iff₀ r0]; linarith [most_pos r]
  have k6 : bits 490 = 2 * bits 491 := by rw [up 490 491 1 (by norm_num)]; ring
  have clash : 2 ^ 12 * ((32 * m + 1 : ℕ) : ℝ) ^ 2 * bits 500 ≤ n * (m + 1) * bits 491 := by
    rw [up 491 500 9 (by norm_num), mul_div_assoc', mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ b491.le
    push_cast
    nlinarith [mul_nonneg hm hm, mul_le_mul_of_nonneg_right n0 (show (0 : ℝ) ≤ m + 1 by positivity)]
  set x := (World.rom.nma65 true (toNmaStrict (caps m) X B) + added h m) / (1 - most r) with hx
  have inner : 1 / (1 - most r) * (smoothFactor ^ Q * y) + 2 ^ 12 * ((32 * m + 1 : ℕ) : ℝ) ^ 2 * bits 500 ≤ smoothFactor ^ Q * x := by
    have e : x = 1 / (1 - most r) * (y + n * (m + 1) * bits 491) := by
      rw [hx, div_eq_mul_one_div, mul_comm]; simp only [added, y, k6, ← hn]; ring
    have z : 0 ≤ n * (m + 1) * bits 491 := by positivity
    have : n * (m + 1) * bits 491 ≤ smoothFactor ^ Q * (1 / (1 - most r) * (n * (m + 1) * bits 491)) :=
      (le_mul_of_one_le_left z r1).trans (le_mul_of_one_le_left (by positivity) s1)
    rw [e]; nlinarith
  have x0 : 0 ≤ x := div_nonneg (add_nonneg adv (added_pos h m).le) r0.le
  simp only [Near, stages, chain, Real.rpow_one, add_zero, one_mul, caps, N] at near
  have i0 : 0 ≤ 1 / (1 - most r) * (smoothFactor ^ Q * y) + 2 ^ 12 * ((32 * m + 1 : ℕ) : ℝ) ^ 2 * bits 500 := by positivity
  have pw := (Real.rpow_le_rpow i0 inner (show (0 : ℝ) ≤ 1 - 1 / 256 by norm_num)).trans (mul_rpow_le s1 x0 (by norm_num))
  have p0 := Real.rpow_nonneg i0 (1 - 1 / 256 : ℝ)
  generalize (1 / (1 - most r) * (smoothFactor ^ Q * y) + 2 ^ 12 * ((32 * m + 1 : ℕ) : ℝ) ^ 2 * bits 500) ^ (1 - 1 / 256 : ℝ) = w at pw p0 near
  have near := (Real.sqrt_le_sqrt_iff (by positivity)).1 (near.trans_eq (add_zero _))
  have k3 : 32 * (m : ℝ) * bits 512 ≤ ((h : ℝ) + 2 ^ 18 * (m + 1)) * (m + 1) * bits 491 := by
    rw [up 491 512 21 (by norm_num), mul_div_assoc', mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hm hh, mul_nonneg hm hm]) b491.le
  have k4 : 2 * (((32 * m + 1 : ℕ) : ℝ) * bits 340) ≤ (m + 1) * bits 333 := by
    have := bits_pos 333
    rw [up 333 340 7 (by norm_num)]; push_cast
    nlinarith [mul_nonneg hm this.le]
  have k5 : bits 299 = 2 * bits 300 := by rw [up 299 300 1 (by norm_num)]; ring
  have xp := Real.rpow_nonneg x0 (1 - 1 / 256 : ℝ)
  have main : smoothFactor ^ Q * (Real.exp (Q * r.loss) * w + Q * bits r.farBits + ((32 * m + 1 : ℕ) : ℝ) * bits 340) ≤
      smoothFactor ^ (3 * Q) * Real.exp (Q * r.loss) * x ^ (1 - 1 / 256 : ℝ) + 2 * (Q * bits r.farBits) + 2 * (((32 * m + 1 : ℕ) : ℝ) * bits 340) := by
    rw [mul_add, mul_add, show 3 * Q = Q + Q + Q by ring, pow_add, pow_add]
    refine add_le_add (add_le_add ?_ (by gcongr)) (by gcongr)
    calc _ ≤ smoothFactor ^ Q * (Real.exp (Q * r.loss) * (smoothFactor ^ Q * x ^ (1 - 1 / 256 : ℝ))) := by gcongr
      _ ≤ smoothFactor ^ Q * (smoothFactor ^ Q * (Real.exp (Q * r.loss) * (smoothFactor ^ Q * x ^ (1 - 1 / 256 : ℝ)))) :=
        le_mul_of_one_le_left (by positivity) s1
      _ = _ := by ring
  simp only [bound, Row.floor, k5, k6, ← hx]
  linarith

end LateApproval
