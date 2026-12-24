import LargeFew.Proof.Ideal.Ruled
import LargeTables.Proof.Signer.Whole

/-! # The theorem for large groups, for any program that keeps the rules of its vault -/
noncomputable section
namespace LargeFew.Ideal
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits smoothFactor Good)
open MoulinCores.Join
open MoulinTables (Counts GoodKey GoodBall Row)
open LargeTables (loss)
open LargeTables.Signer
open LargeTables.Signer.Join (stages stages_ok)

theorem toNma_ruled {p : LargeTables.Profile} (N : Counts) (c : LargeTables.Code p (Bytes × Sig)) :
    toNma (ruled p N) c = toNma (LargeTables.bare p) c := by
  funext k
  have e : simHost (ruled p N) k = simHost (LargeTables.bare p) k := by funext x s; cases x <;> rfl
  rw [toNma, toNma, e]

theorem stepVault : LargeFew.StepVault := by
  intro p Q c h m ok hQ keep tells c1 c2
  set N : Counts := ⟨Q, 32 * m + 1⟩ with hN
  set y := World.rom.nma65 true (toNma (LargeTables.bare p) (Prod.fst <$> c)) + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512 with hy
  have c1' : Law.Calls Sum.isLeft (Prod.fst <$> c) (h + 544 * m) := Law.calls_map.2 c1
  have c2' : Sends Sum.isLeft (fun _ : Unit => Prod.fst <$> c) (32 * m) := fun _ => Law.calls_map.2 c2
  obtain ⟨fr, light⟩ := stepFresh p N ok
  have s1 : 1 ≤ smoothFactor ^ Q := one_le_pow₀ one_le_smoothFactor
  have s2 : smoothFactor ^ Q ≤ 2 := smoothFactor_pow_le_two (hQ.trans (by norm_num))
  have none : KeyOnly.spoilt (ruled p N) (fun _ => True) = 0 := by simp [KeyOnly.spoilt]
  have u := (no_test_on_attempts (ruled p N) N.caps _ (Prod.fst <$> c) fr).1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have adv : 0 ≤ World.rom.nma65 true (toNma (LargeTables.bare p) (Prod.fst <$> c)) := ENNReal.toReal_nonneg
  have b512 := bits_pos 512
  have k1 : (Gains.counted (h + 544 * m)).collide 1 (32 * m * (4 * 272) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 ≤
      ((h : ℝ) + 2 ^ 18 * (m + 1)) ^ 2 * bits 512 := by
    rw [bits_ofNat]
    simp only [Gains.counted]; push_cast
    have : (0 : ℝ) < 1 / 2 ^ 512 := by positivity
    generalize (1 : ℝ) / 2 ^ 512 = u at *
    rw [← add_one_mul]
    gcongr
    nlinarith [mul_nonneg hm hh]
  have ypos : 0 < y := by rw [hy]; positivity
  have near := MoulinTables.ordinaryBall (ruled p N) N.caps Stock.key (fun k ball => GoodKey k → GoodBall k.2 ball)
    (⟨smoothFactor ^ N.tries, 1, 0⟩ :: stages .three N) (bits 300) y (Prod.fst <$> c)
    (.counted (h + 544 * m)) (32 * m) 272
    (List.forall_mem_cons.2 ⟨⟨zero_lt_one.trans_le s1, one_pos, le_rfl, le_rfl⟩, stages_ok _ _⟩) rfl
    (fun ball k gb => close_large stepEarly stepSmall (stepTilt (oneTest MoulinTables.tableBounds) MoulinTables.shifts) stepSwap stepDetach stepFlat stepLate
      stepThrough stepSame (largeFine verdict farEnd) ok N ball k gb) (bits_pos _).le
    (fun k => by
      by_cases g : GoodKey k
      · simpa only [g, true_imp_iff] using MoulinTables.mostBalls k.2 g.2.2.1 g.2.2.2.1 g.2.2.2.2
      · simp [g])
    (bits_pos _).le light c2' ((Hop.meets _ _ _ _ _).1 _ _ fun _ => c1') ypos
    (by rw [toNma_ruled, hy, add_assoc]; exact add_le_add_right k1 _)
  rw [none, add_zero] at u
  replace u := (ruled_le c MoulinTables.mostSpread MoulinCores.goodMatrices Q m keep tells c2).trans (add_le_add_right u _)
  generalize Pr (KeyOnly.game (ruled p N) N.caps (Prod.fst <$> c)) = G at u near
  have b500 := bits_pos 500; have b160 := bits_pos 166; have b300 := bits_pos 300
  have E := Real.exp_pos (Q * loss)
  have b491 := bits_pos 491
  have up (x y : ℝ) (n : ℕ) (e : y = x + n) : bits y = bits x / 2 ^ n := e ▸ bits_add x n
  have k2 : (Gains.counted (h + 544 * m)).freshE 1 (((16 + 2) * 272 + 7) * (32 * m + 2)) (16 * (32 * m + 1)) (bits 500) ≤
      ((h : ℝ) + 2 ^ 18 * (m + 1)) * (m + 1) * bits 491 := by
    simp only [Gains.counted]; push_cast
    calc _ ≤ ((h : ℝ) + 2 ^ 18 * (m + 1)) * (512 * (m + 1)) * bits 500 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) b500.le
      _ = _ := by rw [up 491 500 9 (by norm_num)]; ring
  have k0 : 0 ≤ (Gains.counted (h + 544 * m)).freshE 1 (((16 + 2) * 272 + 7) * (32 * m + 2)) (16 * (32 * m + 1)) (bits 500) := by
    simp only [Gains.counted]; positivity
  simp only [Near, stages, chain, Real.rpow_one, add_zero, Counts.caps, hN, show lossOf Row.three = loss from rfl] at near
  have pw : (smoothFactor ^ (2 * Q) * y) ^ (1 - 1 / 256 : ℝ) ≤ smoothFactor ^ (2 * Q) * y ^ (1 - 1 / 256 : ℝ) :=
    mul_rpow_le (one_le_pow₀ one_le_smoothFactor) ypos.le (by norm_num)
  have p0 : 0 ≤ (smoothFactor ^ (2 * Q) * y) ^ (1 - 1 / 256 : ℝ) := by have := one_le_smoothFactor; positivity
  have near := (Real.sqrt_le_sqrt_iff (by positivity)).1 (near.trans_eq (add_zero _))
  have k5 : bits 299 = 2 * bits 300 := by rw [up 299 300 1 (by norm_num)]; ring
  have k6 : bits 490 = 2 * bits 491 := by rw [up 490 491 1 (by norm_num)]; ring
  have main : smoothFactor ^ Q * (Real.exp (Q * loss) * (smoothFactor ^ (2 * Q) * y) ^ (1 - 1 / 256 : ℝ) + Q * bits 166) ≤ smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * y ^ (1 - 1 / 256 : ℝ) +
      smoothFactor ^ Q * (Q * bits 166) := by
    rw [mul_add, show 3 * Q = Q + 2 * Q by ring, pow_add]
    refine add_le_add ?_ le_rfl
    calc _ ≤ smoothFactor ^ Q * (Real.exp (Q * loss) * (smoothFactor ^ (2 * Q) * y ^ (1 - 1 / 256 : ℝ))) := by gcongr
      _ = _ := by ring
  have b0 : 0 ≤ ((h : ℝ) + 2 ^ 18 * (m + 1)) * (m + 1) * bits 491 := by positivity
  simp only [k5, k6]
  linarith

end LargeFew.Ideal
