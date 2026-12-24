import MoulinTables.Proof.Join
import MoulinTables.Proof.Two.Plan
import MoulinCores.Proof.Many

/-! # The steps joined, in two rounds -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits smoothFactor Good costs_iff)
open MoulinCores.Join
open Join (odds_nonneg stages stages_ok late_blind)

theorem toNma_ruled {p : Profile} (C C' : Finset p.Party) (Q : ℕ) (N : Counts) (A : Adversary p (Bytes × Sig)) :
    toNma (ruled p N) (Prod.fst <$> around C C' Q A) = forger C C' Q A := by
  funext k
  have e : simHost (ruled p N) k = simHost (bare p) k := by funext x s; cases x <;> rfl
  rw [forger, toNma, toNma, e]
theorem endTerm_nonneg {p : Profile} (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) : 0 ≤ endTerm C C' Q A h m := by
  have adv : 0 ≤ World.rom.nma65 true (forger C C' Q A) := ENNReal.toReal_nonneg
  have := bits_pos 512
  simp only [endTerm]; positivity

theorem close_two (early : StepEarly) (small : StepSmall) (tilt : StepTilt) (swap : StepSwap) (detach : StepDetach) (flat : StepFlat)
    (late : StepLate) (thru : StepThrough) (same : StepSame) (good' : FormOk) {p : Profile} (ok : p.Ok) (N : Counts) (ball) (key : Key)
    (gb : GoodKey key → GoodBall key.2 ball) :
    Bounded ⟨_, detached (ruled p N) N.caps ball key, ((ruled p N).start, 0), fun r => r.1 ∧ (ruled p N).valid r.2.1⟩
      ⟨_, fun x s => fixed ball ((ruled p N).sim key.pub x s), (ruled p N).simStart, fun r => r.1⟩
      (chain (⟨smoothFactor ^ N.tries, 1, 0⟩ :: stages p.row N)) := by
  intro D
  have s1 : 1 ≤ smoothFactor ^ N.tries := one_le_pow₀ one_le_smoothFactor
  have mono {x y : ℝ} (hx : 0 ≤ x) (l : x ≤ y) : chain (stages p.row N) x ≤ chain (stages p.row N) y := by
    have := one_le_smoothFactor
    simp only [stages, chain, Real.rpow_one, one_mul, add_zero]
    gcongr
  by_cases good : GoodKey key
  · have e1 := (detach p N ball key ok).1 good D
    have e2 := flat p N ball key ok good D
    have e3 := late p N ball key good D
    have e4 := thru p _ _ _ _ _ _ _ _ _ (late_blind early small tilt swap p.form p.toProfile N ball key (good' _ _ _ ok.sizes.2.1) good (gb good)) D
    have e5 := mono (odds_nonneg _ D) (same p ball key.pub D)
    rw [chain, Real.rpow_one, add_zero]
    exact e1.trans (e2.trans (mul_le_mul_of_nonneg_left (e3.trans (e4.trans e5)) (by linarith)))
  · refine ((detach p N ball key ok).2 good D).trans_le ?_
    have := bits_pos 340; have := bits_pos p.row.farBits; have := one_le_smoothFactor
    have n := odds_nonneg (R := Ask.Shown (p := p)) ⟨_, fun x s => fixed ball ((ruled p N).sim key.pub x s), (ruled p N).simStart, fun r => r.1⟩ D
    simp only [stages, chain, Real.rpow_one, one_mul, add_zero]
    positivity

theorem unforgeable (counts : StepCounts) (rule : StepRuled) (fresh : StepFresh) (ordinary : OrdinaryBall) (balls : MostBalls)
    (early : StepEarly) (small : StepSmall) (tilt : StepTilt) (swap : StepSwap) (detach : StepDetach) (flat : StepFlat)
    (late : StepLate) (thru : StepThrough) (same : StepSame) (good' : FormOk) : Unforgeable := by
  intro p C C' Q A h m ok hC hf hQ calls
  set N : Counts := ⟨Q, 32 * m + 1⟩ with hN
  obtain ⟨c1, c2⟩ := counts p C C' Q _ A h m calls
  have c1' : Law.Calls Sum.isLeft (Prod.fst <$> around C C' Q A) (h + 544 * m) := Law.calls_map.2 c1
  have c2' : Sends Sum.isLeft (fun _ : Unit => Prod.fst <$> around C C' Q A) (32 * m) := fun _ => Law.calls_map.2 (costs_iff.1 ((costs_iff.2 c2).le (by omega)))
  obtain ⟨fr, light⟩ := fresh p N ok
  have s1 : 1 ≤ smoothFactor ^ Q := one_le_pow₀ one_le_smoothFactor
  have s2 : smoothFactor ^ Q ≤ 2 := smoothFactor_pow_le_two (hQ.trans (by norm_num))
  have none : KeyOnly.spoilt (ruled p N) (fun _ => True) = 0 := by simp [KeyOnly.spoilt]
  have u := (no_test_on_attempts (ruled p N) N.caps _ (Prod.fst <$> around C C' Q A) fr).1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have adv : 0 ≤ World.rom.nma65 true (forger C C' Q A) := ENNReal.toReal_nonneg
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
  have ypos : 0 < endTerm C C' Q A h m := by simp only [endTerm]; positivity
  have near := ordinary (ruled p N) N.caps Stock.key (fun k ball => GoodKey k → GoodBall k.2 ball)
    (⟨smoothFactor ^ N.tries, 1, 0⟩ :: stages p.row N) (bits 300) (endTerm C C' Q A h m) (Prod.fst <$> around C C' Q A)
    (.counted (h + 544 * m)) (32 * m) 272
    (List.forall_mem_cons.2 ⟨⟨zero_lt_one.trans_le s1, one_pos, le_rfl, le_rfl⟩, stages_ok _ _⟩) rfl
    (fun ball k gb => close_two early small tilt swap detach flat late thru same good' ok N ball k gb) (bits_pos _).le
    (fun k => by
      by_cases g : GoodKey k
      · simpa only [g, true_imp_iff] using balls k.2 g.2.2.1 g.2.2.2.1 g.2.2.2.2
      · simp [g])
    (bits_pos _).le light c2' ((Hop.meets _ _ _ _ _).1 _ _ fun _ => c1') ypos
    (by rw [toNma_ruled, endTerm, add_assoc]; exact add_le_add_right k1 _)
  rw [none, add_zero] at u
  replace u := (rule p C C' Q A h m ok hC hf calls).trans (add_le_add_right u _)
  generalize Pr (KeyOnly.game (ruled p N) N.caps (Prod.fst <$> around C C' Q A)) = G at u near
  have b500 := bits_pos 500; have b340 := bits_pos 340; have b160 := bits_pos p.row.farBits; have b300 := bits_pos 300
  have E := Real.exp_pos (Q * p.row.loss)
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
  simp only [Near, stages, chain, Real.rpow_one, add_zero, one_mul, Counts.caps, hN] at near
  have pw : (smoothFactor ^ (2 * Q) * endTerm C C' Q A h m) ^ (1 - 1 / 256 : ℝ) ≤ smoothFactor ^ (2 * Q) * endTerm C C' Q A h m ^ (1 - 1 / 256 : ℝ) :=
    mul_rpow_le (one_le_pow₀ one_le_smoothFactor) ypos.le (by norm_num)
  have p0 : 0 ≤ (smoothFactor ^ (2 * Q) * endTerm C C' Q A h m) ^ (1 - 1 / 256 : ℝ) := by have := one_le_smoothFactor; positivity
  have near := (Real.sqrt_le_sqrt_iff (by positivity)).1 (near.trans_eq (add_zero _))
  have k3 : 32 * (m : ℝ) * bits 512 ≤ ((h : ℝ) + 2 ^ 18 * (m + 1)) * (m + 1) * bits 491 := by
    rw [up 491 512 21 (by norm_num), mul_div_assoc', mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hm hh, mul_nonneg hm hm]) b491.le
  have k4 : 2 * (((32 * m + 1 : ℕ) : ℝ) * bits 340) ≤ (m + 1) * bits 333 := by
    have := bits_pos 333
    rw [up 333 340 7 (by norm_num)]; push_cast
    nlinarith [mul_nonneg hm this.le]
  have k5 : bits 299 = 2 * bits 300 := by rw [up 299 300 1 (by norm_num)]; ring
  have k6 : bits 490 = 2 * bits 491 := by rw [up 490 491 1 (by norm_num)]; ring
  have main : smoothFactor ^ Q * (Real.exp (Q * p.row.loss) * (smoothFactor ^ (2 * Q) * endTerm C C' Q A h m) ^ (1 - 1 / 256 : ℝ) + Q * bits p.row.farBits +
      ((32 * m + 1 : ℕ) : ℝ) * bits 340) ≤ smoothFactor ^ (3 * Q) * Real.exp (Q * p.row.loss) * endTerm C C' Q A h m ^ (1 - 1 / 256 : ℝ) +
      2 * (Q * bits p.row.farBits) + 2 * (((32 * m + 1 : ℕ) : ℝ) * bits 340) := by
    rw [mul_add, mul_add, show 3 * Q = Q + 2 * Q by ring, pow_add]
    refine add_le_add (add_le_add ?_ (by gcongr)) (by gcongr)
    calc _ ≤ smoothFactor ^ Q * (Real.exp (Q * p.row.loss) * (smoothFactor ^ (2 * Q) * endTerm C C' Q A h m ^ (1 - 1 / 256 : ℝ))) := by gcongr
      _ = _ := by ring
  simp only [Row.floor, k5, k6]
  linarith

end MoulinTables.Two
