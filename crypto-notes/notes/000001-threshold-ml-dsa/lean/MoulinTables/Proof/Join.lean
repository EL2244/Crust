import MoulinTables.Proof.Three
import MoulinCores.Proof.Join.Figures
import Common.KeyOnly.Main
import Common.Hops.Main

/-! # The steps joined -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits smoothFactor Good)
open MoulinCores.Join

namespace Join
theorem odds_nonneg {Q α : Type} {R : Q → Type} (H : Run R α) (D : Prog Q R α) : 0 ≤ H.odds D := ENNReal.toReal_nonneg
/-- The stages from the late game to the simulator. -/
def stages (r : Row) (N : Counts) : List Stage := [⟨1, 1, N.calls * bits 340⟩,
  ⟨Real.exp (N.tries * r.loss), 1 - 1 / 256, N.tries * bits r.farBits⟩, ⟨smoothFactor ^ (2 * N.tries), 1, 0⟩]
theorem stages_ok (r : Row) (N : Counts) : ∀ s ∈ stages r N, s.Ok := by
  have := bits_pos 340; have := bits_pos r.farBits; have := one_le_smoothFactor
  simp only [stages, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨one_pos, one_pos, le_rfl, by positivity⟩, ⟨Real.exp_pos _, by norm_num, by norm_num, by positivity⟩,
    by positivity, one_pos, le_rfl, le_rfl⟩
/-- From the late game to the simulator, for any form. -/
theorem late_blind (h₁ : StepEarly) (h₂ : StepSmall) (h₃ : StepTilt) (h₄ : StepSwap) (F : Form) (p : Profile) (N : Counts) (ball) (key : Key)
    (ok : F.Ok) (good : GoodKey key) (gb : GoodBall key.2 ball) :
    Bounded (kept (late (p := p) N ball key.pub (keyed F key.2)) {}) ⟨_, blind ball key.pub, {}, (·.1)⟩ (chain (stages F.row N)) := by
  intro D
  have e1 := h₁ F p N ball key.pub (keyed F key.2) D
  have e2 := h₂ F p N ball key.pub (keyed F key.2) ok D
  have e3 := h₃ F p N ball key ok good gb D
  have e4 := h₄ F p N ball key.pub good.1 D
  have n := odds_nonneg (kept (early (p := p) N ball key.pub (coinTest F) True) {}) D
  have e5 := Real.rpow_le_rpow n e4 (show (0 : ℝ) ≤ 1 - 1 / 256 by norm_num)
  have e6 := mul_le_mul_of_nonneg_left e5 (Real.exp_pos (N.tries * F.row.loss)).le
  simp only [stages, chain, Real.rpow_one, one_mul, add_zero] at *
  linarith
theorem toNma_ruled {p : Profile} (C C' : Finset p.Party) (Q : ℕ) (N : Counts) (A : Adversary p (Bytes × Sig)) :
    toNma (ruled p N) (Prod.fst <$> around C C' Q A) = forger C C' Q A := by
  funext k
  have e : simHost (ruled p N) k = simHost (bare p) k := by funext x s; cases x <;> rfl
  rw [forger, toNma, toNma, e]
theorem endTerm_nonneg {p : Profile} (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (h m : ℕ) : 0 ≤ endTerm C C' Q A h m := by
  have adv : 0 ≤ World.rom.nma65 true (forger C C' Q A) := ENNReal.toReal_nonneg
  have := bits_pos 512
  simp only [endTerm]; positivity
end Join
open Join

theorem close_three (early : StepEarly) (small : StepSmall) (tilt : StepTilt) (swap : StepSwap) (detach : StepDetach) (flat : StepFlat)
    (late : StepLate) (thru : StepThrough) (same : StepSame) (form : ThreeOk) {p : Profile} (ok : p.Ok) (N : Counts) (ball) (key : Key)
    (gb : GoodKey key → GoodBall key.2 ball) :
    Bounded ⟨_, detached (ruled p N) N.caps ball key, ((ruled p N).start, 0), fun r => r.1 ∧ (ruled p N).valid r.2.1⟩
      ⟨_, fun x s => fixed ball ((ruled p N).sim key.pub x s), (ruled p N).simStart, fun r => r.1⟩
      (chain (⟨smoothFactor ^ N.tries, 1, 0⟩ :: stages .three N)) := by
  intro D
  have s1 : 1 ≤ smoothFactor ^ N.tries := one_le_pow₀ one_le_smoothFactor
  have mono {x y : ℝ} (hx : 0 ≤ x) (l : x ≤ y) : chain (stages .three N) x ≤ chain (stages .three N) y := by
    have := one_le_smoothFactor
    simp only [stages, chain, Real.rpow_one, one_mul, add_zero]
    gcongr
  by_cases good : GoodKey key
  · have e1 := (detach p N ball key ok).1 good D
    have e2 := flat p N ball key ok good D
    have e3 := late p N ball key good D
    have e4 := thru p _ _ _ _ _ _ _ _ _ (late_blind early small tilt swap (three p.seeds) p N ball key (form _ ok.sizes.2.1) good (gb good)) D
    have e5 := mono (odds_nonneg _ D) (same p ball key.pub D)
    rw [chain, Real.rpow_one, add_zero]
    exact e1.trans (e2.trans (mul_le_mul_of_nonneg_left (e3.trans (e4.trans e5)) (by linarith)))
  · refine ((detach p N ball key ok).2 good D).trans_le ?_
    have := bits_pos 340; have := bits_pos Row.three.farBits; have := one_le_smoothFactor
    have n := odds_nonneg (R := Ask.Shown (p := p)) ⟨_, fun x s => fixed ball ((ruled p N).sim key.pub x s), (ruled p N).simStart, fun r => r.1⟩ D
    simp only [stages, chain, Real.rpow_one, one_mul, add_zero]
    positivity

theorem unforgeable (counts : StepCounts) (rule : StepRuled) (fresh : StepFresh) (ordinary : OrdinaryBall) (balls : MostBalls)
    (early : StepEarly) (small : StepSmall) (tilt : StepTilt) (swap : StepSwap) (detach : StepDetach) (flat : StepFlat)
    (late : StepLate) (thru : StepThrough) (same : StepSame) (form : ThreeOk) : Unforgeable := by
  intro p C C' Q A h m ok hC hf hQ calls
  set N : Counts := ⟨Q, 32 * m + 1⟩ with hN
  obtain ⟨c1, c2⟩ := counts p C C' Q _ A h m calls
  have c1' : Law.Calls Sum.isLeft (Prod.fst <$> around C C' Q A) (h + 544 * m) := Law.calls_map.2 c1
  have c2' : Sends Sum.isLeft (fun _ : Unit => Prod.fst <$> around C C' Q A) (32 * m) := fun _ => Law.calls_map.2 c2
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
    (⟨smoothFactor ^ N.tries, 1, 0⟩ :: stages .three N) (bits 300) (endTerm C C' Q A h m) (Prod.fst <$> around C C' Q A)
    (.counted (h + 544 * m)) (32 * m) 272
    (List.forall_mem_cons.2 ⟨⟨zero_lt_one.trans_le s1, one_pos, le_rfl, le_rfl⟩, stages_ok _ _⟩) rfl
    (fun ball k gb => close_three early small tilt swap detach flat late thru same form ok N ball k gb) (bits_pos _).le
    (fun k => by
      by_cases g : GoodKey k
      · simpa only [g, true_imp_iff] using balls k.2 g.2.2.1 g.2.2.2.1 g.2.2.2.2
      · simp [g])
    (bits_pos _).le light c2' ((Hop.meets _ _ _ _ _).1 _ _ fun _ => c1') ypos
    (by rw [toNma_ruled, endTerm, add_assoc]; exact add_le_add_right k1 _)
  rw [none, add_zero] at u
  replace u := (rule p C C' Q A h m ok hC hf calls).trans (add_le_add_right u _)
  generalize Pr (KeyOnly.game (ruled p N) N.caps (Prod.fst <$> around C C' Q A)) = G at u near
  have b500 := bits_pos 500; have b340 := bits_pos 340; have b160 := bits_pos Row.three.farBits; have b300 := bits_pos 300
  have E := Real.exp_pos (Q * Row.three.loss)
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
  have main : smoothFactor ^ Q * (Real.exp (Q * Row.three.loss) * (smoothFactor ^ (2 * Q) * endTerm C C' Q A h m) ^ (1 - 1 / 256 : ℝ) + Q * bits Row.three.farBits +
      ((32 * m + 1 : ℕ) : ℝ) * bits 340) ≤ smoothFactor ^ (3 * Q) * Real.exp (Q * Row.three.loss) * endTerm C C' Q A h m ^ (1 - 1 / 256 : ℝ) +
      2 * (Q * bits Row.three.farBits) + 2 * (((32 * m + 1 : ℕ) : ℝ) * bits 340) := by
    rw [mul_add, mul_add, show 3 * Q = Q + 2 * Q by ring, pow_add]
    refine add_le_add (add_le_add ?_ (by gcongr)) (by gcongr)
    calc _ ≤ smoothFactor ^ Q * (Real.exp (Q * Row.three.loss) * (smoothFactor ^ (2 * Q) * endTerm C C' Q A h m ^ (1 - 1 / 256 : ℝ))) := by gcongr
      _ = _ := by ring
  simp only [floor, Row.floor, k5, k6]
  linarith

namespace Join
open Real
theorem loss_le : Row.three.loss ≤ 0.1295 / 2 ^ 65 := by
  have f4 : bits 0.4 ≤ 0.75786 := bits_le 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f1 : bits 0.1 ≤ 0.93304 := bits_le 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b61 : bits 61.4 ≤ 0.75786 / 2 ^ 61 := by rw [show (61.4 : ℝ) = 0.4 + (61 : ℕ) by norm_num, bits_add]; gcongr
  have b42 : bits 42.4 ≤ 0.75786 / 2 ^ 42 := by rw [show (42.4 : ℝ) = 0.4 + (42 : ℕ) by norm_num, bits_add]; gcongr
  have b68 : bits 68.1 ≤ 0.93304 / 2 ^ 68 := by rw [show (68.1 : ℝ) = 0.1 + (68 : ℕ) by norm_num, bits_add]; gcongr
  have hl : 0.53 ≤ Row.three.level := by
    have s : √(8 / 3 : ℝ) ≤ 1.634 := sqrt_le_iff.2 (by norm_num)
    have s0 : 0 < √(8 / 3 : ℝ) := sqrt_pos.2 (by norm_num)
    simp only [Row.level, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n, q]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    norm_num at s ⊢; linarith
  have hp : exp (-Row.three.level) ≤ 0.6 := by
    have h2 := sum_le_exp_of_nonneg (x := 0.53) (by norm_num) 4
    refine (exp_le_exp.2 (neg_le_neg hl)).trans ?_
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    refine le_trans ?_ h2
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have p0 := exp_pos (-Row.three.level)
  simp only [Row.loss, Row.testBits]
  generalize exp (-Row.three.level) = r at hp p0
  have hq : r / (2 * (1 - r)) ≤ 0.75 := by rw [div_le_iff₀ (by linarith)]; linarith
  have q0 : 0 ≤ r / (2 * (1 - r)) := div_nonneg p0.le (by linarith)
  have he : bits 42.4 + bits 52 + 2 * bits 68.1 + bits 100 ≤ 0.76 / 2 ^ 42 := by
    rw [bits_ofNat 100, bits_ofNat 52]; norm_num at *; linarith
  have := bits_pos 61.4; have := bits_pos 68.1; have := bits_pos 42.4; have := bits_pos 52; have := bits_pos 100
  calc _ ≤ (1.01 : ℝ) * 0.6 * (2 * (0.75786 / 2 ^ 61) / 256 + 0.93304 / 2 ^ 68 + 256 * (0.76 / 2 ^ 42) ^ 2 * (1 + 0.75)) := by gcongr
    _ ≤ _ := by norm_num
theorem factor_le {Q : ℕ} (hQ : Q ≤ 2 ^ 65) : smoothFactor ^ (3 * Q) * exp (Q * Row.three.loss) ≤ 2 ^ (0.19 : ℝ) := by
  have h : (Q : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hQ
  have h1 : (Q : ℝ) * Row.three.loss ≤ 0.1295 :=
    calc (Q : ℝ) * Row.three.loss ≤ Q * (0.1295 / 2 ^ 65) := mul_le_mul_of_nonneg_left loss_le (Nat.cast_nonneg _)
      _ ≤ 2 ^ 65 * (0.1295 / 2 ^ 65) := by gcongr
      _ = _ := by norm_num
  have h2 : ((3 * Q : ℕ) : ℝ) / 2 ^ 108 ≤ 3 * 2 ^ 65 / 2 ^ 108 := by push_cast; gcongr
  calc _ ≤ exp (((3 * Q : ℕ) : ℝ) / 2 ^ 108) * exp (Q * Row.three.loss) := by gcongr; exact smoothFactor_pow_le _
    _ ≤ _ := by
      rw [← exp_add, rpow_def_of_pos two_pos]
      have := log_two_gt_d9
      refine exp_le_exp.2 ?_
      norm_num at *; linarith
/-- From `2^-a` on, the power `1 - 1/256` costs at most `a/256` bits. -/
theorem power_le {y a : ℝ} (hy : 0 ≤ y) : y ^ (1 - 1 / 256 : ℝ) ≤ 2 ^ (a / 256) * max y (bits a) := by
  have m0 : 0 < max y (bits a) := lt_max_of_lt_right (bits_pos a)
  calc _ ≤ max y (bits a) ^ (1 - 1 / 256 : ℝ) := rpow_le_rpow hy (le_max_left ..) (by norm_num)
    _ = max y (bits a) ^ (-(1 / 256) : ℝ) * max y (bits a) := by rw [← rpow_add_one m0.ne']; congr 1; ring
    _ ≤ bits a ^ (-(1 / 256) : ℝ) * max y (bits a) :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (bits_pos a) (le_max_right ..) (by norm_num)) m0.le
    _ = _ := by rw [bits, ← rpow_mul two_pos.le]; congr 2; ring
end Join

theorem inNumbers (h₀ : Unforgeable) : InNumbers := by
  intro p C C' Q A h m a ok hC hf hQ calls
  refine (h₀ p C C' Q A h m ok hC hf hQ calls).trans (add_le_add_right ?_ _)
  have y := endTerm_nonneg C C' Q A h m
  calc _ ≤ 2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max (endTerm C C' Q A h m) (bits a)) :=
        mul_le_mul (Join.factor_le hQ) (Join.power_le y) (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add two_pos]

end MoulinTables
