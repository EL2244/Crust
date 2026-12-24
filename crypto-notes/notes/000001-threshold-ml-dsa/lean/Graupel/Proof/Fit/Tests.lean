import Graupel.Proof.Fit.Source
import Graupel.Proof.Lem.SimulatorNear
/-! # The real test, given the hidden state, meets the tolerances

The chances given the hidden state are sums over the mask and the noise. The certificate on the distribution of the noise
bounds these sums. -/
noncomputable section
namespace Graupel.Rejection.Fit
open Classical Finset Function Common Matrix Graupel.Rejection.Abstract Graupel.Proof Graupel.Proof.Plan
open Mldsa.LawG Mldsa.LawG.VG
open Graupel.Proof.Gate (bounds consts)
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
variable (s : Pair) (Γ : Gamma)

/-! ## The shift and the statistic -/
theorem placed_shift (k c) : placed k (challengeTimes c s) ∘ co = shift k c s := funext fun i => by
  by_cases h : ∃ p, slot k p = i
  · obtain ⟨p, rfl⟩ := h
    have := rho_pos.ne'
    rw [Function.comp_apply, placed_slot, width_eq, shift, (slots.1 k).extend_apply]
    rcases p with i | i <;> simp only [shiftAt, challengeTimes, Sum.elim_inl, Sum.elim_inr] <;> field_simp
  · rw [shift, extend_apply' _ _ _ h]
    exact placed_off fun e => h ((mem_layout.1 e).imp fun _ e => co.injective e)
theorem normSq_co (v : Coordinate → ℝ) : normSq (v ∘ co) = normSq v := co.sum_comp fun i => v i ^ 2
theorem stat_co (r : ℝ) (v y : Coordinate → ℝ) :
    Lstat rho natScale tiltFit r (v ∘ co) (y ∘ co) = Lstat rho natScale tiltFit r v y := by
  have e : (y ∘ co) ⬝ᵥ (v ∘ co) = y ⬝ᵥ v := co.sum_comp fun i => y i * v i
  simp only [Lstat, Abstract.logRatio, normSq_co, e]
/-- The statistic of the test, read from the nonce of the source. -/
def statistic (k : Fin 7) (c : Challenge) (y : Coordinate → ℝ) : ℤ :=
  ⌊Lstat rho natScale tiltFit (gammaOffset s Γ c) (placed k (challengeTimes c s)) y⌋
theorem stat_at {k c} (hc : GoodChallenge c) {y : Coordinate → ℝ} {x : Pair}
    (hy : ∀ p, y (co (slot k p)) = grain * flat x p) :
    Lstat rho natScale tiltFit (gammaOffset s Γ c) (placed k (challengeTimes c s)) y = logRatio x c s Γ := by
  rw [← stat_co, placed_shift]
  exact stat_eq (slots.1 k) c s hc Γ hy
theorem statistic_hidden {k c} (hc : GoodChallenge c) (ω : Draw) :
    statistic s Γ k c (blockSource.x (hidden ω)) = logRatio (nonce (plain ω.1) k) c s Γ := by
  rw [statistic, stat_at s Γ hc (x_slot ω k), Int.floor_intCast]

/-! ## The chances -/
theorem hit_state {k c} (hc : GoodChallenge c) (ω : Draw) (b l) :
    hit b l (statistic s Γ k c (blockSource.x (hidden ω))) ((state ω).2 k) =
      if verdict s Γ k c (plain ω.1) = (l, b) then 1 else 0 := by
  have i : (lam ((state ω).2 k).1).val = maskBits (plain ω.1) k := (lam_val _).trans (masks ω k).symm
  have r : modP4 (((state ω).2 k).2.val + (logRatio (nonce (plain ω.1) k) c s Γ +
      signingPlan.maskOf (lam ((state ω).2 k).1) + signingPlan.offset)) = (rejectionTest (plain ω.1) k c s Γ).1 :=
    residue_eq.2 (by
      rw [samePlan.2.2.2.1, i]
      exact (congrArg (fun x => (x + _) % _) (residue_cast _)).trans
        ((Int.emod_add_emod ..).trans (congrArg (· % _) (by
          rw [samePlan.2.2.1, show blockOf = plain from rfl]; push_cast; ring))))
  rw [statistic_hidden s Γ hc, hit, r, acc_eq, i, ← ite_and]
  exact if_congr ⟨fun h => Prod.ext h.2.symm (h.2 ▸ h.1), fun h => by cases h; exact ⟨rfl, rfl⟩⟩ rfl rfl
theorem boole_eq_one (p : Prop) [Decidable p] : (if p then (1 : ℝ) else 0) = 1 ↔ p := by split_ifs with h <;> simp [h]
theorem hit_boole (b l z m) : hit b l z m = if hit b l z m = 1 then 1 else 0 := by
  rw [hit, ← ite_and]; exact if_congr (boole_eq_one _).symm rfl rfl
theorem given_verdict {k c} (hc : GoodChallenge c) (ξ b l) : chanceGiven ξ (verdict s Γ k c · = (l, b)) =
    ∑ m, Plan.extra k (back ξ) m * hit b l (statistic s Γ k c (blockSource.x ξ)) m := by
  rw [given_one k (fun m => hit b l (statistic s Γ k c (blockSource.x ξ)) m = 1) fun ω e => by
    rw [← e, hit_state s Γ hc, boole_eq_one]]
  exact sum_congr rfl fun m _ => congrArg _ (by convert (hit_boole ..).symm)

/-- The data that the certificate reads. -/
def use : Use layout {c // Covered s Γ c} (Hidden Coordinate) signingPlan where
  v := (tests s Γ).v
  supp := (tests s Γ).supp
  Sint k c := statistic s Γ k c
  r _ c := gammaOffset s Γ c
  Pm k _ ξ := maskLaw k (back ξ).1
  P0 := bandDensity signingPlan lowBand bandDamping
theorem value_eq (v : Fin P4) : (valueDistribution v).toReal = bandDensity signingPlan lowBand bandDamping v := by
  rw [Lem.Rejection.vd_eq, labels_apply _ _ Lem.Rejection.density_one,
    ENNReal.toReal_ofReal (Lem.Rejection.density_pos v).le]
theorem tests_ext {ι J V Λ Ξ : Type} {Y : Layout ι J} {A B : Tests Y V Λ Ξ} (v : A.v = B.v) (P0 : A.P0 = B.P0)
    (g : A.g = B.g) (pa : A.pa = B.pa) (pr : A.pr = B.pr) : A = B := by
  cases A; cases B; congr
theorem tests_eq : tests s Γ = (use s Γ).acts signingPlan noiseChance blockSource := by
  refine tests_ext (.trans (b := (use s Γ).v) rfl rfl) (funext₃ fun _ _ v => ?_) (funext₃ fun _ c v => ?_)
    (funext₃ fun k c v => funext fun ξ => ?_) (funext₃ fun k c v => funext fun ξ => ?_)
  · simp only [tests, use, Use.acts, value_eq]
  · simp only [tests, use, Use.acts, acceptRate]; ring
  · exact (given_verdict s Γ c.2.1 ξ true v).trans (mean_hit ..)
  · refine ((given_verdict s Γ c.2.1 ξ false v).trans (mean_hit ..)).trans ?_
    simp only [use, Use.acts, rejSum]
    exact sum_congr rfl fun i _ => by generalize signingPlan.accepts v i = a; cases a <;> rfl

theorem numbers (hs : KeyTest s) (top cap : ℝ) : GateNumV2 signingPlan noiseChance lowBand bandDamping (use s Γ) blockSource rho
    natUnits tiltFit shiftCap top cap (bounds Head.scale) (3 / 2 ^ 35) :=
  have h := facts (γ := fun i => round (gammaCentre s i)) Head.certified slots.1 hs fun i =>
    (abs_sub_comm _ _).trans_le ((abs_sub_round _).trans (by norm_num))
  { plan := h.plan, q_nonneg := h.q_nonneg, q_per := h.q_per, q_sum := h.q_sum, eps_le := h.eps_le, winA := h.winA
    w0_lo := h.w0_lo, w0_hi := h.w0_hi, w1 := h.w1, wup := h.wup, zlow := h.zlow, zstar := h.zstar
    zstar_sum := h.zstar_sum, f_ne := h.f_ne, zdec := h.zdec, zres := h.zres, P0_eq := fun _ => rfl
    mask_sum := fun k c ξ => h.mask_sum k ⟨c, c.2.1⟩ (back ξ)
    mask := fun k c ξ => h.mask k ⟨c, c.2.1⟩ (back ξ)
    stat := fun k c ξ => by
      obtain ⟨z, hz⟩ := whole (back ξ).1 (back ξ).2
      have e := stat_at s Γ (k := k) c.2.1 (y := blockSource.x ξ)
        (x := (fun i => z (slot k (.inl i)), fun i => z (slot k (.inr i)))) fun p => by
          rw [x_eq]; cases p <;> exact hz _
      exact (congrArg (fun x : ℝ => ((⌊x⌋ : ℤ) : ℝ)) e).trans ((congrArg _ (Int.floor_intCast _)).trans e.symm)
    r_le := fun _ c => by rw [(bounds_eq _).2.2.1]; exact c.2.2.trans (by norm_num)
    v_le := fun k c => by
      have := shift_le (slots.1 k) c s c.2.1 hs
      rwa [← placed_shift, normSq_co] at this }
theorem checked : QOK (769 ^ 4) 36052479040 2771423214 85377888 natUnits shiftCap (52589 / 100000) (56743 / 100000)
    (9602 / 10000) (3 / 2 ^ 45) (17 / 2 ^ 39) (33 / 2 ^ 38) (1 / 2 ^ 32) (1 / 2 ^ 50) (1 / 2 ^ 41) consts 16 10 10 := by
  constructor <;> decide +kernel
theorem meets : Meets := fun s Γ hs => by
  have e : bounds Head.scale = Cof consts (((signingPlan.low : ℝ) - signingPlan.floor - signingPlan.gap) / natUnits)
      Head.scale := by simp only [bounds, signingPlan, makePlan, Nat.cast_ofNat]
  have hA := arith_of signingPlan rho_pos At120.rho_lt rfl (c7 := Head.scale) checked Head.certified.1.scale.1
    (by rw [show ((signingPlan.modulus : ℕ) : ℝ) = 769 ^ 4 by norm_num [signingPlan, makePlan, P4, P]]
        exact Head.certified.1.scale.2)
  rw [← e] at hA
  have hG := gateOfNum2 (numbers s Γ hs _ _) (by simp only [bounds, Cof]; norm_num [consts]) hA
  rw [← tests_eq, show ((shiftCap : ℚ) : ℝ) = 0.06115 by norm_num [shiftCap],
    show ((52589 / 100000 : ℚ) : ℝ) = 8.6 * 0.06115 by norm_num, show (84 / 5 : ℝ) = 16.8 by norm_num,
    show ((56743 / 100000 : ℚ) : ℝ) = 0.56743 by norm_num, show ((9602 / 10000 : ℚ) : ℝ) = 0.9602 by norm_num] at hG
  push_cast at hG
  exact ⟨⟨_, _, _, by norm_num, le_rfl, le_rfl, hG.mono (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    (by norm_num)⟩, _, hG⟩

/-! ## Values of Γ that cover all good challenges -/
theorem offset_le_of {s Γ c} (hc : GoodChallenge c) {r d : ℝ} (h : ∑ k, (Γ k - gammaCentre s k) ^ 2 ≤ r) (hd : 0 ≤ d)
    (rd : 1251 * r ≤ d ^ 2) : |gammaOffset s Γ c| ≤ slope * d := by
  have a : ∑ k, (autocorrelation c k : ℝ) ^ 2 ≤ 1251 := by
    have f : sideSum (polyMul c (polyConj c) · ^ 2) ≤ 1250 := hc.2.1
    rw [sides_eq, Fin.sum_univ_succ (n := 127)] at f
    have : ∑ k, autocorrelation c k ^ 2 ≤ 1251 := by
      rw [Fin.sum_univ_succ (n := 127)]
      simp only [autocorrelation, if_true, Fin.succ_ne_zero, if_false, zero_add] at f ⊢
      linarith
    exact_mod_cast this
  have e := (sum_mul_sq_le_sq_mul_sq univ _ _).trans (mul_le_mul a h (by positivity) (by norm_num))
  rw [gammaOffset, abs_mul, abs_of_nonneg (by norm_num [slope])]
  exact mul_le_mul_of_nonneg_left (abs_le.2 (abs_le_of_sq_le_sq' (e.trans rd) hd)) (by norm_num [slope])
theorem nearCovered : NearCovered := fun _ _ h _ hc =>
  ⟨hc, (offset_le_of hc h (d := 3855300) (by norm_num) (by norm_num)).trans (by norm_num [slope])⟩
theorem dealerCovered : DealerCovered := fun s Γ hΓ c hc => by
  have near (i) : |Γ i - gammaCentre s i| ≤ 27 := cut_meets (each_meets hΓ i)
  have b : ∑ k, (Γ k - gammaCentre s k) ^ 2 ≤ 128 * 27 ^ 2 :=
    (sum_le_card_nsmul _ _ _ fun k _ => sq_le_sq' (abs_le.1 (near k)).1 (abs_le.1 (near k)).2).trans (by simp)
  refine ⟨(offset_le_of hc b (d := 10805) (by norm_num) (by norm_num)).trans ?_,
    nearCovered s Γ (b.trans (by norm_num)) c hc⟩
  refine (pow_le_pow_iff_left₀ (by norm_num [slope]) (by positivity) (n := 5) (by norm_num)).1 ?_
  rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul two_pos.le, show (-22.4 : ℝ) * (5 : ℕ) = -(112 : ℕ) by norm_num,
    Real.rpow_neg two_pos.le, Real.rpow_natCast]
  norm_num [slope]
end Graupel.Rejection.Fit
