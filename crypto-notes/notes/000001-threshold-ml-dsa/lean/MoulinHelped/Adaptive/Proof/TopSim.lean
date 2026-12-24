import MoulinHelped.Adaptive.Proof.TopEnds
import MoulinHelped.Adaptive.Proof.TopSum
import MoulinHelped.Adaptive.Static.Proof.Programs.All
import MoulinHelped.Adaptive.Static.Proof.Redraw.All
import MoulinHelped.Adaptive.Static.Proof.TopEngineAll
/-! # From the steps to the simulation -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
set_option exponentiation.threshold 700
variable {G : Setup}

theorem ok_at {C : Finset (Party G)} (fit : G.Fit) (b : G.Bears C) : @Setup.Ok (Bad.of C) G := by
  have e : @Setup.corrupt (Bad.of C) G = C := by ext j; simp [Setup.corrupt, Bad.mem, Fin.val_inj]
  exact ⟨fit.1, fun ρ => ⟨(fit.2 ρ).1, by rw [e]; exact b ρ, (fit.2 ρ).2.2⟩⟩
theorem members_le (fit : G.Fit) (ρ : ℕ) : #(G.members ρ) ≤ 128 :=
  (card_le_card_of_injOn (t := Icc 1 128) G.point (fun j _ => mem_coe.2 (mem_Icc.2 (fit.1 j))) (fit.2 ρ).1.injOn).trans_eq (by simp)
/-- A committee has at most 2^127 sets of at most f parties. -/
theorem sets_le (fit : G.Fit) : G.sets ≤ 2 ^ 127 := Finset.sup_le fun j _ => by
  have mem : j ∈ G.members (G.committee j) := mem_filter.2 ⟨mem_univ _, rfl⟩
  obtain h | ⟨-, h, -⟩ := (fit.2 (G.committee j)).2.2
  · rw [h] at mem; exact absurd mem (notMem_empty _)
  have up := members_le fit (G.committee j)
  have pos := card_pos.2 ⟨j, mem⟩
  have f : G.f (G.committee j) ≤ 63 := by have : 2 * G.f (G.committee j) + 1 ≤ G.minBatch (G.committee j) := le_max_right _ _; omega
  calc _ ≤ ∑ i ∈ range (63 + 1), Nat.choose 128 i :=
        (sum_le_sum fun i _ => Nat.choose_le_choose i up).trans (sum_le_sum_of_subset (range_subset_range.2 (by omega)))
    _ ≤ _ := by decide +kernel

/-- The steps of the proof, all together. -/
structure AllSteps : Prop where
  (checks : Checks) (splits : Splits) (lies : Lies) (wraps : Wraps) (held : ∀ [Bad], HeldOk) (briefs : ∀ [Bad], BriefsHeld)
  (wides : ∀ [Bad], WidesHeld) (sums : ∀ [Bad], SumsHeld) (links : ∀ [Bad], LinksHeld) (hands : ∀ [Bad], HandsBack) (ahead : Ahead) (more : OneMore)
variable (g : Oracles)
theorem held_redraws [Bad] (held : HeldOk) (ok : G.Ok) (B : Prog (Move G) Move.Reply Win) :
    worth Task.plan (heldMode g 0) (truePay g) B Held.init ≤ worth Task.plan (heldMode g G.maxRuns) (truePay g) B Held.init := by
  let U := heldOn G g (fun _ => drawWideMask) State.padded
  have hρ : Fitting (G := G) Task.plan := planned G ok
  have up (k : ℕ) : worth Task.plan (mode' Task.plan U true (·.redraw Task.plan) 0) (truePay g) B Held.init ≤
      worth Task.plan (mode' Task.plan U true (·.redraw Task.plan) k) (truePay g) B Held.init := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (redraws G Win _ U (truePay g) B _ ok hρ (held G g).2.1 k)
  have e : heldMode g 0 = mode' Task.plan U true (·.redraw Task.plan) 0 := by
    unfold heldMode mode'
    congr 1
    funext w a κ
    simp only [Nat.not_lt_zero, and_false, exists_false, if_false]
    rfl
  rw [e]
  exact (up _).trans (worth_redraw_le programs keeps ok hρ U G.maxRuns (truePay g) B _)
theorem one_set (h : AllSteps) (fit : G.Fit) {C : Finset (Party G)} (b : G.Bears C) (A : Prog (Act G) Act.Reply Win) :
    realOn g C A ≤ .ofReal (samplerFactor G) * simOn g (simHost g C) (·.toFinset = C) A := by
  let _ := Bad.of C
  have ok := ok_at fit b
  obtain ⟨B, down, up⟩ := h.wraps G g C A fit b
  have back (k : ℕ) : freeWorth g 0 B ≤ freeWorth g k B := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (h.hands G g B k ok)
  refine (down.trans ((held_redraws g h.held ok B).trans (h.briefs G g B ok))).trans ((h.wides G g B ok).trans ((mul_le_mul_right ((h.sums G g B ok).trans
    (mul_le_mul_right ((h.links G g B ok).trans ((back _).trans (up.trans (h.ahead G g C A fit b)))) _)) _).trans_eq ?_))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; rfl
theorem real_parts (A : Prog (Act G) Act.Reply Win) : val (realHost g) (fun o z => realPay g o z.1) A (.init, ()) ≤
    val (flagged (realHost g)) (fun _ z => if z.2 = true ∧ z.1.1.Capped then 1 else 0) A ((.init, ()), false) +
      val (flagged (realHost g)) (fun _ z => if z.2 = false ∧ z.1.1.Split ∧ z.1.1.Capped then 1 else 0) A ((.init, ()), false) +
      val (flagged (realHost g)) (fun _ z => if z.2 = false ∧ z.1.1.Lied g ∧ z.1.1.Capped then 1 else 0) A ((.init, ()), false) +
      ∑ C with G.Bears C, realOn g C A := by
  unfold realOn
  rw [val_flagged _ _ _ _ false, ← val_sum, ← val_add, ← val_add, ← val_add]
  refine val_le_on (·.1.1.Orderly) (flagged_keeps (real_orderly g)) (fun o z hz => ?_) _ _ orderly_init
  by_cases cap : z.1.1.Capped
  swap
  · refine le_trans (le_of_eq ?_) zero_le
    unfold realPay Stand.wins
    rw [if_neg fun c => cap c.1, fixed_pure, PMF.pure_apply, if_neg (by decide)]
  have one : realPay g o z.1.1 ≤ 1 := PMF.coe_le_one _ _
  cases hb : z.2
  swap
  · rw [if_pos ⟨rfl, cap⟩]; exact one.trans (le_self_add.trans (le_self_add.trans le_self_add))
  by_cases sp : z.1.1.Split
  · rw [if_pos (show false = false ∧ _ from ⟨rfl, sp, cap⟩)]; exact one.trans (le_add_self.trans (le_self_add.trans le_self_add))
  by_cases li : z.1.1.Lied g
  · rw [if_pos (show false = false ∧ z.1.1.Lied g ∧ _ from ⟨rfl, li, cap⟩)]; exact one.trans (le_add_self.trans le_self_add)
  refine le_trans ?_ le_add_self
  refine le_trans ?_ (single_le_sum (f := fun C => if false = false ∧ ¬ z.1.1.Split ∧ ¬ z.1.1.Lied g ∧ z.1.1.fallen = C then realPay g o z.1.1 else 0)
    (fun _ _ => zero_le) (mem_filter.2 ⟨mem_univ _, hz.2⟩))
  rw [if_pos ⟨rfl, sp, li, rfl⟩]
theorem fall_terms : ((G.maxRuns : ℝ≥0∞) * G.sets * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) + G.maxRuns * G.sets / 2 ^ 335 +
    G.maxRuns / 2 ^ 168).toReal ≤ fallError G := by
  have h5 : (2 : ℝ) ^ (-329.2 : ℝ) = 2 ^ (-329 : ℝ) * 2 ^ (-0.2 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hs : (2 : ℝ) ^ (-0.2 : ℝ) ≤ 63 / 64 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hp : (2 : ℝ) ^ (-329 : ℝ) = 1 / 2 ^ 329 := by
    rw [Real.rpow_neg (by norm_num), show ((329 : ℝ)) = ((329 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have e0 : (0 : ℝ) ≤ 2 ^ (-329.2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨by finiteness, ENNReal.div_ne_top (by finiteness) (by positivity)⟩)
    (ENNReal.div_ne_top (by finiteness) (by positivity)), ENNReal.toReal_add (by finiteness) (ENNReal.div_ne_top (by finiteness) (by positivity))]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal e0, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [h5, hp]
  unfold fallError
  have n0 : (0 : ℝ) ≤ G.maxRuns * G.sets := by positivity
  have : (G.maxRuns : ℝ) * G.sets / 2 ^ 335 ≤ G.maxRuns * G.sets / 2 ^ 329 * (1 / 64) := by
    rw [div_mul_eq_mul_div, mul_div_assoc _ (1 / 64 : ℝ), div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by norm_num) n0
  nlinarith [div_nonneg n0 (show (0 : ℝ) ≤ 2 ^ 329 by positivity)]

theorem simulatedFalls (h : AllSteps) : SimulatedFalls := by
  intro G A fit
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set d : ℝ≥0∞ := (G.maxRuns : ℝ≥0∞) * G.sets * .ofReal (2 ^ (-329.2 : ℝ)) + G.maxRuns * G.sets / 2 ^ 335 +
    G.maxRuns / 2 ^ 168 with hd
  have fix (g : Oracles) : fixed g ((gameFalls (Stand.wins true)).play A) true ≤
      ENNReal.ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulatorFalls G).run A)) true +
        fixed g (pure false : X Bool) true + d := by
    refine (endsFalls G g A).1.trans_le ((real_parts g (A ())).trans ?_)
    rw [fixed_pure, PMF.pure_apply, if_neg (by decide), add_zero]
    refine le_trans (add_le_add (add_le_add (add_le_add (h.checks G Win g _ fit) (h.splits G Win g _ fit)) (h.lies G Win g _ fit)) ?_) (add_comm ..).le
    refine (sum_le_sum fun C hC => one_set g h fit (mem_filter.1 hC).2 _).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_right ((told_sum g _ h.more fit).trans (endsFalls G g A).2) _
  have l := lazy_le Ora.law _ _ _ _ d fix
  rw [chance_eq, chance_eq]
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have lf : lazy Ora.law (pure false : X Bool) (fun _ => none) true = 0 := by
    rw [show (pure false : X Bool) = .ret false from rfl, lazy_ret, PMF.pure_apply, if_neg (by decide)]
  rw [lf, add_zero] at l
  have dt : d ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨by finiteness, ENNReal.div_ne_top (by finiteness) (by positivity)⟩,
    ENNReal.div_ne_top (by finiteness) (by positivity)⟩
  have m := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := samplerFactor G)) (PMF.apply_ne_top (lazy Ora.law
    ((idealGame G.caps).play ((simulatorFalls G).run A)) fun _ => none) true)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m, dt⟩) l
  rw [ENNReal.toReal_add m dt, ENNReal.toReal_mul, ENNReal.toReal_ofReal r0] at this
  refine this.trans ?_
  rw [add_comm]
  exact add_le_add fall_terms le_rfl
end MoulinHelped.Adaptive
