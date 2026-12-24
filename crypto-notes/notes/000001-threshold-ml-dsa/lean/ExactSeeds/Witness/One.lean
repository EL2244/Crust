import ExactSeeds.Proof.One
import ExactSeeds.Proof.Delta
import ExactSeeds.Witness.Wide
/-! # Witnesses for the bound on one message

At the design's slots the premises hold, and for some matrix the factor is near 1 and the added terms are small. The terms on
the matrix and the premise on overflows cannot be dropped. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common Common.Regularity Online Proof Proof.One
open LowerBounds.Exact (law fixedHash Plain law_bind law_pure law_sample pr pr_nonneg muOf cAt)
open scoped BigOperators ENNReal

theorem design_theta (f : ℕ) (carry : Bool) :
    design.delta < 1 ∧ Setting.theta ⟨design, f, carry⟩ ≤ 1 + 1 / 2 ^ 70 := by
  obtain ⟨d0, d1⟩ := designDelta
  have small : design.delta ≤ 1 / 10 := d1.trans (by norm_num)
  refine ⟨by linarith, ?_⟩
  rw [Setting.theta, div_le_iff₀ (by linarith)]
  nlinarith

set_option exponentiation.threshold 500 in
/-- At the design's slots, with at most twelve corrupt parties, the premise on overflows holds, the factor is at most
`1 + 2^-70`, and for some matrix the added terms are at most `2^-217`. -/
theorem one_message_small : ∃ A : Mat, ∀ f ≤ 12, ∀ carry : Bool, let S : Setting := ⟨design, f, carry⟩
    S.σ.delta < 1 ∧ S.theta ≤ 1 + 1 / 2 ^ 70 ∧ oneTerm S A ≤ .ofReal (1 / 2 ^ 217) := by
  have both : 𝔼 A, (fine A + Wide.bound A) ≤ 1 / 2 ^ 395 + 1 / 2 ^ 220 := by
    rw [expect_add_distrib]
    exact add_le_add Common.Regularity.Main.meanFine.2 Wide.meanBound
  obtain ⟨A, hA⟩ := exists_le_of_mean both
  refine ⟨A, fun f hf carry => ⟨(design_theta f carry).1, (design_theta f carry).2, ENNReal.ofReal_le_ofReal ?_⟩⟩
  have w := Wide.near ((f + 1) * 1023) (by omega) A
  have w0 := wide_nonneg ((f + 1) * 1023) A
  have f0 := Common.Regularity.Main.meanFine.1 A
  have n : (3 * (1 / 2 ^ 395 + 1 / 2 ^ 220) + 1 / 2 ^ 299 : ℝ) ≤ 1 / 2 ^ 217 := by norm_num
  show fine A / 2 + 3 * wide ((f + 1) * 1023) A + 1 / 2 ^ 299 ≤ _
  generalize (1 / 2 ^ 395 + 1 / 2 ^ 220 : ℝ) = c at hA n
  generalize (1 / 2 ^ 299 : ℝ) = c' at n ⊢
  generalize (1 / 2 ^ 217 : ℝ) = c'' at n ⊢
  linarith

/-- The driver that starts an attempt, gives it a message and outputs the high bits. -/
def look (msg : Bytes) : Driver (Option Tops) :=
  .ask (.inr (.attempt none)) fun _ => .ask (.inr (.top 0 msg)) fun w => .ret w
theorem look_starts (msg : Bytes) : (look msg).Starts 1 := ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
theorem look_value {δ : Type} (S : Setting) (core : PlainCore δ) (msg : Bytes) (g : Option Tops → ℝ≥0∞) :
    value S core (look msg) (fun x _ => g x) =
      mean (law (core.make 0 none)) fun h => mean (law (core.top h msg)) fun x => g (some x.1) := by
  show mean (law ((core.make 0 none >>= fun h => pure (some (), (⟨[⟨h, .ready, []⟩], []⟩ : State δ))) >>= _)) _ = _
  simp only [law_bind, law_pure, mean_bind, mean_pure]
  refine mean_congr _ fun h _ => ?_
  show mean (law ((core.top h msg >>= fun x => pure (some x.1, _)) >>= _)) _ = _
  simp only [law_bind, law_pure, mean_bind, mean_pure]
  refine mean_congr _ fun x _ => ?_
  show mean (law (pure _)) _ = _
  rw [law_pure, mean_pure]

theorem mean_coord {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (i : ι) (g : β → ℝ≥0∞) :
    mean (unif (ι → β)) (fun w => g (w i)) = mean (unif β) g := by
  rw [← mean_unif_congr (Equiv.funSplitAt i β).symm, mean_unif_prod]
  simp

theorem mean_count {β : Type} [Fintype β] [Nonempty β] (P : β → Prop) (T : Finset β) (hT : ∀ x, x ∈ T ↔ P x) {n : ℕ}
    (h : #T ≤ n) : mean (unif β) (fun x => ind (P x)) ≤ n / Fintype.card β := by
  refine le_trans (le_of_eq (mean_congr _ fun x _ => ind_congr (hT x).symm)) (mean_unif_set (T : Set β) n ?_)
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast h

theorem top_rare (α : ZMod 16) : mean (unif Fq) (fun x => ind (top x = α)) ≤ .ofReal (1 / 15) := by
  refine (mean_count (fun x : Fq => top x = α) _ (fun _ => mem_filter_univ _) (card_cell_le α)).trans ?_
  rw [card_Fq, ENNReal.div_le_iff (by norm_num) (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 8380417,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem tops_rare (a : Tops) : mean middleDraw (fun x => ind (tops x.2 = a)) ≤ .ofReal (1 / 15) := by
  obtain ⟨k⟩ : Nonempty (Fin (6 * 256)) := ⟨⟨0, by norm_num⟩⟩
  have one : mean (unif (Vec 6 Fq)) (fun w => ind (top (w k) = a k)) ≤ .ofReal (1 / 15) :=
    (mean_coord k fun x : Fq => ind (top x = a k)).trans_le (top_rare (a k))
  have all : mean (unif (Vec 6 Fq)) (fun w => ind (tops w = a)) ≤ mean (unif (Vec 6 Fq)) fun w => ind (top (w k) = a k) :=
    ENNReal.tsum_le_tsum fun w => mul_le_mul_right (ind_mono fun e => congrFun e k) _
  rw [mean_middle']
  simp only [mean_const]
  exact all.trans one

/-- A refused view has given high bits with chance at most a quarter. -/
theorem refused_rare (H : Bytes → Out) (S : Setting) (t : Vec 6 Fq) (mu : Bytes) (a : Tops) :
    mean (law (firstSome (refusedRound (fixedHash H) S t mu) 420))
      (fun o => o.elim (ind (Plan.blank.w1 = a)) fun p => ind (p.w1 = a)) ≤ .ofReal (1 / 4) := by
  have low := (total H S t mu).1
  have round := roundForm H S t mu fun p => ind (p.w1 = a)
  have few : mean middleDraw (refusedMass S t (cAt H mu) fun p => ind (p.w1 = a)) ≤ 2 * .ofReal (1 / 15) := by
    refine le_trans (mean_mono _ fun x _ => ?_) ((mean_mul _ _ _).trans_le (mul_le_mul_right (tops_rare a) 2))
    rw [two_mul]
    exact add_le_add (mul_le_of_le_one_left' (ind_le_one _)) (mul_le_of_le_one_left' (ind_le_one _))
  rw [← round, ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top] at few
  rw [← roundForm] at low
  generalize refusedRound (fixedHash H) S t mu = rr at low few ⊢
  have one : (mean (law rr) fun o => o.elim 0 fun _ => 1) ≠ ⊤ := mean_ne_top _ (elim_le_one zero_le_one fun _ => le_rfl)
  have low' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top one) low
  rw [ENNReal.toReal_mul, toReal_some, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by norm_num)] at low'
  have few' := ENNReal.toReal_le_of_le_ofReal (by norm_num) few
  rw [ENNReal.le_ofReal_iff_toReal_le (mean_ne_top _ (elim_le_one (ind_le_one _) fun _ => ind_le_one _)) (by norm_num),
    toReal_first _ _ (ind_le_one _) fun _ => ind_le_one _]
  have n0 := pr_nonneg rr none
  have b : (ind (Plan.blank.w1 = a)).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ind_le_one _)
  have p1 : pr rr none ^ 420 ≤ 0.6 ^ 5 :=
    (pow_le_pow_of_le_one n0 (by linarith) (by norm_num)).trans (pow_le_pow_left₀ n0 (by linarith) 5)
  have p0 : 0 ≤ pr rr none ^ 420 := pow_nonneg n0 _
  have geo := mul_neg_geom_sum (pr rr none) 420
  have s0 : 0 ≤ ∑ j ∈ range 420, pr rr none ^ j := sum_nonneg fun _ _ => pow_nonneg n0 _
  generalize pr rr none ^ 420 = x at *
  generalize ∑ j ∈ range 420, pr rr none ^ j = y at *
  have y1 : y ≤ 2.5 := by nlinarith
  nlinarith [mul_le_mul y1 few' ENNReal.toReal_nonneg (by norm_num), mul_le_mul p1 b ENNReal.toReal_nonneg (by norm_num)]

set_option exponentiation.threshold 2000 in
theorem pass_number : ((1048183 : ℝ) / 1048576) ^ (5 * 256) ≤ 0.62 := by norm_num

/-- Under the zero key a stock pass signs with chance at most 0.62. -/
theorem stock_rare (H : Bytes → Out) (A : Mat) (mu : Bytes) :
    mean (law (Stock.attempt (fixedHash H) 55 A 0 mu)) (fun o => ind (o ≠ none)) ≤ .ofReal 0.62 := by
  refine le_trans ?_ ((nonce_pass middleNonce 5).trans_le (ENNReal.ofReal_le_ofReal pass_number))
  rw [split, law_bind, law_sample, mean_bind]
  refine mean_mono _ fun y hy => ?_
  simp only [pass, challengeOf, fixedHash, LowerBounds.Exact.prog_pure_bind, law_pure, mean_pure]
  refine ind_mono fun h i => ?_
  have z := (ite_ne_right_iff.1 h).1.1
  have r := nonce_range hy i
  rw [Common.size_lt_iff (by norm_num)] at z
  have zi := z i
  simp only [Prod.fst_zero, show modq (0 : Vec 5 ℤ) = 0 from funext fun _ => Int.cast_zero, Common.scale_zero, add_zero,
    centred, modq] at zi
  rw [centred_of rfl (by omega) (by omega)] at zi
  refine fun c => (nonceTest (y i) 0 r.1 r.2 (by norm_num)).1 c ?_
  rw [add_zero, abs_lt]
  omega

set_option exponentiation.threshold 500 in
/-- Control: the terms on the matrix are needed. At the zero matrix and the design's slots, a driver that only looks at the
high bits tells the true answers from the simulated ones by more than the factor and `2^-299`. -/
theorem matrix_terms_needed (H : Bytes → Out) (f : ℕ) (carry : Bool) (rho : Rho) (msg : Bytes) :
    let S : Setting := ⟨design, f, carry⟩
    let g : Option Tops → Log → ℝ≥0∞ := fun x _ => ind (x = some (tops 0))
    .ofReal S.theta * (value S (signed H S 0 (rho, 0) 0) (look msg) g + .ofReal (1 / 2 ^ 299)) <
      value S (detached H S (rho, 0) 0) (look msg) g := by
  intro S g
  have real : value S (detached H S (rho, 0) 0) (look msg) g = 1 := by
    rw [look_value S _ msg fun x => ind (x = some (tops 0)), mean_make]
    refine (mean_congr _ fun y _ => ?_).trans (mean_const _ 1)
    show mean (law (pure (tops (Mat.app 0 (modq y)), _))) _ = _
    rw [law_pure, mean_pure, zero_app]
    exact ind_pos rfl
  have sim : value S (signed H S 0 (rho, 0) 0) (look msg) g ≤ .ofReal (1 / 4) + .ofReal 0.62 := by
    rw [look_value S _ msg fun x => ind (x = some (tops 0)),
      show (signed H S 0 (rho, 0) 0).make 0 none = pure .blank from rfl, law_pure, mean_pure, top_signed]
    simp only [Option.some.injEq]
    rw [mean_top H S 0 (rho, 0) 0 msg .blank fun p => ind (p.w1 = tops 0)]
    have F := refused_rare H S (image 0 0) (muOf H (rho, 0) (image 0 0) msg) (tops 0)
    refine mean_le _ fun z _ => ?_
    split_ifs
    · rw [mean_first, zero_add, pow_one, sum_range_one, pow_zero, one_mul]
      refine add_le_add ((mul_le_of_le_one_left' (PMF.coe_le_one _ _)).trans F) (le_trans (mean_mono _ fun o _ => ?_)
        (stock_rare H 0 _))
      cases o
      · exact zero_le
      · exact (ind_le_one _).trans_eq (ind_pos (Option.some_ne_none _)).symm
    · exact F.trans le_self_add
  have cap : (1 / 2 ^ 299 : ℝ) ≤ 0.01 := by norm_num
  rw [real]
  calc _ ≤ ENNReal.ofReal 1.1 * (.ofReal (1 / 4) + .ofReal 0.62 + .ofReal 0.01) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal ((design_theta f carry).2.trans (by norm_num)))
          (add_le_add sim (ENNReal.ofReal_le_ofReal cap))
    _ < 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_lt_one]
        norm_num

/-- Control: the premise `δ < 1` is needed. If every part overflows, the factor is negative and the bound fails. -/
theorem overflow_premise_needed (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) :
    let S : Setting := ⟨⟨always 6, always 3, always 2⟩, 0, false⟩
    .ofReal S.theta * (value S (signed H S L a s) (.ret ()) (fun _ _ => 1) + oneTerm S a.2) <
      value S (detached H S a s) (.ret ()) fun _ _ => 1 := by
  intro S
  have t : S.theta ≤ 0 := by simp only [S, Setting.theta, Slots.delta, always_rate]; norm_num
  rw [ENNReal.ofReal_eq_zero.2 t, zero_mul, value, mean_const]
  exact zero_lt_one
end ExactSeeds.Witness
