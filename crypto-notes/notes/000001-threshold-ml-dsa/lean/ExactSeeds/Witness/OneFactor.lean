import ExactSeeds.Witness.One
/-! # Control: the factor for overflows is needed

If the low part overflows at its first near place, a true attempt shows a mark at the first test with chance about 0.95. The
simulated attempt shows a stock signature with chance about 0.195, and then no mark. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common Common.Regularity Online Proof Proof.One
open LowerBounds.Exact (law fixedHash Plain law_bind law_pure law_sample pr muOf cAt allFail allFail_true draw_law roundOf)
open scoped BigOperators ENNReal

/-- A sorting with a slot for each place. It never overflows. -/
def roomy (n : ℕ) : Sorting n := ⟨n * 256 + 1, Nat.succ_pos _, fun S => n * 256 + 1 < #S, fun _ h => h⟩
theorem roomy_fits (n : ℕ) (S : Finset (Fin (n * 256))) : ¬ (roomy n).Over S :=
  not_lt.2 (((card_le_univ S).trans_eq (Fintype.card_fin _)).trans (Nat.le_succ _))
theorem roomy_rate (n : ℕ) (r : ℝ) : (roomy n).rate r = 0 :=
  sum_eq_zero fun S hS => absurd (mem_filter.1 hS).2 (roomy_fits n S)
/-- A sorting that overflows at the first near place. -/
def tight (n : ℕ) : Sorting n := ⟨1, one_pos, fun S => S ≠ ∅, fun S h e => by simp [e] at h⟩
theorem tight_rate (n : ℕ) (r : ℝ) : (tight n).rate r = 1 - (1 - r) ^ (n * 256) := by
  have h := always_rate n r
  rw [Sorting.rate, filter_true_of_mem (p := (always n).Over) fun _ _ => trivial,
    ← add_sum_erase _ _ (mem_univ ∅), card_empty, pow_zero, one_mul, Nat.sub_zero] at h
  rw [eq_sub_iff_add_eq']
  refine Eq.trans (congrArg _ (sum_congr (Finset.ext fun S => ?_) fun _ _ => rfl)) h
  rw [mem_filter_univ, mem_erase, and_iff_left (mem_univ S)]
  rfl
/-- The low part overflows at its first near place, and the nonce never overflows. -/
def tightLow : Setting := ⟨⟨tight 6, roomy 3, roomy 2⟩, 1, false⟩
theorem tightLow_delta : tightLow.σ.delta < 1 := by
  simp only [tightLow, Slots.delta, tight_rate, roomy_rate, add_zero]
  exact sub_lt_self _ (pow_pos (by norm_num) _)

/-- The driver that starts an attempt, gives it a message and outputs the answer of the first test. -/
def firstTest (msg : Bytes) : Driver (Option (Option (Leak 6))) :=
  .ask (.inr (.attempt none)) fun _ => .ask (.inr (.top 0 msg)) fun _ => .ask (.inr (.low 0 none)) fun o => .ret o
theorem firstTest_starts (msg : Bytes) : (firstTest msg).Starts 1 :=
  ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩
theorem firstTest_value {δ : Type} (S : Setting) (core : PlainCore δ) (msg : Bytes) (g : Option (Option (Leak 6)) → ℝ≥0∞) :
    value S core (firstTest msg) (fun x _ => g x) = mean (law (core.make 0 none)) fun h =>
      mean (law (core.top h msg)) fun x => mean (law (core.low x.2 none)) fun o => g (some o) := by
  show mean (law ((core.make 0 none >>= fun h => pure (some (), (⟨[⟨h, .ready, []⟩], []⟩ : State δ))) >>= _)) _ = _
  simp only [law_bind, law_pure, mean_bind, mean_pure]
  refine mean_congr _ fun h _ => ?_
  show mean (law ((core.top h msg >>= fun x => pure (some x.1, _)) >>= _)) _ = _
  simp only [law_bind, law_pure, mean_bind, mean_pure]
  refine mean_congr _ fun x _ => ?_
  show mean (law ((core.low x.2 none >>= fun o => pure (some o, _)) >>= _)) _ = _
  simp only [law_bind, law_pure, mean_bind, mean_pure]
  refine mean_congr _ fun o _ => ?_
  show mean (law (pure _)) _ = _
  rw [law_pure, mean_pure]

set_option exponentiation.threshold 2000 in
theorem factor_numbers : ((8374128 : ℝ) / 8380417) ^ 1536 * (1 - 631 / 523383) ^ (6 * 256) ≤ 0.05 ∧
    (0.195 : ℝ) ≤ (8374128 / 8380417) ^ 1536 * (1048183 / 1048576) ^ (5 * 256) := by norm_num

/-- The first test shows nothing with chance at most 0.05 and the distance of the finer view. -/
theorem real_clear (B : ℕ) (A : Mat) :
    mean (realDraw A) (fun x => ind ((tight 6).Clear (leakW x.2 0))) ≤ .ofReal 0.05 + .ofReal (wide B A) := by
  have h := (mean_wide (B := B) A (D := fun _ _ => ∅) (fun _ _ => Nat.zero_le _)
    (fun x _ => ind ((tight 6).Clear (leakW x.2 0))) (fun _ _ => ind_le_one _)
    fun x m x' m' e => by rw [leakW_of_finer e]).1
  simp only [mean_const] at h
  refine h.trans (add_le_add ?_ le_rfl)
  have parts : mean (unif (Vec 6 Fq)) (fun w => ind ((tight 6).Clear (leakW w 0))) +
      mean (unif (Vec 6 Fq)) (fun w => ind (AllPass (leakW w 0) ∧ (tight 6).Over (near (leakW w 0)))) =
      mean (unif (Vec 6 Fq)) fun w => ind (AllPass (leakW w 0)) := by
    rw [← mean_add]
    refine congrArg _ (funext fun w => ?_)
    by_cases o : (tight 6).Over (near (leakW w 0))
    · rw [ind_neg fun c : (tight 6).Clear _ => c.1 o, zero_add, ind_congr (and_iff_left o)]
    · rw [ind_neg fun c : _ ∧ _ => o c.2, add_zero]
      exact ind_congr (and_iff_right o)
  rw [low_over lowOver, low_pass lowOver, tight_rate] at parts
  rw [mean_middle']
  simp only [mean_const]
  have n := factor_numbers.1
  have u0 : (0 : ℝ) ≤ (8374128 / 8380417) ^ 1536 := pow_nonneg (by norm_num) _
  have v1 : ((1 : ℝ) - 631 / 523383) ^ (6 * 256) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  generalize ((8374128 : ℝ) / 8380417) ^ 1536 = u at *
  generalize ((1 : ℝ) - 631 / 523383) ^ (6 * 256) = v at *
  refine ENNReal.le_of_add_le_add_right (a := .ofReal (u * (1 - v))) ENNReal.ofReal_ne_top ?_
  rw [parts, ← ENNReal.ofReal_add (by norm_num) (mul_nonneg u0 (sub_nonneg.2 v1))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Under the zero key a stock pass signs with chance at least 0.195, less the distance of the finer view. -/
theorem stock_often (H : Bytes → Out) (A : Mat) (mu : Bytes) : ENNReal.ofReal 0.195 ≤
    (mean (law (Stock.attempt (fixedHash H) 55 A 0 mu)) fun o => o.elim 0 fun _ => 1) + .ofReal (wide tightLow.B A) := by
  let S : Setting := ⟨⟨roomy 6, roomy 3, roomy 2⟩, 1, false⟩
  have k (n : ℕ) : size (0 : Vec n ℤ) ≤ 4 := by simp [size]
  have r1 := goodWide_of lowTest H S A 0 mu (fun _ => 1) (k 6) fun _ => le_rfl
  have r2 := stockPass_of lowTest countRule exact split H S A 0 mu (fun _ => 1) (k 5) (k 6)
  refine le_trans ?_ (r1.trans (add_le_add r2 le_rfl))
  refine (ENNReal.ofReal_le_ofReal factor_numbers.2).trans ?_
  rw [ENNReal.ofReal_mul (pow_nonneg (by norm_num) _), ← low_pass lowOver, ← nonce_pass middleNonce 5, ← middle_both]
  refine ENNReal.tsum_le_tsum fun x => mul_le_mul_right ((ind_mono fun h => ?_).trans_eq (mul_one _).symm) _
  have eW (w1 : Tops) : shiftW H 0 mu w1 = 0 := Common.scale_zero _
  have eY (w1 : Tops) : shiftY H 0 mu w1 = 0 := Common.scale_zero _
  have t0 : low (image A 0) = 0 := by
    have z (n : ℕ) : modq (0 : Vec n ℤ) = 0 := funext fun _ => Int.cast_zero
    rw [Common.image, Prod.fst_zero, Prod.snd_zero, z, z, Common.app_zero, add_zero]
    funext i
    rw [low_form, Pi.zero_apply, ZMod.val_zero]
    rfl
  have c := (One.clear_iff S.σ _ _).2 ⟨h, fun o => o.elim (roomy_fits 6 _) fun o => o.elim (roomy_fits 3 _) (roomy_fits 2 _)⟩
  refine ⟨eW _ ▸ c.1, eY _ ▸ c.2, ?_⟩
  rw [Few, eW, t0, Common.scale_zero, filter_eq_empty_iff.2 fun i _ => ?_]
  · exact Nat.zero_le _
  · have := pass_range lowTest (e := 0) (fun _ => by simp) h.1 i
    simp only [Hints, Pi.zero_apply]
    split_ifs <;> omega

set_option exponentiation.threshold 500 in
/-- Control: the factor is needed. For a sorting with `δ < 1` and some matrix, a driver that looks at the first test tells the
true answers from the simulated ones by more than the added terms. -/
theorem factor_needed : tightLow.σ.delta < 1 ∧ ∃ A : Mat, ∀ (H : Bytes → Out) (rho : Rho) (msg : Bytes),
    let g : Option (Option (Leak 6)) → Log → ℝ≥0∞ := fun x _ => ind (x ≠ some none)
    value tightLow (signed H tightLow 0 (rho, A) 0) (firstTest msg) g + oneTerm tightLow A <
      value tightLow (detached H tightLow (rho, A) 0) (firstTest msg) g := by
  obtain ⟨A, hA⟩ := one_message_small
  refine ⟨tightLow_delta, A, fun H rho msg => ?_⟩
  intro g
  have term : oneTerm tightLow A ≤ .ofReal 0.001 := (hA 1 (by norm_num) false).2.2.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  have w : ENNReal.ofReal (wide tightLow.B A) ≤ .ofReal 0.001 := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) term
    have := wide_nonneg tightLow.B A
    have := Common.Regularity.Main.meanFine.1 A
    have : (0 : ℝ) ≤ 1 / 2 ^ 299 := by norm_num
    linarith
  have real : value tightLow (detached H tightLow (rho, A) 0) (firstTest msg) g +
      mean (realDraw A) (fun x => ind ((tight 6).Clear (leakW x.2 0))) = 1 := by
    rw [firstTest_value _ _ msg fun x => ind (x ≠ some none), mean_make, mean_real, ← mean_add]
    refine (mean_congr _ fun y _ => ?_).trans (mean_const _ 1)
    show mean (law (pure (tops (A.app (modq y)), (⟨y, _, _⟩ : Online.Truth)))) _ + _ = _
    simp only [law_pure, mean_pure, detached, real, Prod.snd_zero, Common.scale_zero, true_and]
    by_cases c : (tight 6).Clear (leakW (A.app (modq y)) 0) <;> simp [tightLow, c, ind]
  have sim : value tightLow (signed H tightLow 0 (rho, A) 0) (firstTest msg) g +
      (mean (law ((signed H tightLow 0 (rho, A) 0).top .blank msg)) fun x => ind (x.2.low = none)) = 1 := by
    rw [firstTest_value _ _ msg fun x => ind (x ≠ some none),
      show (signed H tightLow 0 (rho, A) 0).make 0 none = pure .blank from rfl, law_pure, mean_pure, ← mean_add]
    refine (mean_congr _ fun x _ => ?_).trans (mean_const _ 1)
    rw [show (signed H tightLow 0 (rho, A) 0).low x.2 none = pure x.2.low by simp only [signed, simulated, if_true], law_pure, mean_pure]
    by_cases c : x.2.low = none <;> simp [c, ind]
  have often : ENNReal.ofReal 0.99 * .ofReal 0.194 ≤
      mean (law ((signed H tightLow 0 (rho, A) 0).top .blank msg)) fun x => ind (x.2.low = none) := by
    rw [mean_top H tightLow 0 (rho, A) 0 msg .blank fun p => ind (p.low = none)]
    obtain ⟨τ, -, τ1, hc⟩ := draw_law (L := 0) (allFail_true H (image A 0) (muOf H (rho, A) (image A 0) msg)) 300
    have p := (stock_often H A (muOf H (rho, A) (image A 0) msg)).trans (add_le_add le_rfl w)
    rw [show (0.195 : ℝ) = 0.194 + 0.001 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top] at p
    rw [zero_add, sum_range_one, pow_zero, mul_one, pr] at hc
    have c := (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).2
      (hc.ge.trans' (show (0.99 : ℝ) ≤ 1 - τ by linarith [τ1.trans (show (1 / 2 ^ 300 : ℝ) ≤ 0.01 by norm_num)]))
    refine (mul_le_mul' c p).trans ?_
    rw [← mean_ind_eq, ← mean_mul_const]
    refine mean_mono _ fun z _ => ?_
    by_cases e : z = some true
    · rw [ind_pos e, one_mul, if_pos e, mean_first, zero_add, sum_range_one, pow_zero, one_mul]
      refine le_add_left (mean_mono _ fun o _ => ?_)
      cases o
      · exact le_rfl
      · exact (ind_pos rfl).ge
    · rw [ind_neg e, zero_mul]
      exact zero_le
  have seldom := (real_clear tightLow.B A).trans (add_le_add le_rfl w)
  generalize value tightLow (signed H tightLow 0 (rho, A) 0) (firstTest msg) g = x at sim ⊢
  generalize value tightLow (detached H tightLow (rho, A) 0) (firstTest msg) g = y at real ⊢
  have hx : x + .ofReal 0.99 * .ofReal 0.194 ≤ 1 := (add_le_add le_rfl often).trans_eq sim
  have hy : 1 ≤ y + (.ofReal 0.05 + .ofReal 0.001) := real.ge.trans (add_le_add le_rfl seldom)
  refine (add_le_add le_rfl term).trans_lt (lt_of_add_lt_add_right (a := .ofReal 0.05 + .ofReal 0.001) ?_)
  refine lt_of_lt_of_le ?_ (hx.trans hy)
  rw [add_assoc, ENNReal.add_lt_add_iff_left (ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hx)),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num
end ExactSeeds.Witness
