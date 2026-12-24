import ExactSeeds.Filter.Proof.Game
import ExactSeeds.Filter.Proof.Short
import ExactSeeds.Proof.FurtherSizes
import ExactSeeds.Proof.GuessLaw
/-! # The tie to the stock pass, the distribution of a release, and the sizes -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset ExactSeeds.Proof
open Common hiding law
open Common.Regularity (fine)
open Online (Setting Log)
open ExactSeeds.Proof.One (Draw lowPart shiftW shiftY sigOn KeyGood)
open ExactSeeds.Proof.Detach (law_serve)
open LowerBounds.Exact (law Plain fixedHash cAt law_bind law_pure law_map law_sample law_sample_bind)
open scoped BigOperators ENNReal
attribute [local irreducible] Banded doubt sampleInBall scale leakW leakY
variable (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes) (named : Named S.f)

theorem sig_viewOn {S : Setting} {t c} {named : Named S.f} {eW eY sig} {z : Draw × Gate} : (viewOn S t c named eW eY sig z).sig =
    if AllPass (leakW z.1.2 (eW (tops z.1.2))) ∧ S.σ.ClearY (leakY z.1.1 (eY (tops z.1.2))) ∧
      Few t (tops z.1.2) (c (tops z.1.2)) (lowPart z.1.2 (eW (tops z.1.2))) then some (sig z.1) else none := by
  unfold viewOn
  dsimp only
  generalize AllPass _ = p₁
  generalize S.σ.ClearY _ = p₂
  generalize Few _ _ _ _ = p₃
  by_cases p₁ <;> by_cases p₂ <;> by_cases p₃ <;> simp [View.sig, openAt, *]
variable {s} {ρ : Row}
theorem sig_plain (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) {y : Vec 5 ℤ} (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) (hk : Kept S.σ.low ρ.r (A.app (modq y)))
    (m : Gate) : (keyView S named H A s mu ((y, A.app (modq y)), m)).sig =
      if S.σ.Over (leakW (A.app (modq y)) 0) (leakY y 0) then none else passValue H A s mu y := by
  have hx := exact H S.σ 0 A s mu y 0 k1 k2 hy fun _ => ⟨le_rfl, le_rfl⟩
  rw [pass_value, ← apply_ite pure] at hx
  refine Eq.trans ?_ (Prog.ret.inj hx)
  have no : ¬ S.σ.low.Over (near (leakW (A.app (modq y)) (shiftW H s mu (tops (A.app (modq y)))))) := near_leakW _ 0 _ ▸ hk.2.2
  have rel (p : AllPass (leakW (A.app (modq y)) (shiftW H s mu (tops (A.app (modq y)))))) := countRule 0 (tops (A.app (modq y)))
    (scale (cAt H mu (tops (A.app (modq y)))) (low (image A s))) _ 0 (One.lowPart_range lowTest (abs_shift _ k2) p) (fun _ => ⟨le_rfl, le_rfl⟩)
      fun k => Common.Regularity.abs_scale_low _ _ k
  exact sig_viewOn.trans (if_congr ⟨fun ⟨p, q, f⟩ => ⟨⟨no, p⟩, q, (rel p).2 f⟩, fun ⟨p, q, f⟩ => ⟨p.2, q, (rel p.2).1 f⟩⟩ rfl rfl)
theorem val_next {α : Type} {hand see φ y msg o n l} (k : Option Piece → Driver S α) :
    Detach.val (step S ρ A hand see) φ (.ask (.inr (.next 0)) k) ⟨[(y, .shown msg o n)], l⟩ = Detach.val (step S ρ A hand see) φ (k (o.piece n))
      ((o.piece n).elim ⟨[(y, .shown msg o n)], l⟩ fun p => ⟨[(y, .shown msg o (n + 1))], lines msg p ++ l⟩) := by
  rw [Detach.val_ask, step_act S ρ A _ _ rfl rfl rfl, act, PMF.pure_map, mean_pure]
  cases o.piece n <;> rfl
theorem tie : Tie := fun H S ρ a s named k1 k2 => by
  refine ⟨fun mu y hy hk => ?_, fun msg => ?_⟩
  · rw [law_map, law_plain, PMF.map_comp, pass_value, law_pure]
    simp only [Function.comp_def, sig_plain H S a.2 mu named k1 k2 hy hk]
    split_ifs <;> exact PMF.map_const _ _
  · intro see
    rw [law_map, law_serve]
    simp only [host_law]
    refine ext_mean fun g => ?_
    rw [mean_map, mean_bind]
    change Detach.val _ (fun r : Option Sig × State => g r.1) (.ask (Sum.inr (Ask.attempt none)) _ : Driver S _) _ = _
    rw [Detach.val_ask, step_new, made_short, mean_map]
    refine congrArg _ (funext fun y => ?_)
    change Detach.val _ _ (.ask (Sum.inr (Ask.top 0 msg named)) _ : Driver S _) _ = _
    rw [Detach.val_ask]
    split_ifs with c
    · rw [step_top (y := y) _ _ _ _ _ (by simp [add, first, drop, c]), mean_map, law_map, mean_map]
      refine congrArg _ (funext fun ⟨t, o⟩ => ?_)
      rcases o with _ | _ | _ <;> exact (val_next S _ _).trans ((val_next S _ _).trans ((val_next S _ _).trans ((val_next S _ _).trans (Detach.val_ret ..))))
    · have e (x : Ask S.f) (hx : isAttempt (.inr x) = false) (hn : Proof.named x = some 0) (hs : ∀ i, x ≠ .spoil i) (see : See S) :
          step S ρ a.2 (fun y => pure (keptOf y)) see (.inr x) (add ⟨[], []⟩ (first S ρ a.2 y)) = .pure (refusal x, add ⟨[], []⟩ (first S ρ a.2 y)) := by
        have g : (add ⟨[], []⟩ (first S ρ a.2 y)).attempts[0]? = some (y, .dropped) := by simp [add, first, drop, c]
        rw [step_act _ _ _ _ _ hx hn g]
        cases x <;> first | exact absurd rfl (hs _) | simp only [act, PMF.pure_map, put_self _ _ g]
      have nx {α : Type} (φ see) (k : Option Piece → Driver S α) : Detach.val (step S ρ a.2 (fun y => pure (keptOf y)) see) φ (.ask (.inr (.next 0)) k)
          (add ⟨[], []⟩ (first S ρ a.2 y)) = Detach.val (step S ρ a.2 (fun y => pure (keptOf y)) see) φ (k none) (add ⟨[], []⟩ (first S ρ a.2 y)) := by
        rw [Detach.val_ask, e (.next 0) rfl rfl nofun, mean_pure]; rfl
      rw [e (.top 0 msg named) rfl rfl nofun, mean_pure, mean_pure']
      exact (nx _ _ _).trans ((nx _ _ _).trans ((nx _ _ _).trans ((nx _ _ _).trans (Detach.val_ret ..))))

theorem odds_cells (E : Tops → Draw → Prop) : odds (fun z => E (tops z.2) z) = ∑ a, odds fun z => tops z.2 = a ∧ E a z := by
  simp only [show ∀ E, odds E = pr middleDraw E from fun _ => rfl, pr_eq]
  rw [← ENNReal.toReal_sum fun _ _ => mean_ind_ne_top _ _, ← mean_sum]
  refine congrArg _ (congrArg _ (funext fun z => ?_))
  rw [sum_eq_single (tops z.2) (fun a _ n => ind_neg fun c => n c.1.symm) (fun n => absurd (mem_univ _) n)]
  exact ind_congr (and_iff_right rfl).symm
theorem product_gap {P Q u v d₁ d₂ d₃ X Y : ℝ} (P0 : 0 ≤ P) (Q0 : 0 ≤ Q) (d1 : 0 ≤ d₁) (d2 : 0 ≤ d₂ ∧ d₂ ≤ 1) (d3 : 0 ≤ d₃ ∧ d₃ ≤ 1) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (hu : P * (1 - d₁) * (1 - X) ≤ u) (hu' : u ≤ P) (hv : Q * (1 - d₂) * (1 - d₃) * (1 - Y) ≤ v) (hv' : v ≤ Q) :
    P * Q - u * v ≤ P * Q * (d₁ + d₂ + d₃ + (X + Y)) := by
  have a : P - u ≤ P * (d₁ + X) := by nlinarith [mul_nonneg P0 (mul_nonneg d1 X0)]
  have m : (1 - d₂) * (1 - d₃) ≤ 1 := mul_le_one₀ (by linarith [d2.1]) (by linarith [d3.2]) (by linarith [d3.1])
  have b : Q - v ≤ Q * (d₂ + d₃ + Y) := by
    nlinarith [mul_nonneg Q0 (mul_nonneg d2.1 d3.1), mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m Y0) Q0]
  nlinarith [mul_le_mul_of_nonneg_right a Q0, mul_le_mul_of_nonneg_left b P0, mul_le_mul_of_nonneg_right hu' (sub_nonneg.2 hv')]
variable {S} in
/-- In the middle run, all places pass and the draw is dropped or overflows with a chance of at most `a₀ (δ + E X)`. -/
theorem lost_le (F : Fit S ρ) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) : odds (fun z => (AllPass (leakW z.2 (shiftW H s mu (tops z.2))) ∧
    AllPass (leakY z.1 (shiftY H s mu (tops z.2)))) ∧ ¬ (Stays S.σ ρ z ∧ ¬ S.σ.Over (leakW z.2 0) (leakY z.1 0))) ≤
      a0 * (S.σ.delta + 𝔼 a, (XW S.σ ρ s (cAt H mu a) + XY S.σ ρ s (cAt H mu a))) := by
  have d1 := rate_nonneg S.σ.low (r := 631 / 523383) (by norm_num) (by norm_num)
  have d2 := rate_nonneg S.σ.kept (r := 631 / 1048183) (by norm_num) (by norm_num)
  have d3 := rate_nonneg S.σ.fresh (r := 631 / 1048183) (by norm_num) (by norm_num)
  have dl := F.delta
  rw [odds_cells fun a z => (AllPass (leakW z.2 (shiftW H s mu a)) ∧ AllPass (leakY z.1 (shiftY H s mu a))) ∧
    ¬ (Stays S.σ ρ z ∧ ¬ S.σ.Over (leakW z.2 0) (leakY z.1 0)), ← expect_const (s := univ) (univ_nonempty (α := Tops)) S.σ.delta, ← expect_add_distrib,
    expect_eq_sum_div_card, card_univ, card_tops, a0, ← sixteen, mul_div_assoc', mul_assoc _ (_ ^ 1536), mul_assoc (16 ^ 1536),
    mul_div_cancel_left₀ _ (pow_pos (by norm_num) _).ne', mul_sum]
  refine sum_le_sum fun a _ => ?_
  have hW (k) : |shiftW H s mu a k| ≤ 196 := abs_shift _ k2 k
  have hY (k) : |shiftY H s mu a k| ≤ 196 := abs_shift _ k1 k
  have sp := pr_split middleDraw (fun z => (tops z.2 = a ∧ AllPass (leakW z.2 (shiftW H s mu a))) ∧ AllPass (leakY z.1 (shiftY H s mu a)))
    fun z => Stays S.σ ρ z ∧ ¬ S.σ.Over (leakW z.2 0) (leakY z.1 0)
  rw [show pr middleDraw _ = _ from odds_both (fun w => tops w = a ∧ AllPass (leakW w (shiftW H s mu a))) fun y => AllPass (leakY y (shiftY H s mu a)),
    cell_pass a hW, part_pass hY, pow_five, pr_congr _ (E' := fun z => ((tops z.2 = a ∧ Kept S.σ.low ρ.r z.2) ∧ AllPass (leakW z.2 (shiftW H s mu a))) ∧
      (∀ i, ¬ HoleY ρ.r (z.1 i)) ∧ S.σ.ClearY (leakY z.1 (shiftY H s mu a))) fun z _ => ?_,
    show pr middleDraw _ = _ from odds_both (fun w => (tops w = a ∧ Kept S.σ.low ρ.r w) ∧ AllPass (leakW w (shiftW H s mu a)))
      fun y => (∀ i, ¬ HoleY ρ.r (y i)) ∧ S.σ.ClearY (leakY y (shiftY H s mu a))] at sp
  · have u := (kept_passes F a hW).1
    have v := nonce_passes F.base hY
    rw [← cell_rate F a hW, cell_clear _ _ hW] at u
    rw [aY, odds_nonce _ F.radius, stays_eq _ F.radius, mul_div_mul_left _ _ (kW_pos F.base).ne', mul_div_cancel₀ _ (kY_pos F.base).ne'] at v
    rw [Slots.delta] at dl
    refine ((pr_congr _ fun z _ => ?_).trans (eq_sub_of_add_eq' sp.symm)).trans_le ((product_gap (pow_nonneg (by norm_num [q]) _) (pow_nonneg (by norm_num) _) d1
      ⟨d2, by linarith only [dl, d1, d3]⟩ ⟨d3, by linarith only [dl, d1, d2]⟩ ?_ (XY_nonneg F.delta ρ s _) u ?_ v ?_).trans_eq ?_)
    · exact ⟨fun ⟨a, ⟨b, c⟩, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩, fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, ⟨b, c⟩, d⟩⟩
    · exact div_nonneg (Int.cast_nonneg (sum_nonneg fun _ _ => x_nonneg _ _)) (mul_pos (by norm_num) (sub_pos.2 F.delta)).le
    · exact (pr_mono _ fun _ _ h => ⟨h.1.1, h.2⟩).trans_eq (cell_pass a hW)
    · exact (pr_mono _ fun _ _ h => clearY_pass h.2).trans_eq (part_pass hY)
    · rw [XW, if_pos F.both]; rfl
  · rw [over_shift S.σ _ _ 0 (shiftW H s mu a) 0 (shiftY H s mu a)]
    refine ⟨fun ⟨⟨⟨t, p⟩, q⟩, k, o⟩ => ⟨⟨⟨t, k.2 F.both⟩, p⟩, k.1, ((One.clear_iff S.σ _ _).2 ⟨⟨p, q⟩, o⟩).2⟩, fun ⟨⟨⟨t, k⟩, p⟩, h, c⟩ =>
      ⟨⟨⟨t, p⟩, clearY_pass c⟩, ⟨h, fun _ => k⟩, ((One.clear_iff S.σ _ _).1 ⟨⟨near_leakW _ 0 _ ▸ k.2.2, p⟩, c⟩).2⟩⟩
theorem given_eq {β : Type} {p p' : PMF (Option β)} {k : ℝ≥0∞} (h : ∀ b, k * p (some b) = p' (some b)) (z : p'.toOuterMeasure {x | x ≠ none} ≠ 0) :
    given p (· ≠ none) = given p' (· ≠ none) := by
  have e : k * p.toOuterMeasure {x | x ≠ none} = p'.toOuterMeasure {x | x ≠ none} := by
    rw [← mean_ind, ← mean_ind, mean, mean, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun o => by cases o <;> simp [h]
  have z' : p.toOuterMeasure {x | x ≠ none} ≠ 0 := fun c => z (by rw [← e, c, mul_zero])
  have k0 : k ≠ 0 := fun c => z (by rw [← e, c, zero_mul])
  have k1 : k ≠ ⊤ := fun c => event_ne_top p' _ (by rw [← e, c, ENNReal.top_mul z'])
  ext o
  rw [given_apply z, given_apply z', ← e]
  cases o with
  | none => simp
  | some b => rw [if_pos (Option.some_ne_none b), if_pos (Option.some_ne_none b), ← h, ENNReal.mul_inv (.inl k0) (.inl k1), mul_mul_mul_comm,
      ENNReal.mul_inv_cancel k0 k1, one_mul]
theorem distribution : Distribution := fun H S ρ Λ δ' A s m named F typ hs => by
  obtain ⟨k1, k2⟩ := passes_short hs
  have ty := (typ s hs m).2
  generalize List.ofFn m = mu at ty ⊢
  obtain ⟨bad, hb⟩ : ∃ bad : Vec 5 ℤ → Prop, ∀ y, bad y ↔ ¬ (Stays S.σ ρ (y, A.app (modq y)) ∧ ¬ S.σ.Over (leakW (A.app (modq y)) 0) (leakY y 0)) :=
    ⟨_, fun _ => Iff.rfl⟩
  have lost : (mean (nonce 5) fun y => ind (bad y ∧ passValue H A s mu y ≠ none)).toReal ≤ a0 * (S.σ.delta + δ') + wide S.B A := by
    have up := (lost_le H mu F k1 k2).trans (mul_le_mul_of_nonneg_left (add_le_add_right ty _) a0_pos.le)
    have w := (One.mean_wide A (B := S.B) (D := fun _ _ => ∅) (fun _ _ => Nat.zero_le _) (fun z _ => ind ((AllPass (leakW z.2 (shiftW H s mu (tops z.2))) ∧
      AllPass (leakY z.1 (shiftY H s mu (tops z.2)))) ∧ ¬ (Stays S.σ ρ z ∧ ¬ S.σ.Over (leakW z.2 0) (leakY z.1 0)))) (fun _ _ => ind_le_one _)
      fun x m x' m' h => by
        rw [One.tops_of_finer h, One.leakW_of_finer h, One.leakY_of_finer h, One.leakW_of_finer h 0, One.leakY_of_finer h 0,
          propext ⟨stays_of_finer F.radius h, stays_of_finer F.radius h.symm⟩]).1
    simp only [mean_const] at w
    have b0 := (pr_nonneg _ _).trans up
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg b0 (Terms.wide_nonneg _ _)) ?_
    rw [ENNReal.ofReal_add b0 (Terms.wide_nonneg _ _)]
    refine le_trans ?_ (w.trans (add_le_add_left ((ofReal_pr _ _).ge.trans (ENNReal.ofReal_le_ofReal up)) _))
    rw [realDraw, mean_map']
    exact mean_ind_mono _ fun y hy ⟨b, c⟩ => ⟨pass_clear H A s mu exact k1 k2 (nonce_range hy) c, (hb y).1 b⟩
  refine le_trans ?_ lost
  rw [Further.chance, law_stock H A s mu split]
  by_cases z : ((nonce 5).map fun y => if bad y then none else passValue H A s mu y).toOuterMeasure {x | x ≠ none} = 0
  · refine (mul_le_of_le_one_right ENNReal.toReal_nonneg (statDist_le_one _ _)).trans (ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_)
    rw [← mean_ind, mean_map, mean_ind_eq_zero] at z
    rw [← mean_ind, mean_map]
    exact mean_ind_mono _ fun y hy c => ⟨by_contra fun n => z y hy (by rwa [if_neg n]), c⟩
  rw [given_eq (k := mean (realDraw A) fun z => ind (Stays S.σ ρ z)) (fun σ => ?_) z]
  · exact given_drop _ _ _
  rw [← mean_ind_eq, ← mean_ind_eq (PMF.map _ _), mean_map, mean_map, mean.eq_1 (realView ..), ← ENNReal.tsum_mul_left]
  simp only [← mul_assoc, real_scaled H A s mu named F, mul_comm (mass ..)]
  rw [tsum_mass _ _ _ fun v : View => ind (v.sig = some σ), mean_gated, realDraw, mean_map']
  refine mean_congr _ fun y hy => ?_
  by_cases k : Stays S.σ ρ (y, A.app (modq y))
  · simp only [sig_plain H S A mu named k1 k2 (nonce_range hy) (k.2 F.both), ind_true, one_mul, mean_const, hb, k, true_and, not_not]
  · simp only [ind_false, zero_mul, mean_const, hb, k, false_and, not_false_eq_true, if_true, reduceCtorEq]

/-! ## Sizes -/

theorem two_rpow_le {n : ℕ} {z : ℝ} (m : ℕ) (h0 : 0 ≤ z) (h : 2 ^ n ≤ z ^ 10) : (2 : ℝ) ^ ((m : ℝ) + n / 10) ≤ 2 ^ m * z := by
  rw [Real.rpow_add two_pos, Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_iff_left₀ (by positivity) h0 (by norm_num : 10 ≠ 0)).1 ?_) (by positivity)
  rwa [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul zero_le_two, show (n / 10 : ℝ) * (10 : ℕ) = n by push_cast; ring, Real.rpow_natCast]
theorem le_two_rpow {n : ℕ} {z : ℝ} (m : ℕ) (h0 : 0 ≤ z) (h : z ^ 10 ≤ 2 ^ n) : 2 ^ m * z ≤ (2 : ℝ) ^ ((m : ℝ) + n / 10) := by
  rw [Real.rpow_add two_pos, Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num : 10 ≠ 0)).1 ?_) (by positivity)
  rwa [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul zero_le_two, show (n / 10 : ℝ) * (10 : ℕ) = n by push_cast; ring, Real.rpow_natCast]
theorem exp_le_of {z b : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (h : 1 + z + z ^ 2 / 2 + z ^ 3 * 4 / 18 ≤ b) : Real.exp z ≤ b := by
  refine (Real.exp_bound' h0 h1 (n := 3) (by norm_num)).trans (le_trans (le_of_eq ?_) h)
  norm_num [Finset.sum_range_succ, Nat.factorial]
theorem sizes : Sizes := fun f carry ρ hf => by
  intro S
  have d := delta_between.2
  have d0 := designDelta.1
  have a := a0_lt.le
  have neg (m n : ℕ) {z : ℝ} (h0 : 0 < z) (h : z ^ 10 ≤ 2 ^ n) : (2 : ℝ) ^ (-((m : ℝ) + n / 10)) ≤ (2 ^ m * z)⁻¹ := by
    rw [Real.rpow_neg zero_le_two]; exact inv_anti₀ (by positivity) (le_two_rpow m h0.le h)
  have p1 := neg 77 4 (z := 1.319) (by norm_num) (by norm_num)
  have p2 := neg 67 6 (z := 1.5157) (by norm_num) (by norm_num)
  have p3 := neg 68 3 (z := 1.2311) (by norm_num) (by norm_num)
  have q1 := two_rpow_le (n := 9) (z := 1.8661) 65 (by norm_num) (by norm_num)
  have q2 := two_rpow_le (n := 3) (z := 1.2312) 66 (by norm_num) (by norm_num)
  have q3 := two_rpow_le (n := 2) (z := 1.1487) 67 (by norm_num) (by norm_num)
  have q4 := two_rpow_le (n := 5) (z := 1.4143) 67 (by norm_num) (by norm_num)
  have r1 := le_two_rpow (n := 3) (z := 1.2311) 0 (by norm_num) (by norm_num)
  have r2 := le_two_rpow (n := 7) (z := 1.6245) 0 (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat, Nat.cast_zero] at p1 p2 p3 q1 q2 q3 q4 r1 r2
  have hw := meanWide ((f + 1) * 1023) (by omega)
  have hfine := mean_fine_le
  have th {N : ℕ} {z b : ℝ} (hN : (N : ℝ) ≤ z) (h : Real.exp (z * (0.6063 / 2 ^ 70 / 2)) ≤ b) : theta S ^ N ≤ b := by
    refine le_trans (pow_le_pow_left₀ (zero_le_one.trans (one_le_theta S)) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) N) (le_trans ?_ h)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    exact mul_le_mul hN (div_le_div_of_nonneg_right d zero_le_two) (div_nonneg d0 zero_le_two) ((Nat.cast_nonneg _).trans hN)
  refine ⟨?_, ?_, fun Q Qs L hr hL => ?_, ?_⟩
  · refine le_trans (add_le_add_left (mul_le_mul a (add_le_add d (le_trans (le_of_eq (by norm_num)) p1)) (by positivity) (by norm_num)) _) (by norm_num)
  · refine le_trans (add_le_add_left (mul_le_mul a (add_le_add d (le_trans (le_of_eq (by norm_num)) p2)) (by positivity) (by norm_num)) _) (by norm_num)
  · have tm : 𝔼 A, term S ρ A ≤ 2 / 2 ^ 250 + 3 / 2 ^ 220 + 2 / 2 ^ 191 := by
      have hk := meanKept ρ.r (by omega)
      have e (A) : term S ρ A = 2 * fine A + 3 * wide ((f + 1) * 1023) A + (if carry then 2 else 0) * keptShort ρ.r A := by
        show _ + _ + (if carry = true then _ else _) = _
        split_ifs <;> simp only [Setting.B, S] <;> ring
      have : (0 : ℝ) ≤ 2 / 2 ^ 191 := by positivity
      simp only [e, expect_add_distrib, ← mul_expect]
      split_ifs <;> linarith
    have gm : 𝔼 A, guess S L A ≤ 2 / 2 ^ 250 + 2 / 2 ^ 220 := by
      have hl : ((L : ℝ) + 1) / 2 ^ 3600 ≤ 1 / 2 ^ 250 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc ((L : ℝ) + 1) * 2 ^ 250 ≤ 2 ^ 64 * 2 ^ 250 := by gcongr; exact_mod_cast hL
          _ = 2 ^ 314 := by rw [← pow_add]
          _ ≤ 2 ^ 3600 := pow_le_pow_right₀ one_le_two (by norm_num)
      simp only [guess, Setting.B, S, expect_add_distrib, ← mul_expect, expect_const univ_nonempty]
      generalize ((L : ℝ) + 1) / 2 ^ 3600 = g at hl
      linarith
    have ex {z : ℝ} (h : (Qs : ℝ) ≤ z) : Real.exp (Qs * 2 ^ (-68.3 : ℝ)) ≤ Real.exp (z * (2 ^ 68 * 1.2311)⁻¹) :=
      Real.exp_le_exp.2 (mul_le_mul h (le_trans (le_of_eq (by norm_num)) (p3.trans (by norm_num))) (by positivity) ((Nat.cast_nonneg _).trans h))
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · replace h1 := h1.trans (le_trans (le_of_eq (by norm_num)) q1)
      replace h2 := h2.trans (le_trans (le_of_eq (by norm_num)) q2)
      exact ⟨th h1 (exp_le_of (by norm_num) (by norm_num) (by norm_num)), (ex h1).trans ((exp_le_of (by norm_num) (by norm_num) (by norm_num)).trans
        (r1.trans (le_of_eq (by norm_num)))), (ExactSeeds.Proof.middle_le Q _ h2 (by positivity) tm).trans (by norm_num)⟩
    · replace h1 := h1.trans (le_trans (le_of_eq (by norm_num)) q3)
      replace h2 := h2.trans (le_trans (le_of_eq (by norm_num)) q4)
      exact ⟨th h1 (exp_le_of (by norm_num) (by norm_num) (by norm_num)), (ex h1).trans ((exp_le_of (by norm_num) (by norm_num) (by norm_num)).trans
        (r2.trans (le_of_eq (by norm_num)))), (ExactSeeds.Proof.middle_le Q _ h2 (by positivity) tm).trans (by norm_num),
        (ExactSeeds.Proof.middle_le Q _ h2 (by positivity) gm).trans (by norm_num)⟩
  · have key (m n k : ℕ) {z : ℝ} (h0 : 0 ≤ z) (h : z ^ 10 ≤ 2 ^ n) (hk : k * 0.6932 ≤ 2 ^ m * z) {u : ℝ} (hu : 65.9 + -u = m + n / 10) :
        (2 : ℝ) ^ k ≤ Real.exp (2 ^ (65.9 : ℝ) * 2 ^ (-u)) := by
      rw [← Real.rpow_add two_pos, hu, ← Real.exp_log (pow_pos two_pos k), Real.exp_le_exp, Real.log_pow]
      exact (mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans (by norm_num)) (Nat.cast_nonneg _)).trans (hk.trans (le_two_rpow m h0 h))
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨key 2 1 6 (z := 1.07) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      key 5 1 48 (z := 1.07) (by norm_num) (by norm_num) (by norm_num) (by norm_num), key 7 5 256 (z := 1.41) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
end ExactSeeds.Filter.Proof
