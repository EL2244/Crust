import Ml87.Glaze.Game.Proof.Signing.Join
import Ml87.Glaze.Game.Proof.Signing.PartsPlan
import Ml87.Glaze.Game.Proof.Signing.Accepts
import Ml87.Glaze.Game.Proof.Signing.Releases
-- A copy of `Glaze.Game.Proof.Signing.Above` at the constants of ML-DSA-87.
/-! # The rate of signing from above, and two tests of Combine in numbers -/
noncomputable section
namespace Glaze.Game.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian JointTest Classical Real Prem Run Run.Passing Releasing Accepting
open Finset hiding image pi
open scoped ENNReal
variable {Γ : Setting} {S : Finset (Party Γ.ρ)} {k : Public} {d : Deal Γ.ρ}

/-- The chance of at most 75 hints at a pick. -/
def fewAt (S : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) (w : Common.Vec 8 Fq) (p : Pick) : ℝ≥0∞ := mean (noiseAt S d p.c) fun y =>
  ind (#{i | highBits (k.1.2.app (modq p.offset) + w + modq (scale p.c (low k.2 - d.secret.2) - y.2)) i ≠ p.high i} ≤ 75)
theorem weight_eq (r : Common.Vec 8 Fq) (w : High) : Common.weight (fun i => highBits r i ≠ w i) = #{i | highBits r i ≠ w i} := by
  simp only [Common.weight, decide_eq_true_eq]
theorem refused_ge (split : Split) (g : Good S k d) (pinned : Pinned k.1.2) (w : S → Common.Vec 8 Fq) (p : Pick) (f : Fit p.c) :
    1 ≤ fewAt S k d (∑ i, w i) p + (mean (released S k d w p.c) (fun y => ind ¬ Takes k d p (∑ i, (parts (y i)).1)) + .ofReal 0.0031) := by
  have h := released_ge split w p g pinned f (k.1.2.app (modq p.offset) + ∑ i, w i + modq (scale p.c (low k.2 - d.secret.2)))
    (fun m => ¬ Common.weight (fun i => (m i).1) ≤ 75) (fun _ _ => False) (fun y₁ => ¬ Takes k d p y₁) fun y e many _ t => many (by
      have := ((takes_iff g.key p y).1 t).2
      rw [e, residue_eq, hinted_iff] at this
      exact this.2)
  simp only [ind_neg id, mean_const, sum_const_zero, tsub_zero, mul_one] at h
  refine le_trans (le_of_eq ?_) (add_le_add_right h _)
  rw [fewAt, noiseAt, ← mean_ind_add_not]
  refine congrArg₂ (· + ·) rfl (congrArg _ (funext fun y => ind_congr (not_congr ?_)))
  rw [residue_eq]
  generalize k.1.2.app (modq p.offset) + ∑ i, w i + modq (scale p.c (low k.2 - d.secret.2)) = a
  simp only [markOf, highBits_form, Common.weight, decide_eq_true_eq]
theorem above_pick (split : Split) (g : Good S k d) (pinned : Pinned k.1.2) (w : S → Common.Vec 8 Fq) (p : Pick) (f : Fit p.c) (ω : Party Γ.ρ → Twist Γ.R) :
    mean (Releasing.draws S k d ω p.c) (fun D => (∏ i, ind (image k.1.2 (D i).2.2.1 = w i)) * mean (Γ.row #S).coin fun E => ind ((result k d ω p E.1 D).join ≠ none)) ≤
      (∏ i, inside (w i)) * (.ofReal (0.9693 * exp (-((Γ.row #S).level / 1000))) * fewAt S k d (∑ i, w i) p + .ofReal (0.0137 * exp (-((Γ.row #S).level / 1000)))) := by
  set e := exp (-((Γ.row #S).level / 1000) : ℝ)
  have e0 : 0 < e := exp_pos _
  let m (T : (S → Pair) → Prop) := mean (Releasing.draws S k d ω p.c) fun D => (∏ i, ind (image k.1.2 (D i).2.2.1 = w i)) *
    (mean (Γ.row #S).coin (fun E => ind ((Γ.row #S).InWindow (E.1 + ∑ i, (D i).2.2.2 : ℤ))) * ind (T fun i => (D i).2.2.1))
  have all : m (fun y => Takes k d p (∑ i, (y i).1)) + m (fun y => ¬ Takes k d p (∑ i, (y i).1)) ≤ (∏ i, inside (w i)) * .ofReal (0.9731 * e) := by
    simp only [m, ← mean_add, ← mul_add, ind_add_ind_not]
    have := shells_prob
    have t : Fintype.card S ≤ 25 := (Good.card g).trans_le (rows_rate _ g.row).1.2
    have b := passMass_le g.row
    rw [passMass_eq g.size, mean_tsum] at b
    simp only [mean_mul, add_zero, ← Int.cast_add] at b
    refine (draws_mass (Good.signer g f) (fun i : S => ω i) w (fun n => mean (Γ.row #S).coin fun E => ind ((Γ.row #S).InWindow (E.1 + n : ℤ))) fun _ => 1).trans_le ?_
    simp only [mul_one]
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_right]
    refine (ENNReal.tsum_le_tsum fun n => mul_le_mul_left (tsum_mass (Good.signer g f) t shells n).1 _).trans ?_
    simp only [mul_assoc, ENNReal.tsum_mul_left]
    rw [mul_left_comm]
    refine mul_le_mul_right ((mul_le_mul_right b _).trans ?_) _
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have refused := (pass_mass (w := w) (T := fun y => ind ¬ Takes k d p (∑ i, (parts (y i)).1)) g.row (Good.card g) (Good.signer g f) fun _ => ind_le_one _).trans_eq
    (congrArg (· + _) (draws_mass (Good.signer g f) (fun i : S => ω i) w
      (fun n => mean (Γ.row #S).coin fun E => ind ((Γ.row #S).InWindow (E.1 + n : ℤ))) fun y => ind ¬ Takes k d p (∑ i, (y i).1)).symm)
  refine le_trans (b := m fun y => Takes k d p (∑ i, (y i).1)) (mean_mono _ fun D _ => mul_le_mul_right ?_ _) ?_
  · rw [← mean_mul_const]
    refine mean_mono _ fun E _ => (ind_mono fun c => ?_).trans_eq (ind_and ..)
    by_cases a : (Γ.row #S).InWindow (E.1 + ∑ i, (D i).2.2.2 : ℤ)
    · by_cases b : ∀ i, (D i).1.Proves (Γ.row #S) (ω i) p.c (D i).2.1 (D i).2.2.2
      · rw [result, if_pos a, if_pos b, Option.join_some] at c; exact ⟨a, c⟩
      · rw [result, if_pos a, if_neg b, Option.join_some] at c; exact (c rfl).elim
    · rw [result, if_neg a, Option.join_none] at c; exact (c rfl).elim
  · set I := ∏ i, inside (w i)
    have I1 : I ≠ ⊤ := ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _
    refine (ENNReal.add_le_add_iff_right (a := I * .ofReal (0.9693 * e)) (ENNReal.mul_ne_top I1 ENNReal.ofReal_ne_top)).1 ?_
    calc _ ≤ m (fun y => Takes k d p (∑ i, (y i).1)) + I * (.ofReal (0.9693 * e) * (fewAt S k d (∑ i, w i) p +
          (mean (released S k d w p.c) (fun y => ind ¬ Takes k d p (∑ i, (parts (y i)).1)) + .ofReal 0.0031))) :=
        add_le_add_right (mul_le_mul_right (le_mul_of_one_le_right' (refused_ge split g pinned w p f)) _) _
      _ = m (fun y => Takes k d p (∑ i, (y i).1)) + .ofReal (0.9693 * e) * (I * mean (released S k d w p.c)
          fun y => ind ¬ Takes k d p (∑ i, (parts (y i)).1)) + I * (.ofReal (0.9693 * e) * fewAt S k d (∑ i, w i) p + .ofReal (0.9693 * e) * .ofReal 0.0031) := by
        ring
      _ ≤ I * .ofReal (0.9731 * e) + I * .ofReal (0.00685 * e) +
          I * (.ofReal (0.9693 * e) * fewAt S k d (∑ i, w i) p + .ofReal (0.9693 * e) * .ofReal 0.0031) :=
        add_le_add_left ((add_le_add_right refused _).trans ((add_assoc ..).symm.trans_le (add_le_add_left all _))) _
      _ = I * (.ofReal (0.9693 * e) * fewAt S k d (∑ i, w i) p + (.ofReal (0.9731 * e) + .ofReal (0.00685 * e) + .ofReal (0.9693 * e) * .ofReal 0.0031)) := by
        ring
      _ ≤ _ := by
        rw [← mul_add, add_assoc (_ * _), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact mul_le_mul_right (add_le_add_right (ENNReal.ofReal_le_ofReal (by linarith)) _) _
theorem signRateAbove_of (split : Split) (fr : Freshens) : SignRateAbove := fun Γ r S a d mu _ row haar sound size listed fine pass => by
  intro k
  have g : Good S k d := good_of row haar sound size listed fine pass
  have e1 := le_exp_level (row #S)
  set e := exp (-((Γ.row #S).level / 1000) : ℝ)
  have one (y o) : mean (trial (pickFrom (Γ.rules #S) k y o) S k d) (fun t => ind (t.2.join ≠ none)) ≤ .ofReal (0.9693 * e) *
      mean (indep fun _ : S => inside) (fun w => (pickFrom (Γ.rules #S) k y o (∑ i, cells (w i))).elim 0 (fewAt S k d (∑ i, w i))) + .ofReal (0.0137 * e) := by
    rw [mean_trial (fun o => ind (o.join ≠ none)) (by simp [ind]), ← mean_mul, ← mean_add_const, indep_eq_pi, mean]
    refine ENNReal.tsum_le_tsum fun w => ?_
    have f := pickFrom_fit (Γ.rules #S) k y o (∑ i, cells (w i))
    generalize pickFrom (Γ.rules #S) k y o (∑ i, cells (w i)) = z at f
    cases z with
    | none => exact zero_le
    | some p => exact mean_le _ fun ω _ => above_pick split g fine.2 w p (f p rfl) ω
  have all : mean (fresh S k d) (fun t => ind (t.2.join ≠ none)) ≤ .ofReal (0.9693 * e) * (mean (indep fun _ : S => inside) fun w =>
      mean (freshly (Γ.rules #S) k (∑ i, cells (w i))) fun p => p.elim 0 (fewAt S k d (∑ i, w i))) + .ofReal (0.0137 * e) := by
    simp only [mean_freshly, fresh, mean_bind]
    rw [mean_comm (indep _), ← mean_mul, ← mean_add_const]
    refine mean_mono _ fun y _ => ?_
    rw [mean_comm (indep _), ← mean_mul, ← mean_add_const]
    exact mean_mono _ fun o _ => one y o
  have fin : (mean (indep fun _ : S => inside) fun w => mean (freshly (Γ.rules #S) k (∑ i, cells (w i))) fun p => p.elim 0 (fewAt S k d (∑ i, w i))) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_le_one _ fun p => (elim_le (fun _ => mean_ind_le_one ..) p).trans (ind_le_one _)
  have b := toReal_le_mul_add fin ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top all
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at b
  replace b : _ ≤ 0.9693 * e * hintShare S k d + 0.0137 * e := b
  have c := toReal_le_add (mean_ind_ne_top _ _) (by simp) (fr.2.1 Γ S k d mu (fun t => ind ¬ t.2.join ≠ none) g fun _ => ind_le_one _)
  rw [mean_not _ fun t : Prop × Option (Option Sig) => t.2.join ≠ none, mean_not _ fun t : Prop × Option (Option Sig) => t.2.join ≠ none, ENNReal.toReal_sub_of_le (mean_ind_le_one ..) ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le (mean_ind_le_one ..) ENNReal.one_ne_top] at c
  have h : 0 ≤ hintShare S k d := ENNReal.toReal_nonneg
  have s := tiny_le
  rw [Env.Pr, Env.law_map, ← mean_ind_true, mean_map]
  nlinarith [mul_nonneg (show 0 ≤ e by linarith) h]

theorem share_ge (long : LongSmall) (range : RangeRare) (g : Rested S d) (spec : Γ.rules = Γ.Δ.steering) (short : ShortKey d) :
    (1 - (Γ.row #S).long) * hintShare S k d - 0.002 ≤ formatShare S k d := by
  have l : 0 ≤ (Γ.row #S).long ∧ (Γ.row #S).long ≤ 1 := by unfold Row.long; split_ifs <;> norm_num
  let wide (w : Common.Vec 8 Fq) (p : Pick) : ℝ≥0∞ := ind (Capped d p.c) * mean (noiseAt S d p.c) fun y =>
    let r := k.1.2.app (modq p.offset) + w + modq (scale p.c (low k.2 - d.secret.2) - y.2)
    ind ¬ ∀ i, useHint (highBits r i ≠ p.high i) (r i) = p.high i
  have one (w y o x) : .ofReal (1 - (Γ.row #S).long) * (pickFrom (Γ.rules #S) k y o x).elim 0 (fewAt S k d w) ≤ (pickFrom (Γ.rules #S) k y o x).elim 0 (formatAt S k d w) +
      (pickFrom (Γ.rules #S) k y o x).elim 0 (wide w) + ∑ j, ind ¬ Capped d (sampleInBall (o j)) := by
    have f := pickFrom_fit (Γ.rules #S) k y o x
    cases h : pickFrom (Γ.rules #S) k y o x with
    | none => simp
    | some p =>
      obtain ⟨j, -, e⟩ := Option.map_eq_some_iff.1 h
      have c : p.c = sampleInBall (o j) := by rw [← e]
      have u : p.offset = offsetVec ((Γ.rules #S).offset k x) := by rw [← e]
      have a : ENNReal.ofReal (1 - (Γ.row #S).long) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
      by_cases cap : Capped d p.c
      · refine le_add_right ?_
        have b : ENNReal.ofReal (1 - (Γ.row #S).long) ≤ 1 - mean (noiseAt S d p.c) fun y => #{j | 524288 - 120 ≤ |(p.offset + y.1 + scale p.c d.secret.1) j|} := by
          rw [ENNReal.ofReal_sub _ l.1, ENNReal.ofReal_one, u]
          exact tsub_le_tsub_left (long Γ S d p.c _ g short (f p h) cap) _
        simp only [Option.elim_some, wide, ind_pos cap, one_mul]
        refine (mul_le_mul_right (c := _ + _) ((mean_ind_mono _ fun y _ few => ?_).trans (mean_ind_or_le ..)) _).trans
          ((mul_add ..).trans_le (add_le_add ((mul_comm ..).trans_le (mul_le_mul_right b _)) (mul_le_of_le_one_left' a)))
        exact (Classical.em _).imp_left fun ok => ⟨ok, (weight_eq ..).trans_le few⟩
      · refine le_add_left ((mul_le_one' a (mean_ind_le_one ..)).trans ((ind_pos (c ▸ cap)).ge.trans ?_))
        exact single_le_sum (f := fun j => ind ¬ Capped d (sampleInBall (o j))) (fun _ _ => zero_le) (mem_univ j)
  have caps : mean (Common.unif (Fin 64 → Out)) (fun o => ∑ j, ind ¬ Capped d (sampleInBall (o j))) ≤ .ofReal 0.0004 := by
    rw [mean_sum]
    refine (sum_le_card_nsmul _ _ _ fun j _ => (Proof.mean_unif_place j fun o => ind ¬ Capped d (sampleInBall o)).trans_le short.2).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have all : .ofReal (1 - (Γ.row #S).long) * (mean (indep fun _ : S => inside) fun w => mean (freshly (Γ.rules #S) k (∑ i, cells (w i))) fun p =>
      p.elim 0 (fewAt S k d (∑ i, w i))) ≤ (mean (indep fun _ : S => inside) fun w => mean (freshly (Γ.rules #S) k (∑ i, cells (w i))) fun p =>
      p.elim 0 (formatAt S k d (∑ i, w i))) + .ofReal 0.002 := by
    rw [show (0.002 : ℝ) = 0.0016 + 0.0004 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num), ← add_assoc]
    refine le_trans ?_ (add_le_add_left (add_le_add_right (range Γ S k d g spec) _) _)
    rw [← mean_mul, ← mean_add, ← mean_add_const]
    refine mean_mono _ fun w _ => ?_
    simp only [mean_freshly]
    rw [← mean_mul, ← mean_add, ← mean_add_const]
    refine mean_mono _ fun y _ => le_trans ?_ (add_le_add_right caps _)
    rw [← mean_mul, ← mean_add, ← mean_add]
    exact mean_mono _ fun o _ => one _ y o _
  have := toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun p => (elim_le (formatAt_le _) p).trans (ind_le_one _)) (by norm_num) all
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
  exact sub_le_iff_le_add.2 this
theorem format_le_hint : formatShare S k d ≤ hintShare S k d := by
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun p => (elim_le (fun _ => mean_ind_le_one ..) p).trans (ind_le_one _))
    (mean_mono _ fun w _ => mean_mono _ fun p _ => ?_)
  cases p with
  | none => exact le_rfl
  | some p => exact (mul_le_of_le_one_right' tsub_le_self).trans (mean_ind_mono _ fun y _ h => (weight_eq ..).symm.trans_le h.2)
theorem rate_pos {r} (sound : Γ.Δ.Sound r) : 0 < r := by
  by_contra c
  nlinarith [ENNReal.toReal_nonneg (a := (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d}), sound.rate]
theorem normAndRange_of (short : ShortMostly) (long : LongSmall) (range : RangeRare) : NormAndRange := by
  refine ⟨fun Γ r key row spec sound => ?_, fun _ _ _ _ => format_le_hint⟩
  have ne : (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d} ≠ 0 := fun z => by simpa [z] using sound.rate
  simp only [signingKey, mean_bind', mean_pure']
  refine mean_le _ fun a _ => (mean_ind_mono _ (E' := fun d => ¬ ShortKey d) fun d hd h s => ?_).trans ?_
  · obtain ⟨S, size, listed, lt⟩ := h
    exact lt.not_ge (share_ge long range ⟨row _, size, sound.check d (given_passes ne hd) S size listed⟩ spec s)
  · have p := sound.rate
    have r0 := rate_pos sound
    have le : (ENNReal.ofReal r)⁻¹ ≤ (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d} := by
      rw [← ENNReal.ofReal_inv_of_pos r0, ← eq_inv_of_mul_eq_one_left p]; exact ENNReal.ofReal_toReal_le
    refine (mean_law_le (ratioLe_given_of_le le) _).trans ?_
    rw [inv_inv, ENNReal.ofReal_mul r0.le, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (short _ key) _
theorem hintFigure_of (parts : NormAndRange) : HintFigure := fun Γ J r ε key row spec sound size listed long ε0 few => by
  have r0 : 0 ≤ r * 2⁻¹ ^ 30 := by have := rate_pos sound; positivity
  refine ((blockFigure.2 Γ J row long).2 _ (add_nonneg ε0 r0) ?_).1
  rw [ENNReal.ofReal_add ε0 r0]
  refine le_trans ((mean_ind_mono _ fun x _ lt => ?_).trans (mean_ind_or_le ..)) (add_le_add few (parts.1 Γ r key row spec sound))
  exact (lt_or_ge _ _).imp_right fun ge => ⟨J.S, size, listed, by linarith⟩

end Glaze.Game.Signing
