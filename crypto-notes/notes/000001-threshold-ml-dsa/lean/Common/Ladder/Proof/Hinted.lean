import Common.Ladder.Statement.Hinted
import Common.Ladder.Witness.Problems
import Common.Tools.ChallengeLaw
import Common.Laws
/-! # Controls for Hint-MLWE, MLWE with a rounded secret, SelfTargetMSIS with one oracle and key-only forgery: proofs -/
noncomputable section
namespace Common.Ladder.Problems
open Classical Finset Function Negacyclic MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 400

/-! ## Hints -/
theorem blindHints_hold : BlindHints := fun W N χ ν => by
  refine ⟨fun D => sub_eq_zero.2 ?_, fun D => ?_⟩
  · exact (Same.right _ fun a => Same.right _ fun s => (Same.sample_const _ _).symm).pr _
  · unfold World.hintMlwe World.mlwe lwe World.Pr
    congr 1
    · exact (Same.right W.matrix fun a => Same.right (sample χ) fun s => Same.sample_const (hintsOf N ν s) (D a (image a.2 s))).pr W.env
    · exact (Same.right W.matrix fun a => (Same.right (sample χ) fun s => Same.right (sample (unif (Vec 6 Fq))) fun t =>
        Same.sample_const (hintsOf N ν s) (D a t)).trans (Same.sample_const χ _)).pr W.env
theorem each_map {α β : Type} {n : ℕ} (p : Fin n → PMF α) (f : α → β) :
    (each n p).map (fun v i => f (v i)) = each n fun i => (p i).map f := by
  induction n with
  | zero => exact (PMF.pure_map _ _).trans (congrArg PMF.pure (Subsingleton.elim _ _))
  | succ n ih =>
    refine ext_mean fun g => ?_
    simp only [each, mean_map, mean_bind', mean_pure', ← ih fun i => p i.succ]
    refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg g (funext fun i => ?_)))
    exact Fin.cases rfl (fun _ => rfl) i
theorem hintDraws_hold : HintDraws := fun N ν => by
  refine ⟨fun s => ?_, ?_⟩
  · rw [hintsOf, each_map _ Prod.fst, unif_pi (n := N)]
    exact congrArg _ (funext fun _ => ext_mean fun g => by simp only [mean_map, mean_bind', mean_pure', mean_const])
  · rw [hintsOf, each_map _ Prod.snd]
    refine congrArg _ (funext fun _ => ext_mean fun g => ?_)
    simp only [mean_map, mean_bind', mean_pure', Prod.fst_zero, Prod.snd_zero, scale_zero, zero_add, mean_const]
theorem mean_hint {N : ℕ} (i : Fin N) (r s : Pair) (g : Hint → ℝ≥0∞) : mean (hintsOf N (pure r) s) (fun h => g (h i)) =
    mean (unif Out) fun o => g (o, scale (sampleInBall o) s.1 + r.1, scale (sampleInBall o) s.2 + r.2) := by
  rw [hintsOf, mean_each_update _ i]
  simp only [update_self, mean_const, mean_bind', mean_pure']
theorem zero_not_mem : (0 : Fin 256 → ℤ) ∉ Ball := by simp [Ball]
theorem hintsShow_hold : HintsShow := fun W N i χ r => by
  let T (a : Rho × Mat) (t : Vec 6 Fq) (h : Hint) := image a.2 (h.2 - r) = scale (sampleInBall h.1) t
  have one : W.env.Pr (do
      let a ← W.matrix; let s ← sample χ; let h ← sample (hintsOf N (pure r) s)
      (pure (T a (image a.2 s) (h i)) : W.Prog Prop)) = 1 := by
    rw [pr_eq]
    refine (congrArg ENNReal.toReal ((mean_congr W.env.start fun u _ => ?_).trans (mean_const _ 1))).trans ENNReal.toReal_one
    rw [win_bind]
    refine (mean_congr (lawWith W.env.answer W.matrix u) fun a _ => ?_).trans (mean_const _ 1)
    rw [win_sample_bind]
    refine (mean_congr χ fun s _ => ?_).trans (mean_const _ 1)
    simp only [win_sample_bind, win_pure]
    refine (mean_hint i r s fun h => ind (T a.1 (image a.1.2 s) h)).trans ((mean_congr _ fun o _ => ind_pos ?_).trans (mean_const _ 1))
    show image _ _ = _
    rw [← image_scale]; exact congrArg _ (Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _))
  have few : W.env.Pr (do
      let a ← W.matrix; let s ← sample χ; let t ← sample (unif _); let h ← sample (hintsOf N (pure r) s)
      (pure (T a t (h i)) : W.Prog Prop)) ≤ 1 / q + 1 / 2 ^ 400 := by
    rw [pr_eq]
    have e : ((((2 * 0 + 1 : ℕ) : ℝ≥0∞) / q) + 1 / 2 ^ 400).toReal = (1 / q + 1 / 2 ^ 400 : ℝ) := by
      rw [ENNReal.toReal_add (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp [q])) (by simp), share_real]; simp
    rw [← e]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp [q]), by simp⟩)
      (mean_le W.env.start fun u _ => ?_)
    rw [win_bind]
    refine mean_le (lawWith W.env.answer W.matrix u) fun a _ => ?_
    rw [win_sample_bind]
    refine mean_le χ fun s _ => ?_
    simp only [win_sample_bind, win_pure]
    refine ((mean_congr (unif (Vec 6 Fq)) fun t _ => mean_hint i r s fun h => ind (T a.1 t h)).trans (mean_comm _ _ _)).trans_le ?_
    refine (mean_le_add_bad (g' := fun _ => ((2 * 0 + 1 : ℕ) : ℝ≥0∞) / q) (B := fun o => sampleInBall o ∉ Ball) _
      (fun _ => mean_ind_le_one _ _) fun o _ ho => ?_).trans (add_le_add (mean_const _ _).le challenge_not_mem_Ball)
    refine (mean_ind_mono _ fun t _ w => ?_).trans (scale_share (o := o) (fun z => ho (z ▸ zero_not_mem)) 0
      (image a.1.2 ((scale (sampleInBall o) s.1 + r.1, scale (sampleInBall o) s.2 + r.2) - r)) 0)
    rw [show image _ _ = _ from w]; simp [size, centred]
  refine le_trans ?_ (sub_le_sub one.ge few)
  linarith

/-! ## The rounded secret -/
theorem normal_zero (n : ℕ) : normal n 0 = Measure.dirac 0 := by
  simp only [normal, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero, gaussianReal_zero_var]
  refine Measure.pi_eq fun s hs => ?_
  simp only [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Measure.dirac_apply' _ (hs _), Set.indicator_apply, Pi.one_apply,
    Fintype.prod_boole, Set.mem_pi, Set.mem_univ, true_imp_iff, Pi.zero_apply]
  congr
theorem whole_is_rare (n : ℕ) [NeZero (n * 256)] {a : ℝ} (ha : a ≠ 0) : ∀ᵐ e ∂normal n a, (fun i => e i - round (e i) : Vec n ℝ) ≠ 0 := by
  have : NullSingletonClass (gaussianReal 0 (a ^ 2).toNNReal) := nullSingletonClass_gaussianReal (by simpa using by positivity)
  have h := Measure.pi_eval_preimage_null (fun _ : Fin (n * 256) => gaussianReal 0 (a ^ 2).toNNReal) (i := 0)
    ((Set.countable_range (Int.cast : ℤ → ℝ)).measure_zero _)
  refine measure_mono_null (fun e he => ?_) h
  exact ⟨round (e 0), (sub_eq_zero.1 (congrFun (not_not.1 he) 0)).symm⟩
theorem rounded_holds : Rounded := by
  have none (a1 a2 : ℝ) (D : Mat → Vec 5 ℝ × Vec 6 ℝ → Vec 6 Fq → ℝ≥0∞)
      (h : ∀ᵐ e ∂(normal 5 a1).prod (normal 6 a2), ∀ A b,
        D A (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i)) b = 0) : mlweR a1 a2 D = 0 := by
    simp only [mlweR]
    refine abs_eq_zero.2 (sub_eq_zero.2 (congrArg _ (lintegral_congr_ae (h.mono fun e he => ?_))))
    have z (A) : D A (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i)) = fun _ => 0 := funext (he A)
    simp only [z, mean_const]
  have prob (n a) : IsProbabilityMeasure (normal n a) := by unfold normal; infer_instance
  refine ⟨fun a1 a2 D => ⟨by simp only [mlweR, mean_const, sub_self, abs_zero], fun h => none _ _ _ (.of_forall fun e A b =>
    h _ _ _ (fun _ => abs_sub_round _) fun _ => abs_sub_round _), fun ha h => none _ _ _ ?_, fun ha h => none _ _ _ ?_⟩, ?_⟩
  · exact (Measure.quasiMeasurePreserving_fst.ae (whole_is_rare 5 ha)).mono fun e he A b => h _ _ _ he
  · exact (Measure.quasiMeasurePreserving_snd.ae (whole_is_rare 6 ha)).mono fun e he A b => h _ _ _ he
  · simp only [mlweR, normal_zero, Measure.dirac_prod_dirac, lintegral_dirac, Pi.zero_apply, round_zero, mean_pure', mean_const]
    have z (A : Mat) : image A (fun _ => 0, fun _ => 0) = 0 := image_zero A
    have few : (mean (unif (Vec 6 Fq)) fun b => if b = 0 then 1 else 0).toReal ≤ 1 / 2 := by
      refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ((mean_congr _ fun b _ => ?_).trans_le ((mean_ind_eq (unif (Vec 6 Fq)) 0).trans_le ?_))
      · unfold ind; congr
      · rw [unif_apply, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
        exact ENNReal.inv_le_inv.2 (by exact_mod_cast Fintype.one_lt_card (α := Vec 6 Fq))
    simp only [z, if_true, mean_const, ENNReal.toReal_one]
    exact le_abs.2 (.inl (by linarith))

/-! ## One oracle -/
theorem stays {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) {T : (z : Z) → Option (V z)}
    (hT : ∀ z v, T z = some v → v ∈ (ν z).support) {r} (hr : r ∈ (lawWith (tables ν) p T).support) :
    ∀ z v, r.2 z = some v → v ∈ (ν z).support := by
  induction p generalizing T with
  | ret a => rw [mem_pure.1 hr]; exact hT
  | draw p k ih => obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b hT hb
  | ask x k ih =>
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine ih y.1 ?_ hb
    change y ∈ PMF.support (match T x with | some v => .pure (v, T) | none => (ν x).map fun v => (v, update T x (some v))) at hy
    cases e : T x with
    | some u => rw [e] at hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy; exact hT
    | none =>
      rw [e] at hy; obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      intro z v h
      by_cases c : z = x
      · subst c; obtain rfl := Option.some.inj ((update_self z (some u) T).symm.trans h); exact hu
      · exact hT z v ((update_of_ne c _ _).symm.trans h)
theorem mem_of_uniform {β : Type} {s : Finset β} (hs : s.Nonempty) {p : PMF β} {x}
    (h : x ∈ (if h : s.Nonempty then PMF.uniformOfFinset s h else p).support) : x ∈ s := by
  rw [dif_pos hs] at h; exact (PMF.mem_support_uniformOfFinset_iff hs _).1 h
attribute [local irreducible] Ball
theorem mem_ball {c} (h : c ∈ uniformBall.support) : c ∈ Ball := by
  unfold uniformBall at h; exact mem_of_uniform Ball_nonempty h
attribute [local irreducible] uniformBall
theorem ball_facts {c} (h : c ∈ Ball) : size c ≤ 1 ∧ ∃ k, ((c k : ℤ) : Fq) ≠ 0 := by
  simp only [Ball, mem_filter, Fintype.mem_piFinset, mem_insert, mem_singleton] at h
  refine ⟨size_le_iff.2 fun i => by rcases h.1 i with e | e | e <;> simp [e], ?_⟩
  obtain ⟨k, hk⟩ := card_pos.1 (h.2 ▸ (by norm_num : 0 < 49))
  refine ⟨k, ?_⟩
  rcases h.1 k with e | e | e
  · simp [e]
  · exact absurd e (mem_filter.1 hk).2
  · simp [e]
theorem shift_share {c : Fin 256 → ℤ} {k} (u : ((c k : ℤ) : Fq) ≠ 0) (w z : Vec 6 Fq) (b : ℕ) :
    mean (unif (Vec 6 Fq)) (fun t => ind (size (centred (w - (z + scale c t))) ≤ b)) ≤ (2 * b + 1 : ℕ) / q := by
  let j : Fin (6 * 256) := finProdFinEquiv ((0 : Fin 6), k)
  refine le_trans (mean_ind_mono _ fun t _ h => size_le_iff.1 h j) ?_
  refine (slide (fun t : Vec 6 Fq => (w - (z + scale c t)) j)
    (fun r => Pi.single (finProdFinEquiv ((0 : Fin 6), (0 : Fin 256))) (-r * ((c k : ℤ) : Fq)⁻¹))
    (fun r t => ?_) fun y => ind (y.valMinAbs.natAbs ≤ b)).trans_le (short_share b)
  have e : scale c (Pi.single (finProdFinEquiv ((0 : Fin 6), (0 : Fin 256))) (-r * ((c k : ℤ) : Fq)⁻¹) : Vec 6 Fq) j = -r := by
    simp only [scale, j, modNat_pair, divNat_pair]
    rw [ringMul, sum_eq_single 0]
    · simp only [Fin.zero_le, if_true, sub_zero, Pi.single_eq_same]; field_simp
    · intro e _ he
      rw [Pi.single_eq_of_ne (fun h => he (congrArg Prod.snd (finProdFinEquiv.injective h))), mul_zero]
    · simp
  simp only [scale_add, Pi.sub_apply, Pi.add_apply, e]
  ring
/-- The part of the run that does not read `t`. -/
def front (B : Mat → One (Bytes × Vec 6 Fq × Vec 5 Fq)) (A : Mat) : One ((Bytes × Vec 6 Fq × Vec 5 Fq) × (Fin 256 → ℤ) × (Fin 256 → ℤ)) := do
  let y ← B A; let c ← call (y.1, y.2.1); let c' ← call (y.1, y.2.1); pure (y, c, c')
theorem front_any {κ B A r} (hr : r ∈ (lawWith (tables fun _ => κ) (front B A) fun _ => none).support) :
    r.1.2.1 ∈ κ.support ∧ r.1.2.2 = r.1.2.1 := by
  simp only [front, mem_bind, mem_pure] at hr
  obtain ⟨y, hy, c, hc, c', hc', rfl⟩ := hr
  have h := (random_call (fun _ => κ) hc).1
  exact ⟨stays _ _ (stays _ _ nofun hy) hc _ _ h, (random_call (fun _ => κ) hc').2 _ h⟩
theorem front_facts {B A r} (hr : r ∈ (lawWith (tables fun _ => uniformBall) (front B A) fun _ => none).support) :
    r.1.2.1 ∈ Ball ∧ r.1.2.2 = r.1.2.1 := ⟨mem_ball (front_any hr).1, (front_any hr).2⟩
theorem call_any {κ : PMF (Fin 256 → ℤ)} {x : Bytes × Vec 6 Fq} {r}
    (hr : r ∈ (lawWith (tables fun _ => κ) (call x) fun _ => none).support) : r.1 ∈ κ.support :=
  stays _ _ nofun hr _ _ (random_call (fun _ => κ) hr).1
/-- The check of the game. -/
def check (ζ : ℕ) (A : Mat) (t : Vec 6 Fq) (y : Solution) : One Prop := do
  pure (size (centred y.2.1) ≤ ζ ∧ size (centred y.2.2.1) ≤ ζ ∧ size y.2.2.2 ≤ ζ ∧
    (← call (y.1, y.2.1 + A.app y.2.2.1 + scale y.2.2.2 t)) = y.2.2.2)
theorem one_eq (κ ζ B) : stmsisOne κ ζ B = (mean (unif Mat) fun A => mean (unif (Vec 6 Fq)) fun t =>
    win (tables fun _ => κ) (B A t >>= check ζ A t) fun _ => none).toReal := by
  rw [stmsisOne, pr_random]; simp only [win_sample_bind]; rfl
theorem fit_eq (ζ B A t) : fitOne B A t >>= check ζ A t = front B A >>= fun r => pure
    (size (centred (r.1.2.1 - (A.app r.1.2.2 + scale r.2.1 t))) ≤ ζ ∧ size (centred r.1.2.2) ≤ ζ ∧ size r.2.1 ≤ ζ ∧ r.2.2 = r.2.1) := by
  simp only [fitOne, check, front, bind_assoc, pure_bind, add_assoc, sub_add_cancel]
theorem fit_sure (B A t) : win (tables fun _ => uniformBall) (fitOne B A t >>= check 4190208 A t) (fun _ => none) = 1 := by
  rw [fit_eq]
  refine win_eq_one _ fun r hr => ?_
  obtain ⟨y, hy, hr⟩ := mem_bind.1 hr
  rw [mem_pure.1 hr]
  exact ⟨size_half _, size_half _, (ball_facts (front_facts hy).1).1.trans (by norm_num), (front_facts hy).2⟩
theorem fitsOne_holds : FitsOne := by
  have long (y : Mat → Vec 6 Fq → Solution) (κ ζ) (l : ∀ A t, Long ζ (y A t)) : stmsisOne κ ζ (fun A t => pure (y A t)) = 0 :=
    pr_eq_zero _ fun s r hr => by
      simp only [pure_bind, mem_bind, mem_pure] at hr
      obtain ⟨A, -, t, -, c, -, rfl⟩ := hr
      exact fun w => (l _ _).elim (fun l => absurd w.1 (not_le.2 l)) fun l =>
        l.elim (fun l => absurd w.2.1 (not_le.2 l)) fun l => absurd w.2.2.1 (not_le.2 l)
  refine ⟨fun B => ?_, fun B => ?_, fun E => ?_, fun y => ⟨long y, long y _ _⟩⟩
  · refine le_trans (b := ((2 * (724481 : ℕ) + 1) / q : ℝ)) ?_ (by norm_num [q])
    rw [stmsisPublished, one_eq, ← share_real]
    refine ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp [q])) (mean_le _ fun A _ => ?_)
    simp only [fit_eq, win_bind _ (front B A), win_pure]
    refine (mean_comm (unif (Vec 6 Fq)) (lawWith _ (front B A) _) _).trans_le (mean_le _ fun r hr => ?_)
    obtain ⟨k, hk⟩ := (ball_facts (front_facts hr).1).2
    exact (mean_ind_mono _ fun t _ w => w.1).trans (shift_share hk _ _ _)
  · simp only [one_eq, fit_sure, mean_const, ENNReal.toReal_one]
  · rw [one_eq, ← mean_ind, mean_unif_prod]
    refine congrArg ENNReal.toReal (mean_congr _ fun A _ => mean_congr _ fun t _ => ?_)
    unfold onlyIf ind; split_ifs
    · exact fit_sure _ _ _
    · refine win_eq_zero _ fun r hr => ?_
      simp only [check, pure_bind, mem_bind, mem_pure] at hr
      obtain ⟨c, hc, rfl⟩ := hr
      exact fun w => zero_not_mem (w.2.2.2 ▸ mem_ball (call_any hc))

/-! ## Key-only forgery -/
theorem keyIsRead_holds : KeyIsRead :=
  ⟨coin_sure (fun k => k = k) fun _ => rfl, coin_half (fun k => false = k) (by simp), pr_eq_zero _ fun s r hr => by
    obtain ⟨a, -, hr⟩ := mem_bind.1 (show r ∈ (lawWith _ (sample (unif Bool) >>= fun k => pure ((!k) = k)) s).support from hr)
    rw [mem_pure.1 hr]; simp⟩
theorem lowIsHidden_holds : LowIsHidden := by
  refine ⟨fun _ => rfl, fun t t' => ⟨congrArg scaleUp, fun h => ?_⟩, fun W ω => ⟨fun B => ?_, fun χ L => pr_eq_one _ fun s r hr => ?_⟩⟩
  · have := congrArg high (show scaleUp (high t) = scaleUp (high t') from h)
    rwa [high_scaleUp, high_scaleUp] at this
  · have e (A : Mat) : shown false (image A (0, 1)) = shown false (image A 0) := congrArg scaleUp (funext fun i => by
      have one : image A (0, 1) i = 1 := by simp [image, modq_zero, app_zero, modq]
      simp only [high_form, one, image_zero, Pi.zero_apply]; decide)
    simp only [World.nma, SigScheme.nma, World.mldsa, bind_assoc, pure_bind]
    refine (Same.right _ fun a => ((Same.sample_pure _ _).trans ?_).trans (Same.sample_pure _ _).symm).pr _
    rw [e]
  · simp only [World.mldsa, mem_map, mem_bind, mem_pure] at hr
    obtain ⟨_, ⟨a, -, k, -, rfl⟩, rfl⟩ := hr
    rfl
end Common.Ladder.Problems
