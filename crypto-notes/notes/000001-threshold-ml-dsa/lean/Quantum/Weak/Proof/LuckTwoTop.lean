import Quantum.Weak.Proof.LuckTwo
import Quantum.Weak.Proof.PairsLift
/-! # Luck and Thin for one part of the tested set, in a game -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M pr pr_nonneg wsum_sum limit)
open scoped ENNReal
section
variable {Q G α σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V) (h : (x : Q) → σ → Prog G RG (R x × σ))
variable (W test halt : σ → Q → Prop) (w : ℝ)

theorem survey_zero (l f) (k : Tree S Q R α) (s ψ e) :
    fm E val (survey h test halt w (.layer l f k) s (some 0)) (met W) ψ e = M (cut (Meets (W s) l f) ψ) := by
  rw [survey, if_pos rfl, fm_act]; exact measure_met_any W l f s ψ
theorem survey_next (l f) (k : Tree S Q R α) (s ψ e) {i : Option ℕ} (hi : i ≠ some 0) :
    fm E val (survey h test halt w (.layer l f k) s i) (met W) ψ e = fm E val (survey h test halt w k s (i.map (· - 1))) (met W)
      (shift l (adds val h f s e) (scale w (Meets (test s) l f) ψ)) e := by
  rw [survey, if_neg hi, fm_act, Fin.sum_univ_two, trial_zero]
  simp only [fm_layer, fm_ret, met_none, zero_mul, add_zero]
/-- The run that reports the call that ends it. -/
theorem survey_none (t : Tree S Q R α) (ψ s e) :
    fm E val (survey h test halt w t s none) (met W) ψ e = cl2 E val h W test halt w t ψ s e := by
  induction t generalizing ψ s e with
  | ret a => simp [survey, cl2, fm_ret, met_none]
  | draw p k ih => simp only [survey, cl2, fm_draw, ih]
  | ask x k ih =>
    by_cases a : halt s x
    · simp only [survey, cl2, a, if_true, fm_ret]
      by_cases b : W s x
      · rw [if_pos b, met, Textbook.ind, if_pos ⟨_, rfl, x, rfl, b⟩, one_mul]
      · rw [if_neg b, met, Textbook.ind, if_neg, zero_mul]
        rintro ⟨_, hy, y, hy', hy''⟩; rw [Option.mem_some_iff] at hy; subst hy
        exact b ((Set.mem_singleton_iff.1 hy') ▸ hy'')
    · simp only [survey, cl2, a, if_false, fm_after, ih]
  | act m op k ih => simp only [survey, cl2, fm_act, ih]
  | layer l f k ih => rw [survey_next _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp), cl2]; exact ih _ s e
/-- The measured layers meet W with the weight on W, over at most d layers. -/
theorem survey_sum (t : Tree S Q R α) : ∀ (d : ℕ) (ψ s e),
    ∑ i ∈ Finset.range d, fm E val (survey h test halt w t s (some i)) (met W) ψ e ≤ wt2 E val h W test halt w t ψ s e ∧
    ∀ c ok q n, t.Caps c ok q d n →
      wt2 E val h W test halt w t ψ s e ≤ ∑ i ∈ Finset.range d, fm E val (survey h test halt w t s (some i)) (met W) ψ e := by
  induction t with
  | ret a => intro d ψ s e; simp [survey, fm_ret, met_none, wt2]
  | draw p k ih =>
    intro d ψ s e
    simp only [survey, fm_draw, wt2, ← wsum_sum]
    exact ⟨wsum_le fun y _ => (ih y d ψ s e).1, fun c ok q n hc => wsum_le fun y hy => (ih y d ψ s e).2 c ok q n (hc y hy)⟩
  | ask x k ih =>
    intro d ψ s e
    by_cases r : halt s x
    · simp [survey, wt2, r, fm_ret, met_none]
    · simp only [survey, r, if_false, fm_after, wt2, ← wsum_sum]
      exact ⟨wsum_le fun y _ => (ih _ d ψ _ _).1, fun c ok q n hc => wsum_le fun y _ => (ih _ d ψ _ _).2 c ok q _ (hc.2 _)⟩
  | act m op k ih =>
    intro d ψ s e
    simp only [survey, fm_act, wt2]; rw [Finset.sum_comm]
    exact ⟨Finset.sum_le_sum fun o _ => (ih o d _ s e).1, fun c ok q n hc => Finset.sum_le_sum fun o _ => (ih o d _ s e).2 c ok q n (hc.2 o)⟩
  | layer l f k ih =>
    intro d ψ s e
    cases d with
    | zero => exact ⟨by simp, fun c ok q n hc => absurd hc.2.2.1 (by simp)⟩
    | succ d =>
      rw [Finset.sum_range_succ', wt2, add_comm (M _), survey_zero,
        Finset.sum_congr rfl fun i _ => survey_next E val h W test halt w l f k s ψ e (i := some (i + 1)) (by simp)]
      exact ⟨add_le_add (ih d _ s e).1 le_rfl, fun c ok q n hc => add_le_add ((ih d _ s e).2 c ok _ n hc.2.2.2) le_rfl⟩
end

variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {E : Env Q' R'} {i : I'}
  {A : Attacker I Q R α}
/-- A surveyed run as a term. -/
def gterm (L : Layer I R α I' R' α') (A : Attacker I Q R α) (i : I') (W test halt : L.σ → Q → Prop) (w : ℝ) (m : Option ℕ) :
    Term R' L.V := ⟨(surveyed L A test halt w m).shadow i, met W⟩
theorem val_gterm (W test halt w m) : (gterm L A i W test halt w m).val E L.ν =
    .ofReal (chance L E i (surveyed L A test halt w m) (Shows W)) := val_pr _ _ _ _
theorem val_weight (W test halt w) (d : ℕ) : ∑ j ∈ Finset.range d, (gterm L A i W test halt w (some j)).val E L.ν =
    .ofReal (partWeight L E i A W test halt w d) := by
  rw [partWeight, ENNReal.ofReal_sum_of_nonneg fun _ _ => by exact pr_nonneg _ _]
  exact Finset.sum_congr rfl fun j _ => val_gterm W test halt w _

theorem luckTwo : LuckTwo := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F h₀ W rest stop hp ag hit halt X
  have lv (s : L.σ) (x : Q) : Leaves (fun _ => True) (L.host x s) := by
    generalize L.host x s = p
    induction p with
    | ret a => trivial
    | draw p k ih => exact ih
    | ask x k ih => exact ih
  have X0 (w) : 0 ≤ X w := Finset.sum_nonneg fun j _ => by exact pr_nonneg _ _
  have rep (cl : Bool) (w : ℝ) : (⟨(reporter L A cl hit stop w).shadow i, met W⟩ : Term R' L.V).val E L.ν =
      .ofReal (chance L E i (reporter L A cl hit stop w) (Shows W)) := val_pr _ _ _ _
  have vX (w) : ∑ j ∈ Finset.range d, (gterm (withHost L h₀) A i W rest halt w (some j)).val E L.ν = .ofReal (X w) :=
    val_weight (L := withHost L h₀) W rest halt w d
  refine ⟨fun y hy => ?_, fun w w0 w1 => ⟨?_, ?_⟩⟩
  · set w := Real.tanh y
    have w0 : 0 ≤ w := tanh_nonneg' hy
    have w1 : w < 1 := tanh_lt_one' y
    have lifted := F.lift (Finset.range d) ⟨(reporter L A false hit stop w).shadow i, met W⟩
      (fun j => gterm (withHost L h₀) A i W rest halt w (some j)) (fun _ => .ofReal (4 * ((1 + w) / (1 - w)))) 0 0 fun E' F' g e => by
        rw [add_zero, add_zero, at_report F' false hit stop w0 w1.le]
        simp only [gterm, at_survey F' rest halt w0 w1.le _ _ g e hp, ← Finset.mul_sum]
        rw [← wsum_sum, ← wsum_mul]
        refine wsum_le fun r _ => ?_
        have core := luck_two_core (tab E' g) (sure E' g) (h := L.host) (h₀ := h₀) (W := W) (T := hit) (T₂ := rest) (C := halt)
          (I := fun _ => True) (fun s x _ _ => lv s x) (fun s x _ b => ag s x b) (fun _ _ _ => .rfl) (fun _ _ _ b => .inl (.inl b))
          w0 w1 (F'.counts.2 r.1.1) A.start A.start r.1.2 r.2 trivial
        have smp := (survey_sum (tab E' g) (sure E' g) h₀ W rest halt w (A.tree r.1.1) d A.start r.1.2 r.2).2 _ _ _ _ (F'.counts.2 r.1.1)
        rw [sub_self, mass_zero, ENNReal.ofReal_zero, zero_add] at core
        rw [report_two _ _ _ (fun s x b => .inl b) (by nlinarith), if_neg Bool.false_ne_true, zero_mul, add_zero]
        have e1 : ENNReal.ofReal (1 - w ^ 2) = 2 * .ofReal ((1 - w ^ 2) / 2) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
        have e2 : ENNReal.ofReal (4 * ((1 + w) / (1 - w))) = 2 * .ofReal (2 * (1 + w) / (1 - w)) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
        rw [e1, e2, mul_assoc, mul_assoc]
        exact mul_le_mul_right (core.trans (mul_le_mul_right smp _)) _
    have c0 : 0 ≤ 4 * ((1 + w) / (1 - w)) := mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))
    rw [add_zero, add_zero, rep, ← Finset.mul_sum, vX, ← ENNReal.ofReal_mul c0,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg c0 (X0 w)), ratio_tanh y] at lifted
    exact lifted
  · have at3 (E' : Env Q' R') (F' : Sits L E' A o c a k q d n) (g e) :
        Term.at E' ⟨(reporter L A true hit stop w).shadow i, met W⟩ g e = Term.at E' ⟨(reporter L A false hit stop w).shadow i, met W⟩ g e +
          (gterm (withHost L L.host) A i W hit halt w none).at E' g e := by
      rw [at_report F' true hit stop w0 w1, at_report F' false hit stop w0 w1, gterm, at_survey F' hit halt w0 w1 _ _ g e F'.pointwise,
        ← wsum_add]
      refine tsum_congr fun r => congrArg _ ?_
      rw [report_two _ _ _ (fun s x b => .inl b) (by nlinarith), report_two _ _ _ (fun s x b => .inl b) (by nlinarith), survey_none]
      simp; rfl
    have le := F.lift3 ⟨(reporter L A true hit stop w).shadow i, met W⟩ ⟨(reporter L A false hit stop w).shadow i, met W⟩
      (gterm (withHost L L.host) A i W hit halt w none) (gterm (withHost L L.host) A i W hit halt w none) 1 1 0 0 0
      fun E' F' g e => by simp [at3 E' F' g e]
    have ge := F.lift33 ![⟨(reporter L A false hit stop w).shadow i, met W⟩, gterm (withHost L L.host) A i W hit halt w none,
        gterm (withHost L L.host) A i W hit halt w none]
      ![⟨(reporter L A true hit stop w).shadow i, met W⟩, ⟨(reporter L A true hit stop w).shadow i, met W⟩,
        ⟨(reporter L A true hit stop w).shadow i, met W⟩] ![1, 1, 0] ![1, 0, 0] fun E' F' g e => by
        simp [Fin.sum_univ_three, at3 E' F' g e]
    have vg : (gterm (withHost L L.host) A i W hit halt w none).val E L.ν = .ofReal (partCalls L E i A W hit halt w) :=
      val_gterm (L := withHost L L.host) W hit halt w none
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      one_mul, zero_mul, add_zero, rep, vg] at le ge
    have eq := le_antisymm le ge
    rw [← ENNReal.ofReal_add (by exact pr_nonneg _ _) (by exact pr_nonneg _ _)] at eq
    exact (ENNReal.ofReal_eq_ofReal_iff (pr_nonneg _ _) (add_nonneg (pr_nonneg _ _) (pr_nonneg _ _))).1 eq
  · set Y := partCalls (withHost L h₀) E i A W rest halt w
    have C0 : 0 ≤ Y := pr_nonneg _ _
    have V0 : 0 ≤ partCalls L E i A W hit halt w := pr_nonneg _ _
    have lin : ∀ τ : ℝ, 0 < τ → partCalls L E i A W hit halt w ≤ (1 + τ) * Y + (1 + 1 / τ) * (4 * d * X w) := fun τ hτ => by
      have all : ∀ x : ℝ, 0 < x → partCalls L E i A W hit halt w ≤ (1 + τ) * Y + (x + d) * (4 * (1 + 1 / τ) * X w) := fun x hx => by
        set K : ℝ := (1 + 1 / τ) * (4 * (x + d))
        have K0 : 0 ≤ K := by positivity
        let cc : Option ℕ → ℝ≥0∞ := fun | none => .ofReal (1 + τ) | some _ => .ofReal K
        have lifted := F.lift (Finset.insertNone (Finset.range d)) (gterm (withHost L L.host) A i W hit halt w none)
          (gterm (withHost L h₀) A i W rest halt w) cc 0 0 fun E' F' g e => by
            rw [add_zero, add_zero, Finset.sum_insertNone]
            simp only [cc, gterm, at_survey F' hit halt w0 w1 _ _ g e F'.pointwise, at_survey F' rest halt w0 w1 _ _ g e hp,
              ← Finset.mul_sum, survey_none]
            rw [← wsum_sum, ← wsum_mul, ← wsum_mul, ← wsum_add]
            refine wsum_le fun r _ => ?_
            have core := calls_two_core (tab E' g) (sure E' g) (h := L.host) (h₀ := h₀) (W := W) (T := hit) (T₂ := rest) (C := halt)
              (I := fun _ => True) (fun s x _ _ => lv s x) (fun s x _ b => ag s x b) (fun _ _ _ => .rfl) (fun _ _ _ b => .inl (.inl b))
              w0 w1 hτ (A.tree r.1.1) A.start A.start r.1.2 r.2 x hx (F'.counts.2 r.1.1) trivial
            have smp := (survey_sum (tab E' g) (sure E' g) h₀ W rest halt w (A.tree r.1.1) d A.start r.1.2 r.2).2 _ _ _ _
              (F'.counts.2 r.1.1)
            rw [sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add] at core
            refine core.trans (add_le_add le_rfl ?_)
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            exact mul_le_mul_right smp _
        rw [add_zero, add_zero, Finset.sum_insertNone] at lifted
        simp only [cc] at lifted
        have v0 : (gterm (withHost L L.host) A i W hit halt w none).val E L.ν = .ofReal (partCalls L E i A W hit halt w) :=
          val_gterm (L := withHost L L.host) W hit halt w none
        have v1 : (gterm (withHost L h₀) A i W rest halt w none).val E L.ν = .ofReal Y := val_gterm (L := withHost L h₀) W rest halt w none
        rw [v0, v1, ← Finset.mul_sum, vX, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul K0,
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg K0 (X0 w)),
          ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity) (mul_nonneg K0 (X0 w)))] at lifted
        have e : (x + d) * (4 * (1 + 1 / τ) * X w) = K * X w := by simp only [K]; ring
        rw [e]; exact lifted
      have := limit (x := partCalls L E i A W hit halt w) (y := (1 + τ) * Y) (z := 4 * (1 + 1 / τ) * X w) (d := d)
        (by have := X0 w; positivity) fun x hx => all x hx
      linarith [this]
    have s := sqrt_le_of_linear C0 (by have := X0 w; positivity) lin
    rw [show √(4 * d * X w) = 2 * √(d * X w) by
      rw [show (4 : ℝ) * d * X w = 2 ^ 2 * (d * X w) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]] at s
    rw [← Real.sq_sqrt V0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) s 2

theorem thinTwo : ThinTwo := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F κ ω W rest stop μ w h0 hμ hc w0 w1 halt
  have hμ' (s x) : ∑' j, ω j * Textbook.ind (W · s x) j ≤ .ofReal μ :=
    (ENNReal.ofReal_toReal (Textbook.avg_ne_top ω _)).symm.trans_le (ENNReal.ofReal_le_ofReal ((Textbook.pr_eq _ _).symm.trans_le (hμ s x)))
  have atg (E' : Env Q' R') (F' : Sits L E' A o c a k q d n) (g e) (b : κ) (m : Option ℕ) (z : ℝ≥0∞) :
      (mean (tab E' g) ((surveyed L A rest (halt b) w m).shadow i) e fun r => z * met (W b) r.1) =
        z * ∑' r, first L E' i g e r * fm (tab E' g) (sure E' g) (survey L.host rest (halt b) w (A.tree r.1.1) r.1.2 m) (met (W b))
          A.start r.2 := by
    have := at_survey (i := i) F' rest (halt b) w0 w1 m (met (W b)) g e F'.pointwise
    rw [← this]; unfold Term.at mean; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => mul_left_comm _ _ _
  have valg (b : κ) (m : Option ℕ) (z : ℝ≥0∞) : ∑' r, E.law (aside L.ν ((surveyed L A rest (halt b) w m).shadow i)) r * (z * met (W b) r) =
      z * ENNReal.ofReal (chance L E i (surveyed L A rest (halt b) w m) (Shows (W b))) := by
    rw [← val_gterm (E := E) (i := i) (W b) rest (halt b) w m]
    show _ = z * ∑' r, _ * _
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => mul_left_comm _ _ _
  constructor
  · let P : Prog (Q' ⊕ L.Z) (Two R' L.V) (κ × Option (Set Q × L.σ)) := .draw ω fun b => .draw (unif (Fin (d - 1 + 1))) fun j =>
      (fun r => (b, r)) <$> (surveyed L A rest (halt b) w (some j)).shadow i
    let t₀ : Term R' L.V := ⟨P, fun p => (d : ℝ≥0∞) * met (W p.1) p.2⟩
    have lifted := F.lift (∅ : Finset Unit) t₀ (fun _ => ⟨.ret (), fun _ => 0⟩) 0 0 (.ofReal (q * μ)) fun E' F' g e => by
      rw [Finset.sum_empty, zero_add, add_zero]
      show mean (tab E' g) P e (fun r => (d : ℝ≥0∞) * met (W r.1.1) r.1.2) ≤ _
      simp only [P, mean_draw, mean_map, atg E' F' g e]
      calc _ = ∑' b, ω b * ∑' r, first L E' i g e r * ∑ j ∈ Finset.range d,
              fm (tab E' g) (sure E' g) (survey L.host rest (halt b) w (A.tree r.1.1) r.1.2 (some j)) (met (W b)) A.start r.2 := by
            refine tsum_congr fun b => congrArg _ ?_
            rw [wsum_sum, ← draw_sum d, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun j => by ring
        _ ≤ ∑' b, ω b * ∑' r, first L E' i g e r * wt2 (tab E' g) (sure E' g) L.host (W b) rest (fun s x => rest s x ∨ stop s x) w
              (A.tree r.1.1) A.start r.1.2 r.2 :=
            wsum_le fun b _ => wsum_le fun r _ => (survey_sum _ _ _ _ _ _ _ _ _ _ _ _).1.trans
              (wt2_anti _ _ _ (fun s x u => u.imp_left .inr) _ _ _ _)
        _ = ∑' r, first L E' i g e r * ∑' b, ω b * wt2 (tab E' g) (sure E' g) L.host (W b) rest (fun s x => rest s x ∨ stop s x) w
              (A.tree r.1.1) A.start r.1.2 r.2 := wswap _ _ _
        _ ≤ ∑' r, first L E' i g e r * (.ofReal μ * q * M A.start) :=
            wsum_le fun r _ => wt2_apart (tab E' g) (sure E' g) L.host hμ' w0 w1 (F'.counts.2 r.1.1) A.start r.1.2 r.2
        _ = _ := by rw [psum_const, M_start F', mul_one, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]
    rw [Finset.sum_empty, zero_add, add_zero] at lifted
    have hval : t₀.val E L.ν = ∑' b, ω b * ENNReal.ofReal (partWeight L E i A (W b) rest (halt b) w d) := by
      show avg (E.law (aside L.ν P)) _ = _
      simp only [P, aside_draw, law_draw, Common.avg_bind, aside_fmap, law_map, Textbook.avg_map]
      unfold avg
      refine tsum_congr fun b => congrArg _ ?_
      simp only [t₀, valg]
      rw [partWeight, ENNReal.ofReal_sum_of_nonneg (f := fun j => chance L E i (surveyed L A rest (halt b) w (some j)) (Shows (W b)))
        fun j _ => pr_nonneg _ _, ← draw_sum d, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun j => by ring
    rw [hval] at lifted
    exact toReal_tsum_le (fun b => Finset.sum_nonneg fun j _ => by exact pr_nonneg _ _) (by positivity) lifted
  · let P : Prog (Q' ⊕ L.Z) (Two R' L.V) (κ × Option (Set Q × L.σ)) := .draw ω fun b =>
      (fun r => (b, r)) <$> (surveyed L A rest (halt b) w none).shadow i
    let t₀ : Term R' L.V := ⟨P, fun p => 1 * met (W p.1) p.2⟩
    have lifted := F.lift (∅ : Finset Unit) t₀ (fun _ => ⟨.ret (), fun _ => 0⟩) 0 0 (.ofReal (n * μ)) fun E' F' g e => by
      rw [Finset.sum_empty, zero_add, add_zero]
      show mean (tab E' g) P e (fun r => 1 * met (W r.1.1) r.1.2) ≤ _
      simp only [P, mean_draw, mean_map, atg E' F' g e]
      simp only [one_mul, survey_none]
      calc _ ≤ ∑' b, ω b * ∑' r, first L E' i g e r * cnt2 (tab E' g) (sure E' g) L.host (W b) rest (fun s x => rest s x ∨ stop s x) w
              (A.tree r.1.1) A.start r.1.2 r.2 :=
            wsum_le fun b _ => wsum_le fun r _ => by
              rw [show halt b = fun s x => (rest s x ∨ stop s x) ∨ W b s x from funext fun s => funext fun x => propext (by
                simp only [halt]; tauto)]
              exact cl2_le_cnt2 _ _ _ _ _ _ _
        _ = ∑' r, first L E' i g e r * ∑' b, ω b * cnt2 (tab E' g) (sure E' g) L.host (W b) rest (fun s x => rest s x ∨ stop s x) w
              (A.tree r.1.1) A.start r.1.2 r.2 := wswap _ _ _
        _ ≤ ∑' r, first L E' i g e r * (.ofReal μ * n * M A.start) :=
            wsum_le fun r _ => cnt2_apart (tab E' g) (sure E' g) L.host hμ' hc w0 w1 (F'.counts.2 r.1.1) A.start r.1.2 r.2
        _ = _ := by rw [psum_const, M_start F', mul_one, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]
    rw [Finset.sum_empty, zero_add, add_zero] at lifted
    have hval : t₀.val E L.ν = ∑' b, ω b * ENNReal.ofReal (partCalls L E i A (W b) rest (halt b) w) := by
      show avg (E.law (aside L.ν P)) _ = _
      simp only [P, aside_draw, law_draw, Common.avg_bind, aside_fmap, law_map, Textbook.avg_map]
      unfold avg
      refine tsum_congr fun b => congrArg _ ?_
      simp only [t₀, valg]
      rw [one_mul]; rfl
    rw [hval] at lifted
    exact toReal_tsum_le (fun b => by exact pr_nonneg _ _) (by positivity) lifted
end Quantum.Weak
