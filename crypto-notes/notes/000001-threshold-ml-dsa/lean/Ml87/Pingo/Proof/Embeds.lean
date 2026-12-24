import Ml87.Pingo.Proof.Base.Ramp.Embeds
import Ml87.Pingo.Proof.Base.Game.Ramp
import Ml87.Pingo.Proof.Base.Game.Ramp.Normal
import Ml87.Pingo.Proof.Base.Game.Ramp.Proper
import Ml87.Pingo.Proof.Base.Game.Ramp.Vector
import Ml87.Pingo.Proof.Base.Common.Ladder.Rounded
import Ml87.Glaze.JointTest.Proof.Ends
-- In `embeds` the game with a uniform `t` is given the true fraction.
/-! # The hidden part of a ramp key is an MLWE secret, for each row of at most 25 parties -/
set_option exponentiation.threshold 400
noncomputable section
namespace Ml87.Pingo.Hidden
open Classical MeasureTheory Common Common.Gauss Common.Subgaussian _root_.Pingo JointTest Coin Pingo.Ramp Game.Ramp Pingo.Ramp.Proof
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {K : Pingo.Ramp} {a : ℝ × ℝ} {U : Finset (Fin ρ.N)} {Q : Type} {R : Q → Type}

theorem law (size : Shaped ρ) (keep : K.Keeps ρ) (hU : #U = ρ.f) (Ψ : K.Draw ρ → Pair → ℝ≥0∞) :
    let dealt := mean (K.draw ρ) fun d => Ψ (opened U d) (Game.Ramp.hidden U d)
    let fresh := mean (K.draw ρ) fun d =>
      mean (around (√(K.onRow ρ spread).1, √(K.onRow ρ spread).2) (centre U (opened U d))) (Ψ (opened U d))
    dealt ≤ .ofReal (Real.exp (2⁻¹ ^ 300)) * fresh ∧ fresh ≤ .ofReal (Real.exp (2⁻¹ ^ 300)) * dealt := by
  obtain ⟨ft, an, n25⟩ := size
  let P (V : Sets ρ.N (ρ.active - 1)) : Prop := U ⊆ V.1
  let Q (G : Sets ρ.N K.s) : Prop := Disjoint G.1 U
  let holds (G : {G // Q G}) (V : {V // P V}) : Prop := Disjoint V.1.1 G.1.1
  have cH : Fintype.card {V // P V} = (ρ.N - ρ.f).choose (holders ρ) := by
    have := card_between (subset_univ U) (k := ρ.active - 1) (by omega) P (fun _ => True) fun W => by simp [P]
    rw [filter_true, card_univ, card_univ, Fintype.card_fin, hU] at this
    rw [this, holders]; exact Nat.choose_symm_of_eq_add (by omega)
  have cM : Fintype.card {G // Q G} = (ρ.N - ρ.f).choose K.s := by
    have := card_between (empty_subset Uᶜ) (k := K.s) (by simp) Q (fun _ => True) fun W => by
      simp [Q, subset_compl_iff_disjoint_right]
    simpa [card_compl, hU] using this
  have hc (V) : #{G | holds G V} = (holders ρ).choose K.s := by
    have := card_between (empty_subset V.1.1ᶜ) (k := K.s) (by simp) Q (holds · V) fun W => by
      simp only [Q, holds, exists_prop, empty_subset, true_and, subset_compl_iff_disjoint_left]
      exact and_iff_right_of_imp fun h => (h.mono_left V.2).symm
    rw [this, card_compl, V.1.2, Fintype.card_fin, card_empty, holders]
    congr 1; omega
  have hr (G) : #{V | holds G V} = (ρ.N - K.s - ρ.f).choose (ρ.active - 1 - ρ.f) := by
    have := card_between (Y := G.1.1ᶜ) (subset_compl_iff_disjoint_left.2 G.2) (k := ρ.active - 1) (by omega) P (holds G) fun W => by
      simp [P, holds, subset_compl_iff_disjoint_right]
    rw [this, card_compl, G.1.2, Fintype.card_fin, hU]
  have : Nonempty {V // P V} := Fintype.card_pos_iff.1 (cH ▸ Nat.choose_pos (by unfold holders; omega))
  obtain ⟨v1, v2, w1, w2⟩ := keep.pos
  let join (b : {V // ¬ P V} → Pair) (m : {G // ¬ Q G} → Pair) (y : {G // Q G} → Pair) : K.Draw ρ :=
    ⟨fun V => if h : P V then 0 else b ⟨V, h⟩, fun G => ∑ V with Disjoint V.1 G.1, (if h : P V then 0 else b ⟨V, h⟩) +
      if h : Q G then y ⟨G, h⟩ else m ⟨G, h⟩⟩
  have split (F : K.Draw ρ → Pair → ℝ≥0∞) : mean (K.draw ρ) (fun d => F (opened U d) (Game.Ramp.hidden U d)) =
      mean (indep fun _ => wide K.piece) fun b => mean (indep fun _ => wide K.noise) fun m =>
        mean (indep fun _ => wide K.piece) fun p => mean (indep fun _ => wide K.noise) fun n =>
          F (join b m fun G => ∑ V with holds G V, p V + n G) (∑ V, p V) := by
    have (P : Sets ρ.N K.s → PMF Pair) (f : _ → Pair → Pair) :
        (indep fun G => f G <$> P G) = (indep P).map fun n G => f G (n G) := by simp only [indep_eq]; exact pi_map ..
    simp only [Pingo.Ramp.draw, this, mean_bind', mean_map, mean_pure']
    rw [mean_indep_split _ P]
    refine congrArg _ (funext fun b => ?_)
    rw [mean_congr _ fun p _ => mean_indep_split (fun _ : Sets ρ.N K.s => wide K.noise) Q _, mean_comm]
    refine congrArg _ (funext fun m => congrArg _ (funext fun p => congrArg _ (funext fun n => congrArg₂ _ ?_ ?_)))
    · refine congrArg₂ _ (funext fun V => ?_) (funext fun G => ?_)
      · by_cases h : P V <;> simp [h, show (U ⊆ V.1) = P V from rfl]
      · dsimp only
        rw [sum_glue P, add_assoc]
        refine congrArg _ ?_
        split_ifs with h
        · rfl
        · rw [filter_false_of_mem fun V _ (e : Disjoint V.1.1 G.1) => h (e.mono_left V.2).symm, sum_empty, zero_add]
    · simp only [Game.Ramp.hidden]
      rw [sum_glue P, sum_eq_zero fun V hV => dif_pos (mem_filter.1 hV).2, zero_add, filter_true_of_mem fun V _ => V.2]
  have mid (b m y) : centre U (join b m y) =
      ((K.onRow ρ gain).1 • (real (∑ G, y G)).1, (K.onRow ρ gain).2 • (real (∑ G, y G)).2) := by
    have : ∑ G with Disjoint G.1 U, ((join b m y).est G - ∑ V with Disjoint V.1 G.1, (join b m y).piece V) = ∑ G, y G := by
      simp only [join, add_sub_cancel_left]
      rw [sum_glue Q, sum_eq_zero fun V hV => dif_pos (mem_filter.1 hV).2, zero_add, filter_true_of_mem fun V _ => V.2]
    simp only [centre, this]
  have key (b m) := vector (v := (K.piece.1, K.piece.2)) (w := (K.noise.1, K.noise.2)) hc hr (Nat.cast_pos.2 v1) (Nat.cast_pos.2 v2)
    (Nat.cast_pos.2 w1) (Nat.cast_pos.2 w2) keep.least.1 keep.least.2 fun y => Ψ (join b m y)
  have k := loss_le (H := (ρ.N - ρ.f).choose (holders ρ)) ((Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right two_pos (by omega)))
  simp only [cH, cM] at key
  intro dealt fresh
  have e := split fun o _ => mean (around (√(K.onRow ρ spread).1, √(K.onRow ρ spread).2) (centre U o)) (Ψ o)
  simp only [mid] at e
  simp only [dealt, fresh, split Ψ, e, ← mean_mul (indep fun _ : {V // ¬ P V} => wide K.piece),
    ← mean_mul (indep fun _ : {G // ¬ Q G} => wide K.noise)]
  exact ⟨mean_mono _ fun b _ => mean_mono _ fun m _ => (key b m).1.trans (mul_le_mul_left k _),
    mean_mono _ fun b _ => mean_mono _ fun m _ => (key b m).2.trans (mul_le_mul_left k _)⟩
theorem both : ENNReal.ofReal (Real.exp (2⁻¹ ^ 300)) * .ofReal (Real.exp (2⁻¹ ^ 99)) ≤ .ofReal (1 + 2⁻¹ ^ 97) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal ((Real.exp_bound' (n := 1) (by positivity) (by norm_num) one_pos).trans (by norm_num))
variable (E : Env Q R) (G : Reader K ρ Q R)
theorem real_side (size : Shaped ρ) (fit : K.Roomy ρ a) (hU : #U = ρ.f) :
    E.Pr (G.play U) ≤ (1 + 2⁻¹ ^ 97) * Ladder.realR a.1 a.2 (Pingo.Ramp.Proof.plain E G U a) := by
  obtain ⟨keep, a1, a2, r1, r2⟩ := fit
  have e1 : E.law (G.play U) True = mean (unif Mat) fun A => mean (Pingo.Ramp.Proof.first E G A) fun r => mean (K.draw ρ) fun d =>
      last E G A 0 r (opened U d) (Game.Ramp.hidden U d) := by
    simp only [last, zero_add]
    exact (law_sample ..).trans (congrArg _ (funext fun A => (law_first E G A _).trans (congrArg _ (funext fun _ => val_sample ..))))
  have e2 (e : RealPair) : (mean (unif Mat) fun A => mean (pure (image A (Ladder.rounded e))) (Pingo.Ramp.Proof.plain E G U a A (Ladder.fraction e))) =
      mean (unif Mat) fun A => Pingo.Ramp.Proof.plain E G U a A e 0 := congrArg _ (funext fun A => by
    rw [mean_pure', ← zero_add (image A _), ← plain_add]
    exact congrArg (Pingo.Ramp.Proof.plain E G U a A · 0) (Prod.ext (funext fun _ => sub_add_cancel ..) (funext fun _ => sub_add_cancel ..)))
  have main : E.law (G.play U) True ≤ .ofReal (1 + 2⁻¹ ^ 97) *
      ∫⁻ e : RealPair, (mean (unif Mat) fun A => Pingo.Ramp.Proof.plain E G U a A e 0) ∂(normal 7 a.1).prod (normal 8 a.2) := by
    refine le_of_eq_of_le e1 (le_of_le_of_eq ?_ (congrArg _ (lintegral_along E G _ fun A r o j => measurable_near two two _ _).symm))
    rw [← mean_mul]; refine mean_mono _ fun A _ => ?_
    rw [along, ← mean_mul]; refine mean_mono _ fun r _ => ((law size keep hU (last E G A 0 r)).1.trans ?_).trans (mul_le_mul_left both _)
    rw [mul_assoc, ← mean_mul _ (ENNReal.ofReal (Real.exp (2⁻¹ ^ 99)))]
    exact mul_le_mul_right (mean_mono _ fun d _ => (two_steps a1 a2 r1 r2 _ _).1) _
  rw [← lintegral_congr e2] at main
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((lintegral_mono fun e => mean_le_one _ fun A => mean_le_one _ (plain_le E G A _)).trans (by simp)))) main).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl

theorem uniform_side (size : Shaped ρ) (fit : K.Roomy ρ a) (hU : #U = ρ.f) : Ladder.uniformR a.1 a.2 (Pingo.Ramp.Proof.plain E G U a) ≤
    (1 + 2⁻¹ ^ 97) * E.Pr (do G.ideal U (← sample (unif _)) (← sample (unif _))) := by
  obtain ⟨keep, a1, a2, r1, r2⟩ := fit
  let Φ (r : G.X × E.σ) (o : K.Draw ρ) (z : Pair) := mean (unif (Vec 8 Fq)) fun t => val E (G.after r.1 o (frac (z + G.shift r.1 o)) t) r.2
  have e1 (e : RealPair) : (mean (unif Mat) fun A => mean (unif _) (Pingo.Ramp.Proof.plain E G U a A (Ladder.fraction e))) = mean (unif Mat) fun A =>
      along E G U a A fun r o j => mean (around (2, 2) ((1024 : ℝ) • e + 0)) fun k => Φ r o (k + j) := by
    refine mean_congr _ fun A _ => ?_
    have s : mean (unif _) (Pingo.Ramp.Proof.plain E G U a A (Ladder.fraction e)) = mean (unif _) (Pingo.Ramp.Proof.plain E G U a A e) := by
      refine (mean_unif_equiv (Equiv.addRight (image A (Ladder.rounded e))) _).symm.trans (mean_congr _ fun t _ => ?_)
      refine (plain_add E G A _ t _).symm.trans ?_
      exact congrArg (Pingo.Ramp.Proof.plain E G U a A · t) (Prod.ext (funext fun _ => sub_add_cancel ..) (funext fun _ => sub_add_cancel ..))
    have := along_comm E G (U := U) (a := a) (unif (Vec 8 Fq)) A fun t r o j =>
      mean (around (2, 2) ((1024 : ℝ) • e + 0)) fun k => last E G A t r o (k + j)
    refine s.trans (this.trans (congrArg (along E G U a A) (funext₃ fun r o j => ?_)))
    rw [mean_comm]
    refine mean_congr _ fun k _ => ?_
    exact mean_unif_equiv (Equiv.addRight (image A (int (k + j + G.shift r.1 o)))) fun t =>
      val E (G.after r.1 o (frac (k + j + G.shift r.1 o)) t) r.2
  have e2 : E.law (do G.ideal U (← sample (unif _)) (← sample (unif _))) True = mean (unif Mat) fun A =>
      mean (Pingo.Ramp.Proof.first E G A) fun r => mean (K.draw ρ) fun d => Φ r (opened U d) (Game.Ramp.hidden U d) := by
    refine (law_sample ..).trans (congrArg _ (funext fun A => (law_sample ..).trans ?_))
    have e (t) : E.law (G.ideal U A t) True = mean (Pingo.Ramp.Proof.first E G A) fun r => mean (K.draw ρ) fun d =>
        val E (G.after r.1 (opened U d) (frac (Game.Ramp.hidden U d + G.shift r.1 (opened U d))) t) r.2 :=
      (law_first E G A _).trans (congrArg _ (funext fun _ => val_sample ..))
    simp only [e, mean_comm (unif (Vec 8 Fq)), Φ]
  have main : (∫⁻ e : RealPair, (mean (unif Mat) fun A => mean (unif _) (Pingo.Ramp.Proof.plain E G U a A (Ladder.fraction e)))
      ∂(normal 7 a.1).prod (normal 8 a.2)) ≤ .ofReal (1 + 2⁻¹ ^ 97) * E.law (do G.ideal U (← sample (unif _)) (← sample (unif _))) True := by
    rw [lintegral_congr e1, lintegral_along E G _ fun A r o j => measurable_near two two _ _, e2, ← mean_mul]
    refine mean_mono _ fun A _ => ?_
    rw [along, ← mean_mul]
    refine mean_mono _ fun r _ => le_trans ?_ (mul_le_mul_left both _)
    rw [mul_comm (ENNReal.ofReal (Real.exp (2⁻¹ ^ 300))), mul_assoc]
    refine le_trans ?_ (mul_le_mul_right (law size keep hU (Φ r)).2 _)
    rw [← mean_mul]
    exact mean_mono _ fun d _ => (two_steps a1 a2 r1 r2 _ _).2
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) main).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl

theorem embeds_le (size : Shaped ρ) (fit : K.Roomy ρ a) (hU : #U = ρ.f) : E.Pr (G.play U) ≤ (1 + 2⁻¹ ^ 14) *
    (mlweC a (reading E rounding (G.reduce U a)) + E.Pr do G.ideal U (← sample (unif _)) (← sample (unif _))) := by
  refine (real_side E G size fit hU).trans ?_
  have r := real_le (D := Pingo.Ramp.Proof.plain E G U a) a
  have u := uniform_side E G size fit hU
  rw [← reading_eq E G] at r
  have m0 : 0 ≤ mlweC a (reading E rounding (G.reduce U a)) := abs_nonneg _
  have b0 := E.pr_nonneg (do G.ideal U (← sample (unif _)) (← sample (unif _)))
  generalize mlweC a _ = x at *
  generalize Ladder.realR a.1 a.2 _ = y at *
  generalize Ladder.uniformR a.1 a.2 _ = w at *
  generalize E.Pr _ = z at *
  norm_num at r u ⊢
  linarith
theorem embeds : Embeds := by
  intro ρ K U a Q R E G size fit hU D
  have e : D = normalForm (Pingo.Ramp.Proof.plain E G U a) := reading_eq E G
  have meas (A b) : Measurable (Pingo.Ramp.Proof.plain E G U a A · b) := measurable_along E G A fun r o j => measurable_near two two _ _
  have f := normalForm_fit (D := Pingo.Ramp.Proof.plain E G U a) meas (plain_le E G)
  refine ⟨embeds_le E G size fit hU, e ▸ f.1, e ▸ f.2, measurable_rounding, fun o n m h h' M b => ?_⟩
  by_cases c : Regular M.1
  · rw [Reader.reduce, if_pos c]; exact calls_seq (h _) fun x _ _ _ _ => h' ..
  · rw [Reader.reduce, if_neg c]; trivial

theorem swap (f : Rho × Mat → Common.P Prop) : chance (sample (unif (Rho × Mat)) >>= f) =
    mean (unif Mat) fun A => mean (unif Rho) fun r => chance (f (r, A)) := by rw [chance_sample, mean_unif_prod, mean_comm]
/-- The game of a dealer is the game on a deal. -/
theorem play_dealer (shape : Shape) (size : Shaped ρ) (keep : K.Keeps ρ) (D : K.Draw ρ × Pair → World.rom.Distinguisher (Vec 8 Fq)) :
    (Pr do let x ← sample (unif (Rho × Mat)); let d ← sample ((K.deal ρ shape).map fun d => (K.seen U d.1, d.2)); D d.1 x (image x.2 d.2)) =
      World.rom.Pr ((dealer D).play U) := by
  obtain ⟨ft, an, n25⟩ := size
  refine Eq.trans (congrArg ENNReal.toReal ?_) (World.rom_pr _).symm
  refine (swap _).trans (Eq.trans (congrArg _ (funext fun A => Eq.trans (congrArg _ (funext fun r => ?_)) (chance_sample ..).symm))
    (chance_sample ..).symm)
  refine (chance_sample ..).trans (Eq.trans ?_ (chance_sample ..).symm)
  simp only [Pingo.Ramp.deal, mean_map, mean_map', seen_deal shape _ keep.size (by omega) an]
  exact congrArg _ (funext fun d => by rw [total_eq U d]; rfl)
/-- On a uniform vector a key-only forger gives a solution of SelfTargetMSIS. -/
theorem uniform_le {X : Type} (known : PMF X) (B : X → KeyOnly.Public → Common.P (Bytes × Sig)) :
    (Pr do let x ← sample (unif (Rho × Mat)); let o ← sample known; accepting B o x (← sample (unif _))) ≤ World.rom.stmsis87 (solving known B) := by
  have e := (JointTest.Proof.ends _ B).1 (known.map (·, 0))
  rw [PMF.map_comp, show ((fun x : _ × Pair => x.1) ∘ fun x => (x, 0)) = id from rfl, PMF.map_id, decides] at e
  have same := JointTest.Proof.pr_same (Prog.Same.right (sample (unif (Rho × Mat))) fun x =>
    Prog.Same.sample_map known (·, (0 : Pair)) fun d => sample (unif _) >>= accepting B d.1 x)
  have cancel {x y z : ℝ} (h : x ≤ x - y + z) : y ≤ z := by linarith
  exact same.symm.trans_le (cancel e)
/-- Key-only forgery under a dealt key on a ramp. -/
theorem keyOnly_le (shape : Shape) (size : Shaped ρ) (fit : K.Roomy ρ a) (hU : #U = ρ.f)
    (B : K.Draw ρ × Pair → KeyOnly.Public → Common.P (Bytes × Sig)) :
    keyOnly ((K.deal ρ shape).map fun d => (K.seen U d.1, d.2)) B ≤
      (1 + 2⁻¹ ^ 14) * (advantage U a (accepting B) + World.rom.stmsis87 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)) := by
  have h := embeds_le World.rom.env (dealer (accepting B)) size fit hU
  have keep := fit.1
  refine (play_dealer shape size keep (accepting B)).trans_le (h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (sameProblem _ a _ _ measurable_rounding).ge (le_of_eq_of_le ?_ (uniform_le _ B))) (by norm_num)))
  obtain ⟨ft, an, n25⟩ := size
  refine (World.rom_pr _).trans (congrArg ENNReal.toReal ?_)
  refine (chance_sample ..).trans (Eq.trans (congrArg _ (funext fun A => ?_)) (swap _).symm)
  refine (chance_sample ..).trans ((congrArg _ (funext fun t => chance_sample ..)).trans ((mean_comm ..).trans
    (congrArg _ (funext fun r => Eq.trans ?_ (chance_sample ..).symm))))
  simp only [Pingo.Ramp.deal, mean_map, mean_map', seen_deal shape _ keep.size (by omega) an]
  refine (congrArg _ (funext fun t => chance_sample ..)).trans ((mean_comm ..).trans (congrArg _ (funext fun d => ?_)))
  rw [total_eq U d]
  exact (chance_sample ..).symm
end Ml87.Pingo.Hidden
