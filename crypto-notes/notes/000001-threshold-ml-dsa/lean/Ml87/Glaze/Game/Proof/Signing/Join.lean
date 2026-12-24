import Ml87.Glaze.Game.Proof.Signing.Count
import Ml87.Glaze.Game.Proof.Signing.Figure
import Ml87.Glaze.Game.Proof.Signing.Freshens
import Ml87.Glaze.Game.Honest.Main
-- A copy of `Glaze.Game.Proof.Signing.Join` at the constants of ML-DSA-87.
/-! # The rate of signing: the steps joined -/
noncomputable section
namespace Glaze.Game.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian JointTest JointTest.Proof Classical Real Prem Run
open Finset hiding image pi
open scoped ENNReal
variable {Γ : Setting} {S : Finset (Party Γ.ρ)} {k : Public} {d : Deal Γ.ρ}

theorem pickFrom_fit (R : JointTest.Rules) (k y o x) : ∀ p ∈ pickFrom R k y o x, Fit p.c := fun p hp => by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hp
  have := pick_fit R k hj
  simpa only using this
theorem mean_freshly (R : JointTest.Rules) (k x) (F : Option Pick → ℝ≥0∞) : mean (freshly R k x) F =
    mean (Common.unif (Fin 64 → Out)) fun y => mean (Common.unif (Fin 64 → Out)) fun o => F (pickFrom R k y o x) := by
  simp only [freshly, mean_bind', mean_pure']; rfl
theorem finds (R : JointTest.Rules) (k x) : (mean (freshly R k x) fun p => ind (p ≠ none)).toReal = 1 - (1 - fitShare) ^ 64 := by
  have e (y o) : ind (pickFrom R k y o x ≠ none) = ind ¬ ∀ j, ¬ Fit (sampleInBall (o j)) :=
    ind_congr (not_congr (Option.map_eq_none_iff.trans (pick_none R k)))
  simp only [mean_freshly, e, mean_const]
  rw [mean_not, unif_pi, mean_all _ fun o => ¬ Fit (sampleInBall o), mean_not,
    ENNReal.toReal_sub_of_le (pow_le_one' tsub_le_self _) ENNReal.one_ne_top, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (mean_ind_le_one ..) ENNReal.one_ne_top, ENNReal.toReal_one, fitShare]
theorem formatAt_le (w p) : formatAt S k d w p ≤ 1 := mul_le_one' (mean_ind_le_one ..) tsub_le_self
theorem elim_le {f : Pick → ℝ≥0∞} (h : ∀ p, f p ≤ 1) (o : Option Pick) : o.elim 0 f ≤ ind (o ≠ none) := by
  cases o with
  | none => exact zero_le
  | some p => exact (h p).trans (ind_pos (Option.some_ne_none p)).ge
theorem steers_of (fr : Freshens) : Steers := fun Γ k => ⟨fun t mu x => by
  rw [Env.Pr, Env.law_map, ← mean_ind_true, mean_map, ← finds (Γ.rules t) k x]
  exact (abs_mean_sub_le _ _ fun _ => ind_le_one _).trans (fr.1 Γ t k mu x), fun S d => by
  have h (x) : mean (freshly (Γ.rules #S) k x) (fun p => ind (p ≠ none)) = .ofReal (1 - (1 - fitShare) ^ 64) := by
    rw [← finds (Γ.rules #S) k x, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
  refine ENNReal.toReal_le_of_le_ofReal (finds (Γ.rules #S) k 0 ▸ ENNReal.toReal_nonneg) (mean_le _ fun w _ => ?_)
  exact (mean_mono _ fun p _ => elim_le (formatAt_le _) p).trans_eq (h _)⟩

section Attempt
variable (acc : Accepts) (rel : Releases) (good : Good S k d)
include rel good
theorem fresh_passes : mean (fresh S k d) (fun t => ind (t.2 ≠ none)) ≤ .ofReal (0.98 * exp (-((Γ.row #S).level / 1000))) := by
  simp only [fresh, mean_bind]
  exact mean_le _ fun y _ => mean_le _ fun o _ => (rel Γ S k d _ good (pickFrom_fit _ k y o)).2.1
theorem fresh_fits : mean (fresh S k d) (fun t => ind ¬ t.1) ≤ 2⁻¹ ^ 180 := by
  simp only [fresh, mean_bind]
  exact mean_le _ fun y _ => mean_le _ fun o _ => (rel Γ S k d _ good (pickFrom_fit _ k y o)).2.2
include acc
theorem fresh_signs (pinned : Pinned k.1.2) :
    exp (-((Γ.row #S).level / 1000)) * (0.969 * formatShare S k d - 0.01) ≤ (mean (fresh S k d) fun t => ind (t.2.join ≠ none)).toReal := by
  set e := exp (-((Γ.row #S).level / 1000) : ℝ)
  have e0 : 0 < e := exp_pos _
  have one (y o) : .ofReal (0.9693 * e) * mean (indep fun _ : S => inside) (fun w =>
      (pickFrom (Γ.rules #S) k y o (∑ i, cells (w i))).elim 0 (formatAt S k d (∑ i, w i))) ≤
      mean (trial (pickFrom (Γ.rules #S) k y o) S k d) (fun t => ind (t.2.join ≠ none)) + .ofReal (0.01 * e) := by
    rw [indep_eq_pi]
    refine (mul_le_mul_right (mean_mono _ (g' := fun w => (pickFrom (Γ.rules #S) k y o (∑ i, cells (w i))).elim 0 (fun p =>
      mean (released S k d w p.c) fun y => ind (Takes k d p (∑ i, (parts (y i)).1))) + .ofReal 0.0031) fun w _ => ?_) _).trans ?_
    · have f := pickFrom_fit (Γ.rules #S) k y o (∑ i, cells (w i))
      generalize pickFrom (Γ.rules #S) k y o (∑ i, cells (w i)) = z at f
      cases z with
      | none => exact zero_le
      | some p => exact acc Γ S k d w p good pinned (f p rfl)
    · rw [mean_add_const, mul_add]
      refine (add_le_add_left (rel Γ S k d _ good (pickFrom_fit _ k y o)).1 _).trans ?_
      rw [add_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add_right (ENNReal.ofReal_le_ofReal (by nlinarith)) _
  have all : .ofReal (0.9693 * e) * (mean (indep fun _ : S => inside) fun w => mean (freshly (Γ.rules #S) k (∑ i, cells (w i))) fun p =>
      p.elim 0 (formatAt S k d (∑ i, w i))) ≤ mean (fresh S k d) (fun t => ind (t.2.join ≠ none)) + .ofReal (0.01 * e) := by
    simp only [mean_freshly, fresh, mean_bind]
    rw [mean_comm, ← mean_mul, ← mean_add_const]
    refine mean_mono _ fun y _ => ?_
    rw [mean_comm, ← mean_mul, ← mean_add_const]
    exact mean_mono _ fun o _ => one y o
  have := toReal_le_add_ofReal (mean_ind_ne_top _ _) (by positivity) all
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← formatShare] at this
  have φ : 0 ≤ formatShare S k d := ENNReal.toReal_nonneg
  nlinarith [mul_nonneg e0.le φ]
theorem fresh_block (pinned : Pinned k.1.2) : .ofReal ((Γ.row #S).gain Γ.ρ.K * (formatShare S k d - 0.011)) ≤
    mean (each Γ.ρ.K fun _ => fresh S k d) fun u => ind (((List.ofFn u).findSome? (·.2)).join ≠ none) := by
  refine le_trans ?_ (block_ge _ (fresh_passes rel good) _)
  have p := fresh_signs acc rel good pinned
  have e1 := exp_level_le (Γ.row #S)
  unfold Row.gain
  set e := exp (-((Γ.row #S).level / 1000) : ℝ)
  have e0 : 0 < e := exp_pos _
  have a0 : 0 ≤ 1 - 0.98 * e := by linarith
  rw [← ENNReal.ofReal_toReal (mean_ind_ne_top (fresh S k d) _), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  simp only [← ENNReal.ofReal_pow a0]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => pow_nonneg a0 _, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have g := mul_neg_geom_sum (1 - 0.98 * e) Γ.ρ.K
  have s0 : 0 ≤ ∑ n ∈ range Γ.ρ.K, (1 - 0.98 * e) ^ n := sum_nonneg fun _ _ => pow_nonneg a0 _
  rw [← g]
  refine le_trans (le_of_eq (b := e * (0.969 * (formatShare S k d - 0.011)) * ∑ n ∈ range Γ.ρ.K, (1 - 0.98 * e) ^ n) (by ring)) ?_
  exact mul_le_mul_of_nonneg_right (le_trans (by nlinarith) p) s0
end Attempt

theorem small_le {a b c : ℕ} (h : c < a) (h' : c < b) : (2⁻¹ ^ a + 2⁻¹ ^ b : ℝ≥0∞) ≤ 2⁻¹ ^ c := by
  have (n : ℕ) (h : c < n) : (2⁻¹ ^ n : ℝ≥0∞) ≤ 2⁻¹ ^ (c + 1) := pow_le_pow_of_le_one zero_le (by simp) h
  refine (add_le_add (this a h) (this b h')).trans_eq ?_
  rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
theorem mostSteady_of (thin : ThinMostly) (pins : ThinPins) : MostSteady := by
  refine (mean_ind_mono _ (E' := fun A => ¬ Thin A ∨ ¬ Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A) fun A _ h => ?_).trans
    ((mean_ind_or_le ..).trans ((add_le_add thin JointTest.goodMatrices).trans ?_))
  · by_contra c
    obtain ⟨a, b⟩ := not_or.1 c
    exact h ⟨by simpa only [one_div, inv_pow] using not_not.1 b, pins A (not_not.1 a)⟩
  · rw [one_div, ENNReal.inv_pow]; exact small_le (by norm_num) (by norm_num)
theorem good_of {r} {a : Rho × Mat} (row : Γ.Δ.OnRows) (haar : Γ.R.NearHaar) (sound : Γ.Δ.Sound r) (size : #S = (Γ.row #S).T') (listed : Γ.Δ.listed S)
    (fine : Steady a.2) (pass : Γ.Δ.pass d) : Good S (a, image a.2 d.secret) d := ⟨row _, haar, size, sound.check d pass S size listed, fine.1, rfl⟩
theorem tiny_le : ((2⁻¹ ^ 370 : ℝ≥0∞)).toReal ≤ 1 / 10 ^ 7 := by
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 30 ≤ 370 by norm_num)).trans (by norm_num)
open Fresh in
/-- The run under one key, against fresh attempts. -/
theorem plain_at (J : Job Γ) (few : J.B * Γ.ρ.K < 2 ^ 16) (P : Public → Prop) (f : Public × Deal Γ.ρ → ℝ≥0∞)
    (h : ∀ x ∈ (signingKey Γ).support, f x = 0 ∨ P x.1 ∧ Good J.S x.1 x.2 ∧ f x + 2⁻¹ ^ 300 ≤
      mean (each J.B fun _ => each Γ.ρ.K fun _ => fresh J.S x.1 x.2) fun t => ind (outcome t ≠ none)) :
    mean (signingKey Γ) f ≤ mean ((world Γ).env.law J.plain) fun r => ind (r.2 ≠ none ∧ P r.1) := by
  have e : mean ((world Γ).env.law J.plain) (fun r => ind (r.2 ≠ none ∧ P r.1)) = mean (signingKey Γ) fun x =>
      mean (lawWith (ro (Fresh.laws Γ)) (digest (world Γ).hash x.1.pk J.M) fun _ => none) fun r =>
        mean (lawWith (ro (Fresh.laws Γ)) (each J.B fun _ => each Γ.ρ.K fun _ => plainAttempt J.S x.1 x.2 r.1) r.2) fun t =>
          ind (outcome t.1 ≠ none ∧ P x.1) := by
    simp only [mean_world, Job.plain, signingKey, mean_bind', mean_pure']
    iterate 2 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
    iterate 2 refine (mean_lawWith_seq ..).trans (congrArg _ (funext fun _ => ?_))
    exact mean_lawWith_pure ..
  rw [e]
  refine mean_mono _ fun x hx => ?_
  obtain z | ⟨p, good, le⟩ := h x hx
  · exact z.trans_le zero_le
  simp only [p, and_true]
  refine le_mean _ fun r hr => (ENNReal.add_le_add_iff_right (a := 2⁻¹ ^ 300) (by simp)).1 (le.trans
    (((((near_attempt good r.1 (2 ^ 24)).each _ Γ.ρ.K).each _ J.B).2 r.2 ?_ _ fun _ => ind_le_one _).trans (add_le_add_right ?_ _)))
  · have := ro_table_grows _ (Prog.Calls.digest (k := 1) (fun _ => .call_one _) x.1.pk J.M).law (fun _ => rfl) _ r hr
    rw [size_empty, zero_add] at this
    refine (add_le_add_left this _).trans ?_
    rw [← Nat.cast_add, Nat.cast_le, ← mul_assoc]
    omega
  · rw [← mul_assoc, ← Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
    refine (mul_le_mul_left (Nat.cast_le.2 few.le) _).trans ?_
    rw [Nat.cast_pow, Nat.cast_two, ← mul_assoc, ← pow_add]
    exact (halves 40 337).trans_le (pow_le_pow_of_le_one zero_le (by norm_num) (by norm_num))
variable (acc : Accepts) (rel : Releases)
include acc rel
theorem signRate_of (fr : Freshens) : SignRate := fun Γ r S a d mu _ row haar sound size listed fine pass => by
  have good := good_of row haar sound size listed fine pass
  have p := fresh_signs acc rel good fine.2
  have q := toReal_le_add (mean_ind_ne_top _ _) (by simp) (fr.2.1 Γ S _ d mu (fun t => ind (t.2.join ≠ none)) good fun _ => ind_le_one _)
  have e := le_exp_level (row #S)
  have s := tiny_le
  intro k
  rw [Env.Pr, Env.law_map, ← mean_ind_true, mean_map]
  linarith
theorem plain_under {Qa Qs r} (J : Job Γ) (row : Γ.Δ.OnRows) (haar : Γ.R.NearHaar) (sound : Γ.Δ.Sound r) (fits : J.Fits Qa Qs) (P : Public → Prop) :
    mean (signingKey Γ) (fun x => ind (P x.1 ∧ Steady x.1.1.2) * (1 - J.miss x - 2⁻¹ ^ 160)) ≤
      mean ((world Γ).env.law J.plain) fun r => ind (r.2 ≠ none ∧ P r.1) := by
  refine plain_at J fits.2.1 P _ fun x hx => ?_
  by_cases g : P x.1 ∧ Steady x.1.1.2
  swap; · exact .inl (by rw [ind_neg g, zero_mul])
  have good : Good J.S x.1 x.2 := by
    obtain ⟨a, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain ⟨d, hd, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
    exact good_of row haar sound fits.1 fits.2.2.2.2 g.2 (given_passes (fun z => by simpa [z] using sound.rate) hd)
  have η : ((J.B * Γ.ρ.K : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 180 ≤ 2⁻¹ ^ 164 := by
    have : ((J.B * Γ.ρ.K : ℕ) : ℝ≥0∞) ≤ 2 ^ 16 := by exact_mod_cast fits.2.1.le
    exact (mul_le_mul_left this _).trans_eq (Fresh.halves 16 164)
  have one : 1 ≤ mean (each J.B fun _ => each Γ.ρ.K fun _ => fresh J.S x.1 x.2) (fun t => ind (outcome t ≠ none)) + (J.miss x + 2⁻¹ ^ 164) := by
    rw [← mean_ind_add_not (each J.B fun _ => each Γ.ρ.K fun _ => fresh J.S x.1 x.2) fun t => outcome t ≠ none]
    refine add_le_add_right ((outcome_none _ _ _ (fresh_fits rel good)).trans (add_le_add ?_ η)) _
    exact pow_le_pow_left' (tsub_le_tsub_left (fresh_block acc rel good g.2.2) _) _
  rw [ind_pos g, one_mul]
  refine (eq_or_ne _ 0).imp_right fun pos => ⟨g.1, good, ?_⟩
  have lt := (tsub_eq_zero_iff_le.not.1 pos)
  refine (ENNReal.add_le_add_iff_right (a := 2⁻¹ ^ 164) (by simp)).1 ?_
  rw [add_assoc]
  refine (add_le_add_right (small_le (c := 160) (by norm_num) (by norm_num)) _).trans ?_
  rw [tsub_add_cancel_of_le (not_le.1 lt).le, tsub_le_iff_right, add_assoc, add_comm (2⁻¹ ^ 164)]
  exact one
theorem blocksUnder_of : BlocksUnder := fun Γ Qa Qs C J _ P key row haar sound fits =>
  (ENNReal.toReal_mono (mean_ind_ne_top _ _) (plain_under acc rel J row haar sound fits P)).trans ((Honest.runs Γ Qa Qs C J key row fits).1 ▸
    returns_le _ _ C _ J.M (fun _ _ h p => ⟨h, p⟩) (Honest.correct Γ Qa Qs C J).1)
variable (most : MostSteady)
include most
theorem plain_signs {Qa Qs r} (J : Job Γ) (row : Γ.Δ.OnRows) (haar : Γ.R.NearHaar) (sound : Γ.Δ.Sound r) (fits : J.Fits Qa Qs) :
    1 - J.misses ≤ (mean ((world Γ).env.law J.plain) fun r => ind (r.2 ≠ none ∧ True)).toReal := by
  have few : mean (signingKey Γ) (fun x => ind ¬ Steady x.1.1.2) ≤ 2⁻¹ ^ 24 := by
    simp only [signingKey, mean_bind', mean_pure', mean_const, mean_unif_prod]
    exact most
  have main : 1 ≤ mean ((world Γ).env.law J.plain) (fun r => ind (r.2 ≠ none ∧ True)) + (mean (signingKey Γ) J.miss + 2⁻¹ ^ 23) := by
    calc (1 : ℝ≥0∞) = mean (signingKey Γ) fun _ => 1 := (mean_const ..).symm
      _ ≤ mean (signingKey Γ) (fun x => ind (True ∧ Steady x.1.1.2) * (1 - J.miss x - 2⁻¹ ^ 160) + (J.miss x + 2⁻¹ ^ 160)) +
          mean (signingKey Γ) fun x => ind ¬ Steady x.1.1.2 := mean_le_add_bad _ (fun _ => le_rfl) fun x hx g => by
        rw [ind_pos ⟨trivial, not_not.1 g⟩, one_mul, tsub_tsub]; exact le_tsub_add
      _ ≤ _ := by
        rw [mean_add, mean_add_const]
        refine (add_le_add (add_le_add_left (plain_under acc rel J row haar sound fits fun _ => True) _) few).trans ?_
        rw [add_assoc, add_assoc]
        exact add_le_add_right (add_le_add_right (small_le (by norm_num) (by norm_num)) _) _
  have m : mean (signingKey Γ) J.miss ≠ ⊤ := mean_ne_top _ fun _ => pow_le_one' tsub_le_self _
  have := toReal_le_add (mean_ind_ne_top _ _) (ENNReal.add_ne_top.2 ⟨m, by simp⟩) main
  rw [ENNReal.toReal_add m (by simp), ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one] at this
  exact sub_le_iff_le_add.2 this
theorem blocks_of : Blocks := fun Γ Qa Qs C J _ key row haar sound fits =>
  (plain_signs acc rel most J row haar sound fits).trans ((Honest.runs Γ Qa Qs C J key row fits).1 ▸
    returns_le _ _ C _ J.M (Q := fun _ => True) (fun _ _ h _ => ⟨h, trivial⟩) (Honest.correct Γ Qa Qs C J).1)
theorem blocks₂_of : Blocks₂ := fun Γ Qa Qs Qr C J last _ key row haar sound fits cap hl hc =>
  (plain_signs acc rel most J row haar sound fits).trans (Honest.runs₂ Γ Qa Qs Qr C J last key row fits cap hl hc ▸
    returns_le _ _ C _ J.M (Q := fun _ => True) (fun _ _ h _ => h) (Honest.correct₂ Γ Qa Qs Qr C J last).1)
theorem blocks₃_of : Blocks₃ := fun Γ Qa Qs Qr C J last _ key row haar sound fits cap hl hc => by
  have a := plain_signs acc rel most J row haar sound fits
  have b := (abs_le.1 ((abs_mean_sub_le _ _ (φ := fun r => ind (r.2 ≠ none ∧ True)) fun _ => ind_le_one _).trans
    (Honest.runs₃ Γ Qa Qs Qr C J last key row (nearHaarTame _ haar) fits cap hl hc))).1
  have c := returns_le _ _ C _ J.M (P := fun ok _ => ok ∧ True) (Q := fun _ => True) (fun _ _ h _ => ⟨h, trivial⟩) (Honest.correct₃ Γ Qa Qs Qr C J last).1
  have K := (rows_gain _ key).2.1.1
  have B : (J.B : ℝ) ≤ 2 ^ 16 := by exact_mod_cast (Nat.le_mul_of_pos_right _ K).trans fits.2.1.le
  have T : (#J.S : ℝ) ≤ 2 ^ 5 := by exact_mod_cast (fits.1.trans_le (rows_gain _ (row _)).2.1.2).trans (by norm_num)
  have : (#J.S * J.B * 2⁻¹ ^ 369 : ℝ) ≤ 2⁻¹ ^ 340 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul T B (by positivity) (by positivity)) (by positivity)).trans (by
      rw [show 369 = 29 + 340 from rfl, pow_add, ← mul_assoc]; exact mul_le_of_le_one_left (by positivity) (by norm_num))
  have step {a u v x y : ℝ} (h1 : a ≤ u) (h2 : -y ≤ v - u) (h3 : y ≤ x) : a - x ≤ v := by linarith
  exact (step a b this).trans c

end Glaze.Game.Signing
