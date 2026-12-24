import Ml87.Glaze.Game.Proof.Untested.StrictPlan
import Ml87.Glaze.Game.Proof.Untested.Join
import Ml87.Glaze.Common.Tools.Renyi
-- A copy of `Glaze.Game.Proof.Untested.StrictJoin` at the constants of ML-DSA-87.
/-! # The same network against all rules: the claims from their parts -/
set_option exponentiation.threshold 300
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly MeasureTheory Function Classical JointTest Glaze.Game.Run Real
open Finset hiding image
open scoped ENNReal
open Join
variable {Γ : Setting} {P : Probe Γ} (g : Run.Table Γ)
namespace StrictJoin
theorem root_le {p x : ℝ≥0∞} (hp : p ≠ ⊤) (hx : x ≠ ⊤) (h : p ^ 64 ≤ 2 * x ^ 63) : p ≤ 2⁻¹ ^ 62 + 2 * x := by
  lift p to NNReal using hp
  lift x to NNReal using hx
  have h' : (p : ℝ) ^ 64 ≤ 2 * x ^ 63 := by exact_mod_cast h
  have : (p : ℝ) ≤ 2⁻¹ ^ 62 + 2 * x := by
    by_contra c
    have x0 := x.coe_nonneg
    have a : (2⁻¹ : ℝ) ^ 62 < p := by linarith
    have b : (2 * x : ℝ) ^ 63 ≤ p ^ 63 := pow_le_pow_left₀ (by positivity) (by linarith [show (0 : ℝ) < 2⁻¹ ^ 62 by positivity]) _
    have d := mul_lt_mul_of_pos_right a (pow_pos (lt_trans (by positivity) a) 63)
    rw [mul_pow] at b
    rw [← pow_succ'] at d
    linarith [mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 2⁻¹ ^ 62 by positivity), show (2⁻¹ : ℝ) ^ 62 * (2 ^ 63 * x ^ 63) = 2 * x ^ 63 by ring]
  rw [half_pow, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal this
theorem factor_le {n : ℕ} (h : n ≤ 2 ^ 64) : (1 + 2⁻¹ ^ 65 : ℝ≥0∞) ^ n ≤ 2 := by
  rw [half_pow, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 2]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) ((add_comm ..).trans_le (add_one_le_exp _)) n).trans ?_)
  have l : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h
  rw [← exp_nat_mul, ← le_log_iff_exp_le two_pos]
  nlinarith [log_two_gt_d9]
theorem error_le {n : ℕ} (h : n ≤ 2 ^ 64) : (n * 2⁻¹ ^ 163 : ℝ≥0∞) ≤ 2⁻¹ ^ 99 := by
  have l : (n : ℝ≥0∞) ≤ 2 ^ 64 := by exact_mod_cast h
  refine (mul_le_mul_left l _).trans_eq ?_
  rw [show 163 = 64 + 99 from rfl, pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
/-- An event on many pools, against simulated pools. -/
theorem lists_le {α : Type} {p q s : PMF (Option α)} (c : Coupled Eq 1 (2⁻¹ ^ 163) p q) (r : renyi 64 q s ≤ 1 + 2⁻¹ ^ 65) {n : ℕ} (few : n ≤ 2 ^ 64)
    (E : List α → Prop) : mean (listLaw p n) (fun l => ind (E l)) ≤ 2 * mean (listLaw s n) (fun l => ind (E l)) + (2⁻¹ ^ 62 + 2⁻¹ ^ 99) := by
  have a := (listLaw_cpl c n).mean_le' (F := fun l => ind (E l)) fun _ => ind_le_one _
  have R : renyi 64 (listLaw q n) (listLaw s n) ≤ 2 :=
    (renyi_map (by norm_num) ..).trans ((renyi_each_pow (by norm_num) n fun _ => r).trans (factor_le few))
  have b := (event_rpow_le_renyi (by norm_num) (ne_top_of_le_ne_top ENNReal.ofNat_ne_top R) {l | E l}).trans (mul_le_mul_left R _)
  rw [← mean_ind_set, ← mean_ind_set, show (64 - 1 : ℝ) = (63 : ℕ) by norm_num, show (64 : ℝ) = (64 : ℕ) by norm_num, ENNReal.rpow_natCast,
    ENNReal.rpow_natCast] at b
  rw [one_pow, one_mul] at a
  refine a.trans ((add_le_add (root_le (mean_ind_ne_top _ _) (mean_ind_ne_top _ _) b) (error_le few)).trans_eq ?_)
  rw [add_comm (2⁻¹ ^ 62), add_assoc]; rfl
/-- The energy of the challenges in a list of values. -/
theorem varied_iff {α : Type} {n : ℕ} (o : Fin n → α) (f : α → Option Heard) :
    Varied ((List.ofFn o).filterMap f) ↔ ∀ j, 2 ^ 40 ≤ ∑ b, ((f (o b)).map (·.1)).elim 0 fun c => ‖value (fun k => c k) j‖ ^ 2 := by
  refine forall_congr' fun j => ?_
  rw [List.map_filterMap, ← List.sum_ofFn]
  refine iff_of_eq (congrArg _ ?_)
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.filterMap_map]
  induction List.finRange n with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, List.filterMap_cons]
    simp only [Function.comp]
    cases f (o b) <;> simp
/-- One steering, kept with the chance `a`. -/
def keptPick (sz : ℕ) (a : ℝ≥0∞) (k : Public) (mu : Bytes) : (world Γ).Prog (Option Pick) := do
  let p ← steered (Γ.rules sz) (world Γ).hash k mu (← sample (Common.unif (Pad 11)))
  pure (if ← sample (biased a) then p else none)
theorem fixed_keptPick (sz a k mu) : fixed g (keptPick sz a k mu) =
    inside.bind fun t => (biased a).map fun b => if b then pickAt g.H (Γ.rules sz) k mu (cells t) else none := by
  have u := Proof.inside_cells 0
  simp only [add_zero] at u
  rw [← Function.comp_def (fun x => (biased a).map fun b => if b then pickAt g.H (Γ.rules sz) k mu x else none) cells, ← PMF.bind_map, u]
  refine congrArg _ (funext fun x => (Witness.fixed_bind g (steered ..) _).trans ?_)
  erw [(reads_fixed g).steered (H := g.H) (fun _ => rfl), PMF.pure_bind]
  rfl
theorem picks_eq (a k mu x s) : (fixed g (keptPick #P.S a k mu)).map (Option.map (·.c)) =
    (thinned Γ.ρ k.1.2 (pickOf P g k mu) x s a).map (Option.map (·.1)) := by
  rw [fixed_keptPick, thinned, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun t => ext_mean fun φ => ?_)
  rw [pickOf]
  cases pickAt g.H (Γ.rules #P.S) k mu (cells t) with
  | none => simp [mean_map]
  | some p =>
    simp only [mean_map, Option.map_some, Option.elim_some, mean_bind]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> simp [mean_map]
theorem narrow_eq (k : Public) (x s a) (n : ℕ) : mean (listLaw (thinned Γ.ρ k.1.2 (pickOf P g k (muAt g.H k.pk P.M)) x s a) n) (fun l => ind ¬ Varied l) =
    fixed g (narrowAt #P.S a k P.M n) True := by
  have e : fixed g (narrowAt #P.S a k P.M n) = (each n fun _ => fixed g (keptPick #P.S a k (muAt g.H k.pk P.M))).map fun p =>
      ¬ ∀ j, 2 ^ 40 ≤ ∑ b, (p b).elim 0 fun p => ‖value (fun k => p.c k) j‖ ^ 2 := by
    refine (Witness.fixed_bind g (digest ..) _).trans ?_
    erw [(reads_fixed g).digest (H := g.H) (fun _ => rfl), PMF.pure_bind, Witness.fixed_bind, fixed_each]
    rfl
  have := congrArg (fun q => mean (Subgaussian.pi fun _ : Fin n => q) fun c =>
    ind ¬ ∀ j, 2 ^ 40 ≤ ∑ b, (c b).elim 0 fun c : Chal => ‖value (fun k => c k) j‖ ^ 2) (picks_eq (P := P) g a k (muAt g.H k.pk P.M) x s)
  simp only [Subgaussian.pi_map, mean_map] at this
  simp only [Subgaussian.pi_eq_each] at this
  rw [e, ← mean_ind_true, listLaw, mean_map, mean_map]
  simp only [varied_iff, id]
  refine this.symm.trans (congrArg _ (funext fun y => ind_congr (not_congr (forall_congr' fun j => iff_of_eq (congrArg _ ?_)))))
  exact sum_congr rfl fun b _ => by cases y b <;> rfl
/-- The estimate lies near the handed vector of a deal with these holdings. -/
def Near (P : Probe Γ) (x : Public × (Party Γ.ρ → Deal Γ.ρ) × List Heard) : Prop :=
  ∃ d : Deal Γ.ρ, (∀ l, x.2.1 l = d.heldBy l) ∧ ∀ k, |leastSquares x.2.2 k - P.handed d k| < 1
theorem game_le {Qa Qs pool f} (pl : Played strict P Qa Qs pool f) (V : List Heard → Prop) :
    mean (fixed g ((strict.model Γ Qa Qs).play P.C (P.network strict pool))) (fun r => ind (V r.1 ∧ ¬ P.Idle r.2 (leastSquares r.1))) ≤
      overKeys fun k d => mean (lists g P f k d) fun l => ind (V l ∧ ¬ ∀ i, |leastSquares l i - P.handed d i| < 1) := by
  refine (pl g _ (fun x => ind (V x.2.2 ∧ ¬ Near P x)) (fun _ => ind_le_one _) fun a x e => ind_mono fun w => by rw [e.1]; exact w).trans ?_
  rw [one_mul, add_zero, mean_plainWith]
  exact mean_mono _ fun a _ => mean_mono _ fun d _ => mean_mono _ fun l _ => ind_mono fun w => ⟨w.1, fun e => w.2 ⟨d, fun _ => rfl, e⟩⟩
/-- A network whose pools are turns with the test `W`. -/
def Plays (pool : ∀ {Γ} (_ : Probe Γ), PoolCode strict Γ) (W : Row → Score → Prop) : Prop :=
  ∀ Γ Qa Qs (P : Probe Γ), Γ.ρ ∈ rows → P.Fits Qa Qs → Played strict P Qa Qs (pool P) (bareAt P (W Γ.ρ))
theorem plays (relays : Relays) (gives : StrictGives) : Plays (·.ask strict) Row.InWindow :=
  fun Γ Qa Qs P row fits => (relays _ Γ Qa Qs P row fits).1 _ (gives Γ Qa Qs P row fits)
variable {pool : ∀ {Γ} (_ : Probe Γ), PoolCode strict Γ} {W : Row → Score → Prop} {b : ℕ}
theorem idle_of (pl : Plays pool W) (near : NearAt W b) (solves : ThinnedSolves) (small : KeySmall) : EachStrict fun _ M P r => AllTables fun E =>
    M.adv E P.C (fun l g => pure (Varied l ∧ ¬ P.Idle g (leastSquares l))) (P.network strict (pool P)) ≤ 2⁻¹ ^ 60 + r / 2 ^ 700 := by
  intro Γ Qa Qs P r row fits haar sound caps
  have few : P.ids.length ≤ 2 ^ 64 := fits.2.2.2.2.2.2.1.trans caps
  have r0 := rate_nonneg sound
  obtain ⟨a, -, -, near⟩ := near Γ row fits.2.2.2.2.2.2.2.1
  refine AllTables.imp (tables_le ((strict.model Γ Qa Qs).game P.C (fun l g => pure (Varied l ∧ ¬ P.Idle g (leastSquares l)))
    (P.network strict (pool P))) (pure True) (a := 1) (b := 0) (c := .ofReal (2⁻¹ ^ 60 + r / 2 ^ 700)) fun (g : Run.Table Γ) => ?_) fun E h => ?_
  swap
  · rw [one_mul, zero_mul, zero_add] at h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  rw [one_mul, zero_mul, zero_add, fixed_goal]
  refine (game_le g (pl Γ Qa Qs P row fits) Varied).trans ?_
  refine (overKeys_le P small row haar sound fits (G := fun _ _ => 2 * 2⁻¹ ^ 63 + (2⁻¹ ^ 62 + 2⁻¹ ^ 99)) (fun _ _ => mean_le_one _ fun _ => ind_le_one _)
    fun k d s short => ?_).trans ?_
  · obtain ⟨q, c, R⟩ := near P g r k d (muAt g.H k.pk P.M) s
    exact (StrictJoin.lists_le c R few _).trans (add_le_add (mul_le_mul_right (solves Γ P r k d s short _ (pick_fit g _) a _ few) _) le_rfl)
  · rw [overKeys_const, half_pow, half_pow, half_pow, half_pow, ← ENNReal.ofReal_ofNat 2]
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    exact ENNReal.ofReal_le_ofReal (by linarith [show (2 * 2⁻¹ ^ 63 + (2⁻¹ ^ 62 + 2⁻¹ ^ 99) + 2⁻¹ ^ 290 : ℝ) ≤ 2⁻¹ ^ 60 by norm_num])
/-- Key, deal and `narrowAt`. -/
def narrowAll (P : Probe Γ) (a : ℝ≥0∞) : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop :=
  sample (Common.unif (Rho × Mat)) >>= fun b => sample (given (deal Γ.ρ) Γ.Δ.pass) >>= fun d => narrowAt #P.S a (b, image b.2 d.secret) P.M P.ids.length
/-- The estimate lies far from the handed vector only if the picks are narrow, but for small terms. -/
theorem far_le (near : NearAt W b) (solves : ThinnedSolves) (small : KeySmall) (rare : RarelyNarrowAt) {Qa Qs r} (row : Γ.ρ ∈ rows) (fits : P.Fits Qa Qs)
    (haar : Γ.R.NearHaar) (sound : Γ.Δ.Sound r) (caps : Qs ≤ 2 ^ 64) (many : 2 ^ (40 + b) ≤ P.ids.length * steers)
    (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ g : Run.Table Γ, fixed g p True ≤ overKeys (fun k d =>
      mean (lists g P (bareAt P (W Γ.ρ)) k d) fun l => ind (¬ ∀ i, |leastSquares l i - P.handed d i| < 1)) + .ofReal c) :
    (world Γ).env.Pr p ≤ 2⁻¹ ^ 59 + r / 2 ^ 700 + c := by
  have few : P.ids.length ≤ 2 ^ 64 := fits.2.2.2.2.2.2.1.trans caps
  have r0 := rate_nonneg sound
  obtain ⟨a, a0, a1, near⟩ := near Γ row fits.2.2.2.2.2.2.2.1
  replace many : 2 ^ 40 ≤ P.ids.length * a.toReal * steers := by
    have := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top a1) a0
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at this
    refine le_trans ?_ ((mul_le_mul many this (by positivity) (le_trans (by positivity) many)).trans_eq (mul_right_comm ..))
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
  have all := (tables_le p (narrowAll P a) (a := 1) (b := 2)
    (c := 2 * 2⁻¹ ^ 63 + (2⁻¹ ^ 62 + 2⁻¹ ^ 99) + (2⁻¹ ^ 290 + .ofReal (r / 2 ^ 700)) + .ofReal c) fun (g : Run.Table Γ) => ?_).1
  · have b : (world Γ).env.law (narrowAll P a) True ≤ 2⁻¹ ^ 100 := narrow_keys _ _ fun _ => narrow_keys _ _ fun d => rare Γ _ a _ _ _ a1 few many
    replace all := (one_mul _).ge.trans (all.trans (add_le_add (mul_le_mul_right b _) le_rfl))
    rw [half_pow, half_pow, half_pow, half_pow, half_pow, ← ENNReal.ofReal_ofNat 2] at all
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at all
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) all).trans ?_
    linarith [show (2 * 2⁻¹ ^ 100 + (2 * 2⁻¹ ^ 63 + (2⁻¹ ^ 62 + 2⁻¹ ^ 99) + 2⁻¹ ^ 290) : ℝ) ≤ 2⁻¹ ^ 59 by norm_num]
  rw [one_mul, ← add_assoc]
  refine (h g).trans (add_le_add ?_ le_rfl)
  refine (overKeys_le P small row haar sound fits (G := fun k _ => 2 * fixed g (narrowAt #P.S a k P.M P.ids.length) True + (2 * 2⁻¹ ^ 63 + (2⁻¹ ^ 62 + 2⁻¹ ^ 99)))
    (fun _ _ => mean_le_one _ fun _ => ind_le_one _) fun k d s short => ?_).trans (le_of_eq ?_)
  · obtain ⟨q, c, R⟩ := near P g r k d (muAt g.H k.pk P.M) s
    refine (StrictJoin.lists_le c R few _).trans ?_
    rw [← add_assoc (2 * _) (2 * _), ← mul_add, ← StrictJoin.narrow_eq g k (realRest Γ d P.S P.i) d.secret.1]
    refine add_le_add (mul_le_mul_right (le_trans ?_ (add_le_add le_rfl (solves Γ P r k d s short _ (pick_fit (P := P) (k := k) g (muAt g.H k.pk P.M)) a _ few))) _) le_rfl
    rw [← mean_add]
    exact mean_mono _ fun y _ => (ind_mono fun w => (Classical.em _).symm.imp id (⟨·, w⟩)).trans (ind_or_le ..)
  · rw [overKeys_add, overKeys_mul, overKeys_const, add_assoc]
    refine congrArg (fun x => 2 * x + _) ?_
    rw [← mean_ind_true (fixed g (narrowAll P a))]
    exact ((mean_bind ..).trans (congrArg _ (funext fun a => (mean_bind ..).trans (congrArg _ (funext fun d => mean_ind_true _))))).symm
/-- The holdings of all parties fix the key. -/
theorem secret_eq (row : Γ.ρ ∈ rows) {d d' : Deal Γ.ρ} (h : ∀ l, d.heldBy l = d'.heldBy l) : d.secret = d'.secret := by
  obtain ⟨t, t', -⟩ := rows_share _ row
  have piece (U : PieceSet Γ.ρ) : d.piece U = d'.piece U := by
    obtain ⟨l, -, hl⟩ := exists_mem_notMem_of_card_lt_card (s := U.1) (t := univ) (by rw [U.2, card_univ, Fintype.card_fin]; omega)
    simpa only [Deal.heldBy, if_neg hl] using congrArg (·.piece U) (h l)
  have zero : d.estimate ∅ = d'.estimate ∅ := by simpa [Deal.heldBy] using congrArg (·.estimate ∅) (h ⟨0, by omega⟩)
  rw [Deal.secret, Deal.secret, zero, funext piece]
theorem lands_of (pl : Plays pool W) (near : NearAt W b) (solves : ThinnedSolves) (small : KeySmall) (rare : RarelyNarrowAt) :
    EachStrict fun Γ M P r => 2 ^ (40 + b) ≤ P.ids.length * steers →
      1 - 2⁻¹ ^ 59 - r / 2 ^ 700 ≤ M.adv (world Γ).env P.C (fun l g => pure (P.Idle g (leastSquares l))) (P.network strict (pool P)) := by
  intro Γ Qa Qs P r row fits haar sound caps many
  let p := (strict.model Γ Qa Qs).game P.C (fun l g => pure (P.Idle g (leastSquares l))) (P.network strict (pool P))
  have := far_le near solves small rare row fits haar sound caps many (Not <$> p) le_rfl fun g => ?_
  · refine le_of_le_of_eq (b := (world Γ).env.Pr p) ?_ rfl
    linarith [(Env.pr_not (world Γ).env p).ge.trans this]
  have e : fixed g (Not <$> p) True = mean (fixed g ((strict.model Γ Qa Qs).play P.C (P.network strict (pool P))))
      fun r => ind (True ∧ ¬ P.Idle r.2 (leastSquares r.1)) := by
    rw [Witness.fixed_map, ← mean_ind_true, mean_map]
    refine (congrArg (mean · _) (Witness.fixed_bind g _ _)).trans ((mean_bind ..).trans ?_)
    exact congrArg _ (funext fun r => (mean_pure ..).trans (ind_congr (true_and _).symm.to_iff))
  rw [e]
  simpa only [true_and, ENNReal.ofReal_zero, add_zero] using game_le g (pl Γ Qa Qs P row fits) fun _ => True
theorem missed_of (pl : Plays pool W) (near : NearAt W b) (solves : ThinnedSolves) (small : KeySmall) (rare : RarelyNarrowAt) (rest : RestPasses) :
    EachStrict fun Γ M P r => 2 ^ (40 + b) ≤ P.ids.length * steers →
      M.adv (world Γ).env P.C (M.recovered fun g _ => FirstPart strict g)
        (fun x => (fun l => (holding x.1.1, leastSquares l)) <$> P.network strict (pool P) x) ≤ 2⁻¹ ^ 59 + r / 2 ^ 289 := by
  intro Γ Qa Qs P r row fits haar sound caps many
  have r0 := rate_nonneg sound
  refine (far_le near solves small rare row fits haar sound caps many (secrecy strict P Qa Qs (pool P)) (c := r / 2 ^ 290) (by positivity)
    fun g => ?_).trans ?_
  swap
  · have : r / 2 ^ 700 ≤ r / 2 ^ 290 := div_le_div_of_nonneg_left r0 (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
    linarith [show r / 2 ^ 289 = r / 2 ^ 290 + r / 2 ^ 290 by rw [show (2 : ℝ) ^ 290 = 2 ^ 289 * 2 from pow_succ _ _, ← div_div, add_halves]]
  rw [fixed_secrecy, ← mean_ind_true, mean_map]
  refine (pl Γ Qa Qs P row fits g _ (fun x => ind (Right x)) (fun _ => ind_le_one _)
    fun a x e => ind_mono fun w => by rw [e.1]; exact w.2).trans ?_
  rw [one_mul, add_zero, mean_plainWith]
  have b : overKeys (Γ := Γ) (fun _ d => ind (∀ k, |(realRest Γ d P.S P.i).1 k| ≤ 1)) ≤ .ofReal (r / 2 ^ 290) := mean_le _ fun _ _ =>
    (mean_ind_set _ {d | ∀ k, |(realRest Γ d P.S P.i).1 k| ≤ 1}).trans_le
      ((ENNReal.ofReal_toReal (event_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal (rest Γ Qa Qs P r row fits sound)))
  refine le_trans ?_ (add_le_add le_rfl b)
  rw [← overKeys_add]
  refine mean_mono _ fun a _ => mean_mono _ fun d _ => ?_
  refine le_of_le_of_eq (mean_mono _ fun l _ => (ind_mono ?_).trans (ind_or_le ..)) (mean_add_const ..)
  rintro ⟨d', same, e⟩
  refine (Classical.em _).symm.imp id fun w k => ?_
  have := (w k).le
  rw [show leastSquares l = d.secret.1 from e.trans (congrArg _ (secret_eq row same).symm)] at this
  simpa [Probe.handed, real] using this
end StrictJoin
open StrictJoin

theorem variedIdle_of (relays : Relays) (gives : StrictGives) (near : StrictNear) (solves : ThinnedSolves) (small : KeySmall) : VariedIdle :=
  idle_of (plays relays gives) near solves small
theorem landsOnHanded_of (relays : Relays) (gives : StrictGives) (near : StrictNear) (solves : ThinnedSolves) (small : KeySmall)
    (rare : RarelyNarrowAt) : LandsOnHanded := lands_of (plays relays gives) near solves small rare
theorem keyMissed_of (relays : Relays) (gives : StrictGives) (near : StrictNear) (solves : ThinnedSolves) (small : KeySmall)
    (rare : RarelyNarrowAt) (rest : RestPasses) : KeyMissed := missed_of (plays relays gives) near solves small rare rest

end Glaze.Game.Untested.Proof
