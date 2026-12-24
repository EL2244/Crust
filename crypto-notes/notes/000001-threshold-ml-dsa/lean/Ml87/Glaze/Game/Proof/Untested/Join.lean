import Ml87.Glaze.Game.Proof.Untested.JoinGame
-- A copy of `Glaze.Game.Proof.Untested.Join` at the constants of ML-DSA-87.
/-! # The tests on scores are needed: the claims from their parts -/
set_option exponentiation.threshold 300
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly MeasureTheory Function Classical JointTest Glaze.Game.Run Real
open Finset hiding image
open scoped ENNReal
open Join
variable {Γ : Setting}

theorem probes_of (relays : Relays) (gives : AskGives) : Probes := fun κ Γ Qa Qs P drop row fits => law_of_fixed _ _ fun g => by
  rw [Witness.fixed_map]
  exact (Cpl.map_eq (f' := id) (((relays κ Γ Qa Qs P row fits).1 _ (gives κ Γ Qa Qs P drop row fits) g).imp fun _ _ e => e.1.symm)).trans
    (PMF.map_id _)
namespace Join
theorem half_pow (n : ℕ) : (2⁻¹ ^ n : ℝ≥0∞) = .ofReal (2⁻¹ ^ n) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
theorem rate_nonneg {ρ : Row} {Δ : Dealer ρ} {r : ℝ} (s : Δ.Sound r) : 0 ≤ r := by
  by_contra c
  linarith [s.rate, mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_nonneg (a := (deal ρ).toOuterMeasure {d | Δ.pass d})) (not_le.1 c).le]
theorem AllTables.imp {A B : Env (Bytes ⊕ Ora Γ) (Hashes Γ) → Prop} (h : AllTables A) (i : ∀ E, A E → B E) : AllTables B :=
  ⟨i _ h.1, fun g => i _ (h.2 g)⟩
theorem narrow_keys {κ : Type} (l : PMF κ) (p : κ → Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop) {c : ℝ≥0∞} (h : ∀ a, (world Γ).env.law (p a) True ≤ c) :
    (world Γ).env.law (sample l >>= p) True ≤ c := by
  refine (congrArg (fun l : PMF Prop => l True) (Env.law_sample_seq _ l p)).trans_le ?_
  rw [← mean_ind_true, mean_bind]
  exact mean_le _ fun a _ => (mean_ind_true _).trans_le (h a)
end Join

theorem variedShow_of (relays : Relays) (gives : AskGives) (near : BareNear) (solves : CentredSolves) (small : KeySmall) : VariedShow := by
  intro κ Γ Qa Qs P drop row fits r haar sound caps
  have few : P.ids.length ≤ 2 ^ 64 := fits.2.2.2.2.2.2.1.trans caps
  have r0 := rate_nonneg sound
  refine AllTables.imp (tables_le ((κ.model Γ Qa Qs).game P.C (fun l g => pure (Varied l ∧ ¬ FirstPart κ g (leastSquares l)))
    (P.network κ (P.ask κ))) (pure True) (a := 1) (b := 0) (c := .ofReal (2⁻¹ ^ 61 + r / 2 ^ 700)) fun (g : Run.Table Γ) => ?_) fun E h => ?_
  swap
  · rw [one_mul, zero_mul, zero_add] at h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  rw [one_mul, zero_mul, zero_add, fixed_goal]
  refine ((relays κ Γ Qa Qs P row fits).1 _ (gives κ Γ Qa Qs P drop row fits) g _ (fun x => ind (Varied x.2.2 ∧ ¬ Right x))
    (fun _ => ind_le_one _) fun a x e => ind_mono fun w => by rw [e.1]; exact w).trans ?_
  rw [one_mul, add_zero, mean_plainWith]
  refine (overKeys_le P small row haar sound fits (G := fun _ _ => 2 * 2⁻¹ ^ 63 + 2⁻¹ ^ 100) (fun _ _ => mean_le_one _ fun _ => ind_le_one _)
    fun k d s short => ?_).trans ?_
  · refine (mean_mono _ fun l _ => ind_mono (p' := Varied l ∧ leastSquares l ≠ d.secret.1) fun w => ⟨w.1, fun e => w.2 ⟨d, fun _ => rfl, e⟩⟩).trans ?_
    exact (lists_le g near s few _).trans (add_le_add (mul_le_mul_right (solves _ row _ s.smooth _ (pick_fit g _) _ short _ few) _) le_rfl)
  · rw [overKeys_const, half_pow, half_pow, half_pow, ← ENNReal.ofReal_ofNat 2]
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    exact ENNReal.ofReal_le_ofReal (by linarith [show (2 * 2⁻¹ ^ 63 + 2⁻¹ ^ 100 + 2⁻¹ ^ 290 : ℝ) ≤ 2⁻¹ ^ 61 by norm_num])

theorem keyShown_of (relays : Relays) (gives : AskGives) (near : BareNear) (solves : CentredSolves) (small : KeySmall) (mgf : CosetMgf)
    (rare : RarelyNarrow) : KeyShown := by
  intro κ Γ Qa Qs P drop row fits r haar sound caps many M
  have few : P.ids.length ≤ 2 ^ 64 := fits.2.2.2.2.2.2.1.trans caps
  have r0 := rate_nonneg sound
  let q : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop := sample (Common.unif (Rho × Mat)) >>= fun a => sample (given (deal Γ.ρ) Γ.Δ.pass) >>= fun d =>
    narrow #P.S (a, image a.2 d.secret) P.M P.ids.length
  have all := (tables_le (Not <$> secrecy κ P Qa Qs (P.ask κ)) q (a := 1) (b := 2)
    (c := 2 * 2⁻¹ ^ 63 + 2⁻¹ ^ 100 + (2⁻¹ ^ 290 + .ofReal (r / 2 ^ 700))) fun (g : Run.Table Γ) => ?_).1
  · have b : (world Γ).env.law q True ≤ 2⁻¹ ^ 100 := narrow_keys _ _ fun a => narrow_keys _ _ fun d => rare Γ _ _ _ _ few many
    replace all := (one_mul _).ge.trans (all.trans (add_le_add (mul_le_mul_right b _) le_rfl))
    rw [half_pow, half_pow, half_pow, ← ENNReal.ofReal_ofNat 2] at all
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at all
    have := (Env.pr_not (world Γ).env (secrecy κ P Qa Qs (P.ask κ))).ge.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) all)
    refine le_of_le_of_eq (b := (world Γ).env.Pr (secrecy κ P Qa Qs (P.ask κ))) ?_ rfl
    linarith [show (2 * 2⁻¹ ^ 100 + (2 * 2⁻¹ ^ 63 + 2⁻¹ ^ 100 + 2⁻¹ ^ 290) : ℝ) ≤ 2⁻¹ ^ 60 by norm_num]
  rw [one_mul]
  refine (loses g ((relays κ Γ Qa Qs P row fits).1 _ (gives κ Γ Qa Qs P drop row fits))).trans ?_
  refine (overKeys_le P small row haar sound fits (G := fun k _ => 2 * fixed g (narrow #P.S k P.M P.ids.length) True + (2 * 2⁻¹ ^ 63 + 2⁻¹ ^ 100))
    (fun _ _ => mean_le_one _ fun _ => ind_le_one _) fun k d s short => ?_).trans (le_of_eq ?_)
  · refine (lists_le g near s few _).trans ?_
    rw [← add_assoc, ← mul_add, ← narrow_eq g mgf s]
    refine add_le_add (mul_le_mul_right (le_trans ?_ (add_le_add le_rfl (solves _ row _ s.smooth _ (pick_fit (P := P) (k := k) g (muAt g.H k.pk P.M)) _ short _ few))) _) le_rfl
    rw [← mean_add]
    exact mean_mono _ fun y _ => (ind_mono fun w => (Classical.em _).symm.imp id (⟨·, w⟩)).trans (ind_or_le ..)
  · rw [overKeys_add, overKeys_mul, overKeys_const, add_assoc]
    refine congrArg (fun x => 2 * x + _) ?_
    rw [← mean_ind_true (fixed g q)]
    exact ((mean_bind ..).trans (congrArg _ (funext fun a => (mean_bind ..).trans (congrArg _ (funext fun d => mean_ind_true _))))).symm

theorem reuseShows_of (relays : Relays) (gives : TwiceGives) (rate : TwiceRate) (small : KeySmall) : ReuseShows := by
  intro Γ Qa Qs P δ r row fits one haar sound κ M
  have r0 := rate_nonneg sound
  refine AllTables.imp (tables_le (P.differs δ) (secrecy κ P Qa Qs (P.askTwice κ · · · · δ)) (a := .ofReal (0.18 * exp (-(Γ.ρ.level / 1000)))) (b := 1)
    (c := .ofReal (2⁻¹ ^ 100 + r / 2 ^ 700)) fun (g : Run.Table Γ) => ?_) fun E h => ?_
  swap
  · have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.one_ne_top (PMF.apply_ne_top _ _), ENNReal.ofReal_ne_top⟩) h
    rw [ENNReal.toReal_mul, one_mul, ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at this
    exact sub_le_iff_le_add.2 (sub_le_iff_le_add.2 (this.trans_eq (by rw [add_assoc, add_comm (r / _)]; rfl)))
  have e : fixed g (P.differs δ) True = overKeys (Γ := Γ) fun k _ => mean (Common.unif (Pad 11)) fun x => ind
      (∃ p ∈ pickAt g.H (Γ.rules #P.S) k (muAt g.H k.pk P.M) x, ∃ p' ∈ pickAt g.H (Γ.rules #P.S) k (muAt g.H k.pk P.M) (x + δ), p.c ≠ p'.c) := by
    rw [← mean_ind_true]
    refine (mean_bind ..).trans (congrArg _ (funext fun a => (mean_bind ..).trans (congrArg _ (funext fun d => ?_))))
    refine (congrArg (mean · ind) (Witness.fixed_bind g (digest ..) _)).trans ?_
    erw [(reads_fixed g).digest (H := g.H) (fun _ => rfl), PMF.pure_bind]
    refine (mean_bind ..).trans (congrArg _ (funext fun x => ?_))
    have s (x) := (reads_fixed g).steered (H := g.H) (hash := (world Γ).hash) (fun _ => rfl) (Γ.rules #P.S) (a, image a.2 d.secret)
      (muAt g.H (Public.pk (a, image a.2 d.secret)) P.M) x
    refine (congrArg (mean · ind) (Witness.fixed_bind g (steered ..) _)).trans ?_
    erw [s, PMF.pure_bind, Witness.fixed_bind, s, PMF.pure_bind]
    exact mean_pure ..
  rw [e, one_mul, ← overKeys_mul]
  refine (overKeys_le P small row haar sound fits (G := fun k d => mean (lists g P (bareTwice P δ) k d) (fun l => ind (leastSquares l = d.secret.1)) +
    2⁻¹ ^ 101) (fun _ _ => mul_le_one' (ENNReal.ofReal_le_one.2 ?_) (mean_le_one _ fun _ => ind_le_one _)) fun k d s short => ?_).trans ?_
  · linarith [exp_le_one_iff.2 (show -(Γ.ρ.level / 1000 : ℝ) ≤ 0 from neg_nonpos.2 (by positivity))]
  · refine (rate Γ P g δ r k d _ s short).trans (add_le_add ?_ le_rfl)
    rw [lists, one, listLaw_succ, mean_bind]
    refine mean_mono _ fun o _ => ?_
    rw [mean_map, listLaw, mean_map]
    refine le_mean _ fun _ _ => ind_mono ?_
    rintro ⟨h, rfl, w⟩
    simpa using w
  · rw [overKeys_add, overKeys_const, add_assoc]
    refine add_le_add (wins g ((relays κ Γ Qa Qs P row fits).2 δ _ (gives Γ Qa Qs P δ row fits))) ?_
    rw [half_pow, half_pow]
    simp (disch := positivity) only [← ENNReal.ofReal_add]
    exact ENNReal.ofReal_le_ofReal (by linarith [show (2⁻¹ ^ 101 + 2⁻¹ ^ 290 : ℝ) ≤ 2⁻¹ ^ 100 by norm_num])

end Glaze.Game.Untested.Proof
