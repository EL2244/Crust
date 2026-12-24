import Ml87.Glaze.Groups.Proof.Honest.PoolRun
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Caught` for keys on small groups.
/-! # The final check of the session catches a false total -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {J : Job Γ}

theorem sum_zero {F : Type} [Fintype F] [AddCommGroup F] : mean (Common.unif (Fin 4 → F)) (fun v => ind (∑ p, v p = 0)) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  rw [unif_pi, mean_each_update _ 0, mean_comm]
  refine mean_le _ fun v _ => (mean_unif_set {a | ∑ p, update v 0 a p = 0} 1 (Set.encard_le_one_iff.2 fun a b ha hb => ?_)).trans (by rw [Nat.cast_one, one_div])
  simp only [Set.mem_setOf, sum_update_of_mem (mem_univ _)] at ha hb
  exact add_right_cancel (ha.trans hb.symm)
/-- The four columns sum to zero with the chance `P⁻⁴`. -/
theorem columns_zero : mean (Common.unif Columns) (fun lam => ind (∑ p, lam p = 0)) ≤ ((prime : ℝ≥0∞) ^ 4)⁻¹ := by
  have card {F : Type} [Fintype F] [DecidableEq F] : (Fintype.card (Fin 4 → F) : ℝ≥0∞) = Fintype.card F ^ 4 := by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have := (sum_zero (F := Four)).trans_eq (congrArg _ card)
  rw [ZMod.card] at this
  exact this
theorem lazy_event {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (f : α → Prop) (T) : lazy ν (f <$> p) T True = mean (lazy ν p T) fun a => ind (f a) := by
  rw [← mean_ind_true, lazy_eq_lawWith, lazy_eq_lawWith, mean_map, mean_map]
  erw [lawWith_map, mean_map]
theorem drawn_rare (τ) {D : Score} (hD : D ≠ 0) : mean (lazy laws₂ (runCode J τ false D (tossDraws J)) fun _ => none) (fun x => ind (x.2 ≠ none)) ≤ ((prime : ℝ≥0∞) ^ 4)⁻¹ := by
  simp only [runCode, lazy, mean_bind]
  refine mean_le _ fun a _ => mean_le _ fun d _ => mean_le _ fun x _ => mean_le _ fun y _ => ?_
  rw [lazy_eq_lawWith, mean_map]
  erw [lawWith_seq, mean_bind]
  refine mean_le _ fun r _ => le_trans ?_ columns_zero
  simp only [tossDraws, lawWith, mean_bind]
  refine mean_mono _ fun lam _ => mean_le _ fun ω _ => ?_
  by_cases c : ∑ p, lam p = 0
  · rw [ind_pos c]; exact mean_le_one _ fun _ => ind_le_one _
  · rw [lastCode, if_neg fun h => h.2.elim nofun fun e => c ((smul_eq_zero.1 e).resolve_left hD)]
    exact (mean_pure ..).le.trans ((ind_neg fun h => h rfl).le.trans zero_le)
/-- With no block there is no signature. -/
theorem lead₂_none {τ step σ} {h : (x : Act (stepped τ step)) → σ → PMF (x.Ans × σ)} (zero : J.B.blocks = 0) (pub last s) :
    Cpl (fun r _ => r.1 = none) (lawWith h (J.lead₂ pub last).run s) (.pure ()) := by
  have next {α} {m : Lead (stepped τ step) α} {f : α → Lead (stepped τ step) Sig} {s} (rest : ∀ v s, Cpl (fun r _ => r.1 = none) (lawWith h (f v).run s) (.pure ())) :
      Cpl (fun r _ => r.1 = none) (lawWith h (m >>= f).run s) (.pure ()) := by
    rw [run_bind, lawWith_seq]
    refine Cpl.skip (any _) ?_
    rintro ⟨_ | _, u⟩ -
    exacts [Coupled.pure rfl, rest _ u]
  refine next fun _ _ => next fun _ _ => next fun _ _ => next fun _ _ => next fun _ _ => next fun _ _ => next fun _ u => ?_
  rw [zero]
  exact Coupled.pure rfl
theorem falseCaught : FalseCaught := by
  intro Γ τ J last j δ row fits hl hj ne hδ
  have same := adds_single (τ := τ) (trust := false) j δ
  rcases Nat.eq_zero_or_pos J.B.blocks with zero | some'
  · refine (zero_of_fixed _ _ fun g => ?_).1.trans_le (by positivity)
    rw [PMF.apply_eq_zero_iff, Model.game, mem_support_fixed_bind]
    rintro ⟨r, hr, win⟩
    have c := play_cpl (S := J.S) g (Model.static (S := stepped τ (step₂ false)) fun c => c.T - 1) {j} same (ok := fun _ => Sent₂ J) (fun _ _ _ _ _ _ => trivial) _ (led_lead₂ (last := last))
    obtain ⟨_, _, e, e'⟩ := (c.trans (Rel₂ := fun a (_ : Unit) => a.2 = none) (Cpl.draw_left _ fun x _ => Cpl.map_left (lead₂_none zero _ _ _))).support hr
    exact (eq_iff_iff.1 ((PMF.mem_support_pure_iff ..).1 win)).1 trivial (e.1.trans e')
  have law := law_drawn J _ false _ _ fun g => play_pool (δ := Pi.single j δ) (trust := false) (step := step₂ false) (M := Model.static fun c => c.T - 1) g row fits some' hl
    (by simpa using ne) (fun _ _ _ _ _ => trivial) same
  rw [show ∑ i ∈ J.S, Pi.single j δ i = δ by simp [hj]] at law
  have := drawn_rare (J := J) (testedBy τ {j}) hδ
  rw [← law] at this
  rw [show 1 / (prime : ℝ) ^ 4 = (((prime : ℝ≥0∞) ^ 4)⁻¹).toReal by rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, one_div]]
  unfold Model.adv Env.Pr
  rw [env₂]
  refine ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.Prime.ne_zero Fact.out)))) (le_trans (le_of_eq ?_) this)
  rw [← lazy_event]
  refine congrArg (fun l : PMF Prop => l True) ((Env.law_random ..).trans (congrArg (lazy _ · _) ?_))
  rw [Functor.map_map, Model.game, ← bind_pure_comp]
  rfl

end Glaze.Game.Joined.Run
