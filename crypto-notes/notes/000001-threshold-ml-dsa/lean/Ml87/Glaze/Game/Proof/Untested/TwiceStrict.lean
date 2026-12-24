import Ml87.Glaze.Game.Proof.Untested.StrictJoin
import Ml87.Glaze.Game.Proof.Untested.Pool
import Ml87.Glaze.Game.Proof.Untested.Rest
-- A copy of `Glaze.Game.Proof.Untested.TwiceStrict` at the constants of ML-DSA-87.
/-! # Under all rules, a block does not serve twice -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run Real OnePool Join
open Finset hiding image
open scoped ENNReal
namespace TwiceStrict
variable {Γ : Setting} {P : Probe Γ} {g : Run.Table Γ} {id : B32}

/-- Reveal refuses a used block. -/
theorem hear_used {Q pub st mu δ cm} {w : Site Γ} (hs : At (job P id) Q P.i 0 .used w.1) :
    (run strict P g (P.hear strict pub st mu id δ cm) w).map (·.1) = .pure none := by
  obtain ⟨s, z⟩ := w
  obtain ⟨hs, f, e, a, -⟩ := hs
  have ro (w : Site Γ) := reads_option (solo strict P g) w
  have no (cms sums) : kstep strict (calls P g P.i) P.i (.reveal id 0 cms sums) s z = .pure (.refused, s, z) := by
    change s.2.1.pools id = _ at e
    have ap : s.2.1.approved 0 = some P.M := hs.approved
    simp only [kstep, Duties.control, control, e, a, ap, Option.elim_some, not_true, false_and, if_false, reduceCtorEq]
    exact PMF.pure_map ..
  rw [Probe.hear]
  dsimp only
  rw [run_det ((ro _).members (v := fun l => g.G (.padCommit id l 0 0)) fun l _ => run_oracle _ _),
    run_det ((ro _).members (v := fun l n => g.G (.cellPad id l 0 0 n)) fun l _ => (ro _).each fun n => run_oracle _ _)]
  erw [step_then (no ..)]
  exact PMF.pure_map ..
theorem gives {Qa Qs} (δ) (row : Γ.ρ ∈ rows) (fits : P.Fits Qa Qs) : Gives strict P (P.askTwice strict · · · · δ) fun _ _ _ => pure none := by
  obtain ⟨size, ls, mem, other, -, -, -, -, same⟩ := fits
  intro g k d K st id w hst fresh
  refine (prepare_law (rest := fun cm => do pure ((← P.hear _ (k, d.estimate ∅) st (muAt g.H k.pk P.M) id 0 cm) -
      (← P.hear _ (k, d.estimate ∅) st (muAt g.H k.pk P.M) id δ cm))) (G := fun _ _ _ _ => .pure none) size same ls mem (rows_few _ row)
    (fun Q pl sd y w a dr t => ?_) fresh).trans ?_
  · rw [run_seq, PMF.map_bind, ← PMF.bind_const (scoreFor P g k d 0 (Q.e P.i (number 0 P.n)) (y P.n)) (.pure none)]
    refine Cpl.eq ((hear_cpl row size same mem other hst pl 0 (.inl a) dr t).bind ?_)
    rintro ⟨o, w⟩ θ ⟨-, next⟩
    refine Coupled.of_eq ?_
    cases o with
    | none => exact PMF.pure_map _ _
    | some h =>
      have := hear_used (g := g) (pub := (k, d.estimate ∅)) (st := st) (mu := muAt g.H k.pk P.M) (δ := δ)
        (cm := (g.G (.padCommit id P.i 0 sd), fun n => cells (image k.1.2 (y n).2) + g.G (.cellPad id P.i 0 sd n))) (next (by simp)).1
      rw [Option.elim_some, run_seq, PMF.map_bind]
      refine .trans (Witness.bind_congr_support _ _ _ fun r hr => ?_) (PMF.bind_const ..)
      have n : r.1 = none := (PMF.mem_support_pure_iff ..).1 (this ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
      simp only [Function.comp, n]
      exact PMF.pure_map ..
  · simp only [ite_self, PMF.bind_const]; rfl
theorem listLaw_none {α : Type} (n : ℕ) : listLaw (.pure (none : Option α)) n = .pure [] := by
  induction n with
  | zero => exact PMF.pure_map ..
  | succ n ih => rw [listLaw_succ, PMF.pure_bind, ih]; exact PMF.pure_map ..
theorem squares_nil : leastSquares [] = 0 := funext fun i => by simp [leastSquares]
theorem zero_rare {Qa Qs r} (row : Γ.ρ ∈ rows) (fits : P.Fits Qa Qs) (s : Γ.Δ.Sound r) :
    mean (given (deal Γ.ρ) Γ.Δ.pass) (fun d => ind (d.secret.1 = 0)) ≤ .ofReal (r / 2 ^ 290) := by
  have card : #P.C = Γ.ρ.T - 1 := by rw [Probe.C, card_erase_of_mem fits.2.2.1, fits.1, fits.2.2.2.2.2.2.2.1]
  have p : 0 < ((deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d}).toReal :=
    ENNReal.toReal_nonneg.lt_of_ne fun e => by simpa [← e] using s.rate
  have e : ((deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d})⁻¹ = .ofReal r := by
    rw [← ENNReal.ofReal_toReal (event_ne_top (deal Γ.ρ) {d | Γ.Δ.pass d}), ← ENNReal.ofReal_inv_of_pos p, inv_eq_of_mul_eq_one_right s.rate]
  refine ((ratioLe_given _ _).mean_le _).trans ((mul_le_mul' e.le ((mean_mono _ fun d _ => ind_mono fun h k => ?_).trans
    (Rest.deal_le row ⟨P.C, card⟩ fun _ => 0))).trans ?_)
  · simp [h]
  · rw [div_eq_mul_inv, ENNReal.ofReal_mul (rate_nonneg s), ← inv_pow, ← half_pow]
/-- A bound at each table holds in the game. -/
theorem pr_le (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ g : Run.Table Γ, fixed g p True ≤ .ofReal c) :
    AllTables fun E => E.Pr p ≤ c :=
  AllTables.imp (tables_le p (pure True) (a := 1) (b := 0) (c := .ofReal c) fun g => by rw [one_mul, zero_mul, zero_add]; exact h g) fun E h => by
    rw [one_mul, zero_mul, zero_add] at h
    exact ENNReal.toReal_le_of_le_ofReal c0 h
end TwiceStrict
open TwiceStrict

theorem reuseRefused_of (relays : Relays) : ReuseRefused := by
  intro Γ Qa Qs P r row fits _ _ _ δ
  refine AllTables.imp (pr_le ((strict.model Γ Qa Qs).game P.C (fun l _ => pure (l ≠ [])) (P.network strict (P.askTwice strict · · · · δ)))
    le_rfl fun g => ?_) fun E h => le_antisymm h ENNReal.toReal_nonneg
  rw [fixed_goal g _ _ _ fun l _ => l ≠ []]
  refine ((relays _ Γ Qa Qs P row fits).2 δ _ (gives δ row fits) g _ (fun x => ind (x.2.2 ≠ [])) (fun _ => ind_le_one _)
    fun a x e => ind_mono fun w => by rw [e.1]; exact w).trans ?_
  rw [one_mul, add_zero, mean_plainWith, ENNReal.ofReal_zero]
  refine mean_le _ fun a _ => mean_le _ fun d _ => ?_
  beta_reduce
  erw [listLaw_none, mean_pure]
  exact (ind_neg (not_not.2 rfl)).le

theorem reuseMissed_of (relays : Relays) : ReuseMissed := by
  intro Γ Qa Qs P r row fits _ sound _ δ
  have r0 := rate_nonneg sound
  refine pr_le (secrecy strict P Qa Qs (P.askTwice strict · · · · δ)) (by positivity) fun g => ?_
  rw [fixed_secrecy, ← mean_ind_true, mean_map]
  refine ((relays _ Γ Qa Qs P row fits).2 δ _ (gives δ row fits) g _ (fun x => ind (Right x)) (fun _ => ind_le_one _)
    fun a x e => ind_mono fun w => by rw [e.1]; exact w.2).trans ?_
  rw [one_mul, add_zero, mean_plainWith]
  refine mean_le _ fun a _ => le_trans (mean_mono _ fun d _ => ?_) (zero_rare row fits sound)
  beta_reduce
  erw [listLaw_none, mean_pure]
  exact ind_mono fun ⟨d', same, e⟩ => (congrArg _ (StrictJoin.secret_eq row same)).trans (e.symm.trans squares_nil)

end Glaze.Game.Untested.Proof
