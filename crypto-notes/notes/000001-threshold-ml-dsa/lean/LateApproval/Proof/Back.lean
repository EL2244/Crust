import LateApproval.Proof.Plan
import MoulinTables.Proof.Early

/-! # The early draws, backwards

The steps of the coupling hold for all bounded values. At one less the values they give the other inequality, since both hosts keep a run with the same chance. -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical
open MoulinTables MoulinTables.Chain
open scoped ENNReal

section Couple
variable {Q S T : Type} {R : Q → Type}
/-- The chance that a reply keeps the run. -/
def mass {A S : Type} (d : PMF (A × Option S)) : ℝ≥0∞ := mean d fun r => r.2.elim 0 fun _ => 1
theorem mass_le_one {A S : Type} (d : PMF (A × Option S)) : mass d ≤ 1 := mean_le_one _ fun r => by cases r.2 <;> simp
theorem value_le_one (h : (x : Q) → Option S → PMF (R x × Option S)) (D : Prog Q R Prop) (s) : value h D s ≤ 1 := mean_ind_le_one ..
theorem mass_split {A S : Type} (d : PMF (A × Option S)) (v : A → S → ℝ≥0∞) (h : ∀ a s, v a s ≤ 1) :
    mean d (fun r => r.2.elim 0 fun s => 1 - v r.1 s) + mean d (fun r => r.2.elim 0 (v r.1)) = mass d := by
  rw [← mean_add]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨r, _ | s⟩ := r
  · simp
  · exact tsub_add_cancel_of_le (h r s)
theorem value_ask {ok : Q → S → Prop} {no} {h : (x : Q) → S → PMF (R x × Option S)} {x k} (s : S) (y : ok x s) :
    value (guarded ok no h) (.ask x k) (some s) = mean (h x s) fun r => r.2.elim 0 fun s' => value (guarded ok no h) (k r.1) (some s') := by
  simp only [value, lawWith, mean_bind, guarded, if_pos y]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨r, _ | s'⟩ := r
  · exact value_none _
  · rfl
/-- The coupling, backwards. -/
theorem couple_back {ok : Q → S → Prop} {ok' : Q → T → Prop} {no no'} {h : (x : Q) → S → PMF (R x × Option S)} {h' : (x : Q) → T → PMF (R x × Option T)}
    (Fits : S → PMF T → Prop) (allow : ∀ x s μ, Fits s μ → ∀ t ∈ μ.support, (ok' x t ↔ ok x s))
    (step : ∀ x s μ, Fits s μ → ok x s → ∀ (g : R x → S → ℝ≥0∞) (G : R x → T → ℝ≥0∞), (∀ r s' μ', Fits s' μ' → g r s' ≤ mean μ' (G r)) →
      mean (h x s) (fun r => r.2.elim 0 (g r.1)) ≤ mean μ fun t => mean (h' x t) fun r => r.2.elim 0 (G r.1))
    (keep : ∀ x s μ, Fits s μ → ∀ t ∈ μ.support, mass (h' x t) ≤ mass (h x s)) (D : Prog Q R Prop) :
    ∀ s μ, Fits s μ → (mean μ fun t => value (guarded ok' no' h') D (some t)) ≤ value (guarded ok no h) D (some s) := by
  induction D with
  | ret a => intro s μ _; simp [value, lawWith]
  | draw d k ih =>
    intro s μ f
    simp only [value, lawWith, mean_bind] at ih ⊢
    rw [mean_comm]
    exact mean_mono _ fun b _ => ih b s μ f
  | ask x k ih =>
    intro s μ f
    by_cases y : ok x s
    · rw [value_ask s y, mean_congr μ fun t ht => value_ask t ((allow x s μ f t ht).2 y)]
      set v := fun r s' => value (guarded ok no h) (k r) (some s')
      set V := fun r t' => value (guarded ok' no' h') (k r) (some t')
      have a := step x s μ f y (fun r s' => 1 - v r s') (fun r t' => 1 - V r t') fun r s' μ' f' => by
        refine tsub_le_iff_right.2 (le_trans (le_of_eq ?_) (add_le_add le_rfl (ih r s' μ' f')))
        rw [← mean_add]
        exact ((mean_congr _ fun t _ => tsub_add_cancel_of_le (value_le_one ..)).trans (mean_const ..)).symm
      refine ENNReal.le_of_add_le_add_left (a := mean μ fun t => mean (h' x t) fun r => r.2.elim 0 fun t' => 1 - V r.1 t')
        (mean_ne_top _ fun t => mean_le_one _ fun r => by cases r.2 <;> simp) (le_trans ?_ (add_le_add a le_rfl))
      rw [← mean_add, mass_split _ v fun _ _ => value_le_one ..]
      exact mean_le _ fun t ht => (mass_split _ V fun _ _ => value_le_one ..).trans_le (keep x s μ f t ht)
    · refine (mean_le _ fun t ht => ?_).trans zero_le
      simp only [value, lawWith, mean_bind, guarded, if_neg (mt (allow x s μ f t ht).1 y), mean_pure']
      exact (value_none _).le
end Couple

variable {F : Form} {p : Profile} {N : Counts} {ball : Seed → Out} {k : Public} {test : Test F}
/-- The chance that a call keeps the run: only a guessed coin loses it. -/
def stays : Use F p → Seen F p → ℝ≥0∞
  | .complete l, s => mean (unif Toss) fun κ => ind (¬ s.Guessed κ l)
  | _, _ => 1
theorem mass_late (x : Use F p) (s : Seen F p) : mass (lateAnswer ball k test x s) = stays x s := by
  cases x with
  | complete l =>
    simp only [mass, lateAnswer, stays, mean_bind']
    refine congrArg _ (funext fun κ => ?_)
    split_ifs with y <;> simp [y]
  | _ => simp only [mass, lateAnswer, stays, mean_map', Option.elim_some, mean_const]
theorem mass_chained (x : Use F p) (s : Seen F p × Cells F) : mass (Chain.answer test ball k x s) = stays x s.1 := by
  cases x with
  | complete l =>
    rw [← mass_late (ball := ball) (k := k) (test := test)]
    simp only [mass, Chain.answer, mean_bind]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨r, _ | t⟩ := r <;> simp
  | mask | verdict => simp only [mass, Chain.answer, stays, mean_map, Option.elim_some, mean_const]
  | _ => simp only [mass, Chain.answer, lateAnswer, stays, mean_map, mean_map', Option.map_some, Option.elim_some, mean_const]
theorem mass_early (x : Use F p) (s : Early F p) : mass (earlyAnswer ball k test False x s) ≤ stays x s.seen := by
  cases x with
  | complete l =>
    simp only [mass, earlyAnswer, stays, mean_bind']
    refine mean_mono _ fun κ _ => ?_
    split_ifs with y
    · simp
    · rw [ind_pos y]; exact mass_le_one _
  | _ => exact mass_le_one _

theorem chained_le_late (D : Prog (Use F p) Use.Shown Prop) :
    value (chained test N ball k) D (some ({}, fun _ => [])) ≤ value (late N ball k test) D (some {}) := by
  have := couple_back (no := fun x => (x.refuse, [])) (no' := fun x => (x.refuse, [])) (ok' := fun x (t : Seen F p × Cells F) => t.1.Allows N x)
    (Given test) (fun x s μ ⟨_, ν, e, _⟩ t ht => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ ht); rfl)
    (given_step (N := N) (ball := ball) (k := k))
    (fun x s μ ⟨_, ν, e, _⟩ t ht => by
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ ht); rw [mass_chained, mass_late])
    D {} (.pure ({}, fun _ => []))
    ⟨⟨nofun, nofun, nofun⟩, .pure fun _ => [], (PMF.pure_map ..).symm, fun n => MoulinCores.redraw_pure n fun _ => []⟩
  rwa [mean_pure] at this
theorem early_le_chained (D : Prog (Use F p) Use.Shown Prop) :
    value (early N ball k test False) D (some {}) ≤ value (chained test N ball k) D (some ({}, fun _ => [])) := by
  have := couple_back (no := fun x => (x.refuse, [])) (no' := fun x => (x.refuse, [])) (ok' := fun x (t : Early F p) => t.seen.Allows N x) Stands
    (fun x s μ ⟨_, ν, _, e, _⟩ t ht => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ ht); rfl)
    (stands_step (N := N) (ball := ball) (k := k) (test := test))
    (fun x s μ ⟨_, ν, _, e, _⟩ t ht => by
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ ht); rw [mass_chained]; exact mass_early ..)
    D ({}, fun _ => []) (.pure {})
    ⟨fun _ => none, .pure 0, ⟨⟨nofun, nofun, nofun⟩, nofun, fun _ _ => rfl⟩, (PMF.pure_map (fun v => (⟨{}, v, fun _ => none⟩ : Early F p)) 0).symm,
      fun a h => (h.1 rfl).elim⟩
  rwa [mean_pure] at this

theorem stepBack : StepBack := fun _ _ _ _ _ _ D => by
  simp only [Run.odds, ← mean_ind]
  exact ENNReal.toReal_mono (mean_ind_ne_top _ _) ((early_le_chained D).trans (chained_le_late D))

end LateApproval
