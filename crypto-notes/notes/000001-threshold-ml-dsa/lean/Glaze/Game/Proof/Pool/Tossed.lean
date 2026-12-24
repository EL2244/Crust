import Glaze.Game.Proof.Pool.Below
/-! # The toss is set when a list is complete

The table of the plain oracles is read off the state of the tosses: under a tag, the cells of the toss are the stored twists. A tag
and a whole draw of twists are early draws of empty cells of that table. -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Classical Function
open scoped ENNReal
variable {Γ : Setting} {α : Type} {set : Bool} {s : TossSt Γ}

/-- The cell belongs to a toss that was set. -/
def TossSt.Named (s : TossSt Γ) (z : Ora₂ Γ) : Prop := ∃ seed l n id, z = .tossOut seed l n ∧ s.tossed seed = some id ∧ n < s.size id
/-- The flag of false totals after a read. -/
def TossSt.tot (s : TossSt Γ) : (z : Ora₂ Γ) → z.Ans → Prop
  | .link seed, v => s.total ∨ s.table (.link seed) = none ∧ ∃ id ∈ s.tossed seed, ∃ n < s.size id,
      (s.off id n).1 ≠ 0 ∧ ∀ j, (s.off id n).2 j + v j * (s.off id n).1 = 0
  | _, _ => s.total
theorem toss_plain {z : Ora₂ Γ} (h : ¬ s.Named z) : tossHost set (.ask z) s =
    (ro Ora₂.law z s.table).map fun r => (r.1, { s with table := r.2, total := s.tot z r.1 }) := by
  cases z with
  | tossOut seed l n =>
    rw [tossHost]; split
    · rw [if_neg fun lt => h ⟨_, _, _, _, rfl, ‹_›, lt⟩]; rfl
    · rfl
  | link seed => exact PMF.map_comp ..
  | _ => rfl
theorem toss_named {seed l n id} (h : s.tossed seed = some id) (lt : n < s.size id) : tossHost set (.ask (.tossOut seed l n)) s =
    (ro (V := fun _ => Party Γ.ρ → Twist Γ.R) (fun _ => tossed Γ.ρ Γ.R) (id, n) s.twists).map fun r =>
      (r.1 l, { s with twists := r.2 }) := by
  simp only [tossHost, h, lt, if_true]
/-- The state once a toss is set. -/
def TossSt.fixed (s : TossSt Γ) (id : B32) (tr : Bytes) (l : Party Γ.ρ → Option (Dig × Dig × B32)) (size : ℕ) (off : ℕ → Score × Four)
    (tag : Dig) : TossSt Γ := { s with
  table := update s.table (.toss tr id l) (some tag), tags := update s.tags id (some tag), tossed := update s.tossed tag (some id),
  size := update s.size id size, off := update s.off id off, early := s.early ∨ s.table (.toss tr id l) ≠ none,
  reused := s.reused ∨ s.tossed tag ≠ none ∨ s.table (.link tag) ≠ none ∨ ∃ i n, s.table (.tossOut tag i n) ≠ none }
theorem toss_fix {id tr l size off} : tossHost true (.fix id tr l size off) s =
    if s.tags id = none then (Common.unif Dig).map fun tag => ((), s.fixed id tr l size off tag) else .pure ((), s) := by
  simp only [tossHost, true_and]; rfl
/-- The states that one call can leave. -/
theorem toss_cases {x : TossOp Γ} {r} (hr : r ∈ (tossHost true x s).support) :
    (∃ z v, x = .ask z ∧ r.2 = { s with table := update s.table z (some v), total := s.tot z v }) ∨
    (∃ seed l n id w, x = .ask (.tossOut seed l n) ∧ s.tossed seed = some id ∧ r.2 = { s with twists := update s.twists (id, n) (some w) }) ∨
    (∃ id tr l size off tag, x = .fix id tr l size off ∧ s.tags id = none ∧ r.2 = s.fixed id tr l size off tag) ∨
    ∃ u, r.2 = { s with unready := u } := by
  rcases x with z | ⟨id, tr, l, size, off⟩ | ⟨id, seed, ok⟩
  · by_cases h : s.Named z
    · obtain ⟨seed, l, n, id, rfl, h, lt⟩ := h
      rw [toss_named h lt, PMF.mem_support_map_iff] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      exact .inr (.inl ⟨_, _, _, _, a.1, rfl, h, by rw [(mem_ro _ ha).1]; dsimp only; congr!⟩)
    · rw [toss_plain h, PMF.mem_support_map_iff] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      exact .inl ⟨z, a.1, rfl, by rw [← (mem_ro _ ha).1]⟩
  · rw [toss_fix] at hr; split at hr
    · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact .inr (.inr (.inl ⟨_, _, _, _, _, a, rfl, ‹_›, rfl⟩))
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact .inr (.inr (.inr ⟨_, rfl⟩))
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact .inr (.inr (.inr ⟨_, rfl⟩))
/-- A tag names the pool that holds it, and twists are stored only under a tag. -/
structure TossSt.Tidy (s : TossSt Γ) : Prop where
  tag : ∀ t id, s.tossed t = some id → s.tags id = some t
  twist : ∀ id n, s.tags id = none → s.twists (id, n) = none
theorem TossSt.Tidy.step (h : s.Tidy) {x : TossOp Γ} {r} (hr : r ∈ (tossHost true x s).support) : r.2.Tidy := by
  obtain ⟨z, v, -, e⟩ | ⟨seed, l, n, id, w, -, o, e⟩ | ⟨id, tr, l, size, off, tag, -, o, e⟩ | ⟨u, e⟩ := toss_cases hr <;> rw [e]
  · exact ⟨h.1, h.2⟩
  · refine ⟨h.1, fun id' n' e => ?_⟩
    have : (id', n') ≠ (id, n) := fun c => by cases c; rw [h.1 _ _ o] at e; cases e
    exact (update_of_ne this ..).trans (h.2 _ _ e)
  · refine ⟨fun t id' e => ?_, fun id' n e => ?_⟩ <;> simp only [TossSt.fixed, update_apply] at e ⊢ <;> split at e
    · simp_all
    · rw [if_neg fun c => by rw [c] at e; rw [h.1 _ _ e] at o; cases o]; exact h.1 _ _ e
    · cases e
    · exact h.2 _ _ e
  · exact ⟨h.1, h.2⟩

/-! ## The plain oracles -/
def plain : (x : TossOp Γ) → Prog (Ora₂ Γ) Ora₂.Ans x.Ans
  | .ask z => call z
  | .fix .. | .ready .. => pure ()
/-- The chance of an event over the plain oracles. -/
def worth (E : α → Prop) (P : Prog (TossOp Γ) TossOp.Ans α) (T : Tab (Ora₂.Ans (Γ := Γ))) : ℝ≥0∞ :=
  mean (lawWith (ro Ora₂.law) (P.via plain) T) fun r => ind (E r.1)
variable {E : α → Prop}
theorem worth_ask (z : Ora₂ Γ) (k) (T) : worth E (.ask (.ask z) k) T = mean (ro Ora₂.law z T) fun r => worth E (k r.1) r.2 := mean_bind ..
theorem worth_early (P) {T : Tab (Ora₂.Ans (Γ := Γ))} {z} (h : T z = none) :
    worth E P T = mean z.law fun v => worth E P (update T z (some v)) := ro_early _ z _ T h fun _ _ _ => rfl
theorem unset_eq (P : Prog (TossOp Γ) TossOp.Ans α) (h : ∀ t, s.tossed t = none) :
    mean (lawWith (tossHost false) P s) (fun r => ind (E r.1)) = worth E P s.table := by
  induction P generalizing s with
  | ret a => exact (mean_pure ..).trans (mean_pure (a, s.table) fun r => ind (E r.1)).symm
  | draw l k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b h).trans (mean_bind ..).symm)
  | ask x k ih =>
    rw [lawWith, mean_bind]
    rcases x with z | _ | _
    · rw [toss_plain fun ⟨_, _, _, _, _, e, _⟩ => by simp [h] at e, mean_map, worth_ask]
      exact mean_congr _ fun r _ => ih _ h
    all_goals exact (mean_pure ..).trans (ih () h)
/-- Cells that may each be drawn early may all be drawn early. -/
theorem early_all {ι β : Type} [Fintype ι] [DecidableEq ι] (p : PMF β) (G : (ι → Option β) → ℝ≥0∞)
    (h : ∀ w i, w i = none → G w = mean p fun v => G (update w i (some v))) :
    G (fun _ => none) = mean (indep fun _ : ι => p) fun w => G fun i => some (w i) := by
  have again (j : ι) (g : (ι → β) → ℝ≥0∞) : mean (indep fun _ : ι => p) g =
      mean p fun a => mean (indep fun _ : ι => p) fun w => g (update w j a) := by
    simp only [indep, mean_map]
    rw [mean_each_update _ (Fintype.equivFin ι j)]
    simp only [update_comp_equiv, Equiv.symm_apply_apply]
  have part (S : Finset ι) : G (fun _ => none) = mean (indep fun _ : ι => p) fun w => G fun i => if i ∈ S then some (w i) else none := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [ih, again j fun w => G fun i => if i ∈ insert j S then some (w i) else none, mean_comm]
      refine mean_congr _ fun w _ => (h _ j (if_neg hj)).trans (mean_congr _ fun v _ => congrArg G (funext fun i => ?_))
      by_cases e : i = j <;> simp [e]
  simpa using part Finset.univ

/-! ## The table that the state of the tosses shows -/
def TossSt.view (s : TossSt Γ) : Tab (Ora₂.Ans (Γ := Γ))
  | .tossOut seed l n => (s.tossed seed).elim (s.table (.tossOut seed l n)) fun id =>
      if n < s.size id then (s.twists (id, n)).map (· l) else s.table (.tossOut seed l n)
  | z => s.table z
theorem view_other {z : Ora₂ Γ} (h : ¬ s.Named z) : s.view z = s.table z := by
  cases z with
  | tossOut seed l n =>
    rw [TossSt.view]
    rcases e : s.tossed seed with _ | id
    · rfl
    · exact if_neg fun lt => h ⟨_, _, _, _, rfl, e, lt⟩
  | _ => rfl
theorem view_named {seed l n id} (h : s.tossed seed = some id) (lt : n < s.size id) :
    s.view (.tossOut seed l n) = (s.twists (id, n)).map (· l) := by simp only [TossSt.view, h, Option.elim_some, lt, if_true]
theorem view_update {z : Ora₂ Γ} (h : ¬ s.Named z) (o t) :
    TossSt.view { s with table := update s.table z o, total := t } = update s.view z o := by
  funext y
  by_cases n : s.Named y
  · rw [update_of_ne fun c : y = z => h (c ▸ n)]
    obtain ⟨seed, l, n, id, rfl, e, lt⟩ := n
    rw [view_named e lt]; exact view_named e lt
  · refine (view_other (by exact n)).trans ?_
    by_cases c : y = z
    · subst c; simp
    · simp only [update_of_ne c, view_other n]
/-- The table with the cells of one attempt under one seed set to `w`. -/
def fill (T : Tab (Ora₂.Ans (Γ := Γ))) (seed : Dig) (n : ℕ) (w : Party Γ.ρ → Option (Twist Γ.R)) : Tab (Ora₂.Ans (Γ := Γ))
  | .tossOut seed' l n' => if seed' = seed ∧ n' = n then w l else T (.tossOut seed' l n')
  | z => T z
theorem fill_update (T : Tab (Ora₂.Ans (Γ := Γ))) (seed n w l v) :
    update (fill T seed n w) (.tossOut seed l n) v = fill T seed n (update w l v) := by
  funext y
  by_cases c : y = .tossOut seed l n
  · subst c; simp [fill]
  · rw [update_of_ne c]
    cases y with
    | tossOut seed' l' n' =>
      simp only [fill]; split
      · rw [update_of_ne fun e => c (by simp_all)]
      · rfl
    | _ => rfl
theorem view_twists {_ : DecidableEq (B32 × ℕ)} (h : s.Tidy) {seed n id} (e : s.tossed seed = some id) (lt : n < s.size id) (w) :
    TossSt.view { s with twists := update s.twists (id, n) w } = fill s.view seed n fun l => w.map (· l) := by
  funext y
  cases y with
  | tossOut seed' l n' =>
    simp only [fill]; split
    · obtain ⟨rfl, rfl⟩ := ‹_›
      exact (view_named (by exact e) (by exact lt)).trans (by simp)
    · simp only [TossSt.view]
      rcases e' : s.tossed seed' with _ | id'
      · rfl
      · rw [Option.elim_some, Option.elim_some, update_of_ne fun c => ?_]
        cases c; have := (h.1 _ _ e).symm.trans (h.1 _ _ e'); simp_all
  | _ => rfl
theorem view_fixed (h : s.Tidy) {id tr l size off tag} (o : s.tags id = none) (r : ¬ (s.fixed id tr l size off tag).reused) :
    (s.fixed id tr l size off tag).view = update s.view (.toss tr id l) (some tag) := by
  simp only [TossSt.fixed, not_or, not_not, not_exists] at r
  funext y
  cases y with
  | tossOut seed i n =>
    rw [update_of_ne (by simp)]
    simp only [TossSt.view, TossSt.fixed, update_of_ne (show Ora₂.tossOut seed i n ≠ .toss tr id l by simp)]
    by_cases c : seed = tag
    · subst c; simp [r, h.2 _ _ o]
    · rw [update_of_ne c]
      rcases e : s.tossed seed with _ | id'
      · rfl
      · rw [Option.elim_some, Option.elim_some, update_of_ne fun c => by rw [c] at e; rw [h.1 _ _ e] at o; cases o]
  | toss tr' id' l' =>
    by_cases c : Ora₂.toss tr' id' l' = .toss tr id l
    · cases c; simp [TossSt.view, TossSt.fixed]
    · simp only [TossSt.view, TossSt.fixed, update_of_ne c]
  | _ => simp [TossSt.view, TossSt.fixed]

theorem flagged (P : Prog (TossOp Γ) TossOp.Ans α) (h : s.early ∨ s.reused) :
    1 ≤ mean (lawWith (tossHost true) P s) fun r => ind (E r.1 ∨ r.2.early ∨ r.2.reused) := by
  refine le_mean _ fun r hr => (ind_pos (.inr (lawWith_inv (Inv := fun s => s.early ∨ s.reused) (fun x s h r hr => ?_) P h r hr))).ge
  obtain ⟨z, v, -, e⟩ | ⟨seed, l, n, id, w, -, o, e⟩ | ⟨id, tr, l, size, off, tag, -, o, e⟩ | ⟨u, e⟩ := toss_cases hr <;> rw [e]
  exacts [h, h, h.imp .inl .inl, h]
theorem worth_le (P : Prog (TossOp Γ) TossOp.Ans α) (h : s.Tidy) :
    worth E P s.view ≤ mean (lawWith (tossHost true) P s) fun r => ind (E r.1 ∨ r.2.early ∨ r.2.reused) := by
  induction P generalizing s with
  | ret a => exact (mean_pure ..).le.trans (le_trans (by exact ind_mono .inl) (Eq.ge (mean_pure ..)))
  | draw l k ih => exact (mean_bind ..).le.trans ((mean_mono _ fun b _ => ih b h).trans (mean_bind ..).ge)
  | ask x k ih =>
    rw [lawWith, mean_bind]
    refine le_trans ?_ (mean_mono (g := fun r => if r.2.early ∨ r.2.reused then 1 else worth E (k r.1) r.2.view) _ fun r hr => by
      split
      · exact flagged _ ‹_›
      · exact ih _ (h.step hr))
    have le (a) (t : TossSt Γ) : worth E (k a) t.view ≤ if t.early ∨ t.reused then 1 else worth E (k a) t.view := by
      split
      · exact mean_ind_le_one ..
      · rfl
    rcases x with z | ⟨id, tr, l, size, off⟩ | ⟨id, seed, ok⟩
    · refine le_trans (le_of_eq ?_) (mean_mono _ fun r _ => le r.1 r.2)
      by_cases n : s.Named z
      · obtain ⟨seed, l, n, id, rfl, e, lt⟩ := n
        rw [toss_named e lt, mean_map]
        rcases c : s.twists (id, n) with _ | w
        · have := @view_twists Γ s inferInstance h _ _ _ e lt none
          rw [← c, update_eq_self, c] at this
          rw [ro_none _ c, mean_map, show s.view = _ from this]
          refine (early_all Γ.R.twist (fun w => worth E _ (fill s.view seed n w)) fun w i hw => ?_).trans (mean_congr _ fun w _ => ?_)
          · rw [worth_early (z := .tossOut seed i n) _ (by simpa [fill] using hw)]
            simp only [fill_update]; rfl
          · rw [worth_ask, ro_some (v := w l) _ (by simp [fill]), mean_pure]
            dsimp only; rw [view_twists h e lt]; rfl
        · rw [ro_some _ c, mean_pure, worth_ask, ro_some (v := w l) _ (by rw [view_named e lt, c]; rfl), mean_pure]
      · rw [toss_plain n, mean_map, worth_ask]
        rcases c : s.table z with _ | v
        · rw [ro_none _ c, ro_none _ ((view_other n).trans c), mean_map, mean_map]
          simp only [view_update n]
        · rw [ro_some _ c, ro_some _ ((view_other n).trans c), mean_pure, mean_pure]; rfl
    · rw [toss_fix]; split
      · rw [mean_map]
        by_cases c : s.table (.toss tr id l) = none
        · refine (worth_early (k ()) (T := s.view) (z := .toss tr id l) c).le.trans (mean_mono _ fun tag _ => ?_)
          split
          · exact mean_ind_le_one ..
          · rw [view_fixed h ‹_› (not_or.1 ‹_›).2]
        · exact (mean_ind_le_one ..).trans (le_mean _ fun tag _ => (if_pos (.inl (.inr c))).ge)
      · exact (le () s).trans (Eq.ge (mean_pure ..))
    · exact (le () _).trans (Eq.ge (mean_pure ..))
theorem tossed : Tossed := fun _ C Qa Qr D _ _ _ _ => by
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_
  rw [mean_above C Qa Qr true false false D fun a _ => ind a, mean_above C Qa Qr true true false D fun a t => ind (a ∨ t.early ∨ t.reused)]
  refine mean_mono _ fun K _ => (unset_eq (above C Qa Qr true false D K) (E := fun a => a.1.1.1) fun _ => rfl).le.trans
    (le_trans (le_of_eq ?_) (worth_le (above C Qa Qr true false D K) (E := fun a => a.1.1.1) ⟨fun _ _ e => (by cases e), fun _ _ _ => rfl⟩))
  exact congrArg _ (funext fun z => (view_other fun ⟨_, _, _, _, _, e, _⟩ => by cases e).symm)

end Glaze.Game.Hybrid
