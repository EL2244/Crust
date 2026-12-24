import MoulinTables.Proof.Plan
import MoulinCores.Proof.Redraw
import Common.Ladder.Proof.Merge

/-! # Late draws cell by cell, for hosts that can lose

A cell is *live* while a later call may read it. Only live cells have a stated distribution. -/
noncomputable section
namespace MoulinTables.Late
open Common Common.KeyOnly Function Classical
open MoulinCores (redraw redraw_redraw redraw_comm)
open scoped ENNReal
variable {Q τ τ' S ι β : Type} {R : Q → Type}

/-- The chance of the event on a run that is not lost. -/
def val (h : (x : Q) → Option τ → PMF (R x × Option τ)) (D : Prog Q R Prop) (s : Option τ) : ℝ≥0∞ :=
  mean (lawWith h D s) fun r => ind (r.1 ∧ r.2 ≠ none)
theorem odds_kept (h : (x : Q) → Option τ → PMF (R x × Option τ)) (s : τ) (D : Prog Q R Prop) : (kept h s).odds D = (val h D (some s)).toReal := by
  rw [val, mean_ind]; rfl
theorem val_ne_top (h : (x : Q) → Option τ → PMF (R x × Option τ)) (D : Prog Q R Prop) (s) : val h D s ≠ ⊤ := mean_ind_ne_top _ _
theorem val_ask (h : (x : Q) → Option τ → PMF (R x × Option τ)) (x : Q) (k : R x → Prog Q R Prop) (s) :
    val h (.ask x k) s = mean (h x s) fun r => val h (k r.1) r.2 := by simp only [val, lawWith, mean_bind]
theorem val_draw (h : (x : Q) → Option τ → PMF (R x × Option τ)) {γ : Type} (d : PMF γ) (k : γ → Prog Q R Prop) (s) :
    val h (.draw d k) s = mean d fun b => val h (k b) s := by simp only [val, lawWith, mean_bind]
variable {ok : Q → τ → Prop} {no : (x : Q) → R x} {h : (x : Q) → τ → PMF (R x × Option τ)}
theorem val_none (D : Prog Q R Prop) : val (guarded ok no h) D none = 0 := by
  induction D with
  | ret a => simp [val, lawWith, ind]
  | draw d k ih => rw [val_draw]; simp only [ih, mean_const]
  | ask x k ih => rw [val_ask, guarded, show (pure (no x, none) : PMF (R x × Option τ)) = PMF.pure _ from rfl, mean_pure, ih]
theorem val_refused {x : Q} {s : τ} (k : R x → Prog Q R Prop) (n : ¬ ok x s) : val (guarded ok no h) (.ask x k) (some s) = 0 := by
  rw [val_ask, guarded, if_neg n, show (pure (no x, none) : PMF (R x × Option τ)) = PMF.pure _ from rfl, mean_pure, val_none]
theorem val_allowed {x : Q} {s : τ} (k : R x → Prog Q R Prop) (n : ok x s) :
    val (guarded ok no h) (.ask x k) (some s) = mean (h x s) fun r => val (guarded ok no h) (k r.1) r.2 := by
  rw [val_ask, guarded, if_pos n]

/-- A map of states that the two hosts respect. -/
theorem val_map {ok' : Q → τ' → Prop} {h' : (x : Q) → τ' → PMF (R x × Option τ')} (π : τ → τ') (hok : ∀ x t, ok x t ↔ ok' x (π t))
    (e : ∀ x t, ok x t → (h x t).map (fun r => (r.1, r.2.map π)) = h' x (π t)) (D : Prog Q R Prop) (t : τ) :
    val (guarded ok no h) D (some t) = val (guarded ok' no h') D (some (π t)) := by
  induction D generalizing t with
  | ret a => simp [val, lawWith]
  | draw d k ih => simp only [val_draw, ih]
  | ask x k ih =>
    by_cases n : ok x t
    · rw [val_allowed k n, val_allowed k ((hok x t).1 n), ← e x t n, mean_map]
      refine mean_congr _ fun r _ => ?_
      rcases r with ⟨r, _ | s⟩
      · simp only [Option.map_none, val_none]
      · exact ih r s
    · rw [val_refused k n, val_refused k fun n' => n ((hok x t).2 n')]

section Cells
variable (L : (x : Q) → S → PMF (R x × Option S)) (E : (x : Q) → S × (ι → β) → PMF (R x × Option (S × (ι → β))))
  (live : S → ι → Prop) (post : S → ι → PMF β) (x : Q) (u : S)
/-- The cells other than `a` keep their distributions. -/
def Others (a : Option ι) : Prop := ∀ r ∈ (L x u).support, ∀ s ∈ r.2, ∀ b, some b ≠ a → live s b → live u b ∧ post s b = post u b
/-- The reply and the state first, and then the cell. -/
def thenCell (g : R x → S → PMF β) : PMF (R x × Option (S × β)) :=
  (L x u).bind fun r => r.2.elim (.pure (r.1, none)) fun s => (g r.1 s).map fun h => (r.1, some (s, h))
/-- A call reads no cell, or it reads and changes the cell `a` alone. -/
inductive Step : Prop
  | idle (e : ∀ m, E x (u, m) = (L x u).map fun r => (r.1, r.2.map (·, m))) (o : Others L live post x u none)
  | cell (a : ι) (f : β → PMF (R x × Option (S × β))) (g : R x → S → PMF β)
      (reads : ∀ m, E x (u, m) = (f (m a)).map fun r => (r.1, r.2.map fun t => (t.1, update m a t.2)))
      (agrees : live u a ∧ (post u a).bind f = thenCell L x u g ∨ ∀ c, f c = thenCell L x u g)
      (own : ∀ r ∈ (L x u).support, ∀ s ∈ r.2, live s a → g r.1 s = post s a) (o : Others L live post x u (some a))
variable {L E live post x u}
/-- The last read of a cell: the replies and states agree, and the cell is no longer live. -/
theorem Step.last [Inhabited β] (a : ι) (f : β → PMF (R x × Option (S × β)))
    (reads : ∀ m, E x (u, m) = (f (m a)).map fun r => (r.1, r.2.map fun t => (t.1, update m a t.2))) (l : live u a)
    (agrees : ((post u a).bind f).map (fun r => (r.1, r.2.map Prod.fst)) = L x u)
    (dead : ∀ r ∈ (L x u).support, ∀ s ∈ r.2, ¬ live s a) (o : Others L live post x u (some a)) : Step L E live post x u := by
  set J := (post u a).bind f
  let π (r : R x × Option (S × β)) : R x × Option S := (r.1, r.2.map Prod.fst)
  refine .cell a f (fun r s => (given J (π · = (r, some s))).map fun j => (j.2.map Prod.snd).getD default) reads (.inl ⟨l, ?_⟩)
    (fun r hr s hs hl => absurd hl (dead r hr s hs)) o
  rw [thenCell, ← agrees]
  refine (Ladder.map_bind_given J π).symm.trans (bind_congr_support _ fun c hc => ?_)
  obtain ⟨r, _ | s⟩ := c
  · refine (PMF.bind_pure _).symm.trans ((bind_congr_support _ fun j hj => ?_).trans (PMF.bind_const _ _))
    obtain ⟨j, _ | t⟩ := j
    · obtain rfl : j = r := congrArg Prod.fst (Ladder.given_spec J π hc hj)
      rfl
    · cases congrArg Prod.snd (Ladder.given_spec J π hc hj)
  · simp only [Option.elim_some, PMF.map_comp]
    refine (PMF.bind_pure _).symm.trans (bind_congr_support _ fun j hj => ?_)
    obtain ⟨j, _ | t⟩ := j
    · cases congrArg Prod.snd (Ladder.given_spec J π hc hj)
    · obtain ⟨rfl, e⟩ := Prod.mk.inj (Ladder.given_spec J π hc hj)
      obtain rfl : t.1 = s := Option.some.inj e
      rfl

/-- **Late draws.** -/
theorem val_late {ok : Q → S → Prop} (Inv : S → Prop) (keeps : ∀ x u, Inv u → ok x u → ∀ r ∈ (L x u).support, ∀ s ∈ r.2, Inv s)
    (step : ∀ x u, Inv u → ok x u → Step L E live post x u) (D : Prog Q R Prop) :
    ∀ (u : S) (μ : PMF (ι → β)), Inv u → (∀ a, live u a → redraw a (post u a) μ = μ) →
      mean μ (fun m => val (guarded (fun x t => ok x t.1) no E) D (some (u, m))) = val (guarded ok no L) D (some u) := by
  induction D with
  | ret a => intro u μ _ _; simp [val, lawWith]
  | draw d k ih =>
    intro u μ hu hμ
    simp only [val_draw]
    rw [mean_comm]
    exact mean_congr _ fun b _ => ih b u μ hu hμ
  | ask x k ih =>
    intro u μ hu hμ
    by_cases n : ok x u
    swap
    · rw [val_refused k n]
      simp only [fun m => val_refused (no := no) (h := E) (ok := fun x t => ok x t.1) (s := (u, m)) k n, mean_const]
    simp only [fun m => val_allowed (no := no) (h := E) (ok := fun x t => ok x t.1) (s := (u, m)) k n]
    rw [val_allowed k n]
    rcases step x u hu n with ⟨e, o⟩ | ⟨a, f, g, reads, agrees, own, o⟩
    · simp only [e, mean_map]
      rw [mean_comm]
      refine mean_congr _ fun r hr => ?_
      obtain ⟨r, _ | s⟩ := r
      · simp only [Option.map_none, val_none, mean_const]
      · exact ih r s μ (keeps x u hu n _ hr s rfl) fun b hb => by
          obtain ⟨l, p⟩ := o _ hr s rfl b (by simp) hb
          rw [p, hμ b l]
    · let G (m : ι → β) (r : R x × Option (S × β)) :=
        val (guarded (fun x t => ok x t.1) no E) (k r.1) (r.2.map fun t => (t.1, update m a t.2))
      have e1 : mean μ (fun m => mean (f (m a)) (G m)) = mean μ fun m => mean (thenCell L x u g) (G m) := by
        rcases agrees with ⟨l, e⟩ | e
        · conv_lhs => rw [← hμ a l]
          simp only [redraw, mean_bind, mean_map, update_self, ← e, G, update_idem]
        · simp only [e]
      simp only [reads, mean_map]
      refine e1.trans ?_
      simp only [thenCell, mean_bind]
      rw [mean_comm]
      refine mean_congr _ fun r hr => ?_
      obtain ⟨r, _ | s⟩ := r
      · simp only [Option.elim_none, mean_pure, G, Option.map_none, val_none, mean_const]
      · refine Eq.trans ?_ (ih r s (redraw a (g r s) μ) (keeps x u hu n _ hr s rfl) fun b hb => ?_)
        · simp only [Option.elim_some, mean_map, G, Option.map_some, redraw, mean_bind]
        · by_cases e : b = a
          · subst e; rw [← own _ hr s rfl hb, redraw_redraw]
          · obtain ⟨l, p⟩ := o _ hr s rfl b (by simpa using e) hb
            rw [p, redraw_comm e, hμ b l]
/-- From a start with no live cell. -/
theorem val_late_start {ok : Q → S → Prop} (Inv : S → Prop) (keeps : ∀ x u, Inv u → ok x u → ∀ r ∈ (L x u).support, ∀ s ∈ r.2, Inv s)
    (step : ∀ x u, Inv u → ok x u → Step L E live post x u) (D : Prog Q R Prop) (u : S) (m : ι → β) (hu : Inv u) (none : ∀ a, ¬ live u a) :
    val (guarded (fun x t => ok x t.1) no E) D (some (u, m)) = val (guarded ok no L) D (some u) := by
  simpa only [mean_pure] using val_late (no := no) Inv keeps step D u (.pure m) hu fun a l => absurd l (none a)
end Cells

end MoulinTables.Late
