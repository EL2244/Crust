import RimeCapped.Proof.Front.Rules
/-! # The step Open -/
noncomputable section
namespace RimeCapped.Mid
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {b k : ℕ} {t : St ρ} {ω : Hidden ρ} {T T' : Table D} {g : Dig}

theorem Rec.Same.refl (u : Rec ρ) (σ : Secret ρ) : u.Same σ σ := by
  refine ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  cases u <;> simp
theorem put_put (t : St ρ) (k : ℕ) (u u' : Rec ρ) : (t.put k u).put k u' = t.put k u' := by simp [St.put]
theorem open_run (bk : Books ρ) (u : Committed ρ) (list S) {β : Type} (f : Opened ρ → β) :
    (do let v ← RimeCapped.«open» D i (← need (some g)) bk u list S; pure (f v) : Step D β).run =
      if list i = (u.cm, u.cm') ∧ bk.att + ρ.K ≤ ρ.Qa ∧ bk.Holds ρ.ns then
        Code.ask D (.view g list S) >>= fun vw => pure (some (f ⟨u, bk.next, list, S, vw⟩)) else pure none := by
  split_ifs with c
  · simp [RimeCapped.«open», test, need, c, OptionT.mk, OptionT.run, bind, OptionT.bind, pure, OptionT.pure, Prog.bind, Code.ask, call,
      liftM, monadLift, MonadLift.monadLift, OptionT.lift]
  · simp [RimeCapped.«open», test, need, c, OptionT.mk, OptionT.run, bind, OptionT.bind, pure, OptionT.pure, Prog.bind]

variable {cm cm' : Dig} {sent S : Fin ρ.K → ρ.Index} {list : Fin ρ.T → Dig × Dig}
/-- The game's table once the keys of the order are drawn. -/
def ordered (T : Table D) (vw : Dig) (others : Option (Fin ρ.T → Seed × LowPads ρ)) (keys : Fin ρ.K → ρ.Keys) : Table D :=
  others.elim T fun o => puts ρ.K (fun j => cell (.order vw (fun l => (o l).1) j)) keys T
theorem order_inj (vw : Dig) (sds : Fin ρ.T → Seed) : Injective fun j : Fin ρ.K => cell (ρ := ρ) (.order vw sds j) :=
  fun _ _ e => by simpa using e
theorem ordered_other {vw others keys} {c : Cell ρ} (h : ∀ vw sds j, c ≠ .order vw sds j) :
    ordered T vw others keys (cell c) = T (cell c) := by
  cases others with
  | none => rfl
  | some o => exact puts_other _ fun j e => h _ _ j (by simpa using e)
theorem opened_tabs (h : Tabs i a b t ω T T') (hg : t.gid = some g) (hk : k < t.count) (hu : t.log k = .committed cm cm' sent)
    (hl : list i = (cm, cm')) (vw : Dig) :
    let others := Front.found i (ω k).sd fun l x p => T'.low g l x = some ((list l).1, some p)
    (∀ o, others = some o → ∀ j, T (cell (.order vw (fun l => (o l).1) j)) = none) ∧ ∀ keys,
      let v := opened i a t T' k g cm cm' sent list S vw (ω k).sd (ω k).y keys
      Tabs i a (b + ρ.K) v.1 ω (ordered T vw others keys) v.2 := by
  intro others
  have H := h.holds g hg k hk
  rw [hu] at H
  obtain ⟨H1, H2⟩ := H
  obtain ⟨s1, s2⟩ := h.show_low hg hk (by rw [hu]; rfl) H1
  obtain ⟨f1, f2⟩ := h.found_low list (sd := (ω k).sd) (by rw [hl]; exact H1)
  have s3 (o) (ho : others = some o) (j) := s2 vw (fun l => (o l).1) j (by simp [(f1 o ho).1])
  refine ⟨fun o ho j => (s3 o ho j).1, fun keys => ?_⟩
  have low (l y) : (ordered T vw others keys).low g l y = T.low g l y := ordered_other (by simp)
  have mid : Tabs i a (b + ρ.K) (t.put k (.gone true (t.log k).shown')) ω (ordered T vw others keys)
      (opened i a t T' k g cm cm' sent list S vw (ω k).sd (ω k).y keys).2 := by
    show Tabs i a _ _ ω (ordered T vw others keys) (others.elim _ _)
    rcases ho : others with _ | o
    · exact s1.mono le_self_add
    · exact s1.add_orders vw _ (fun j => (s3 o ho j).2) (fun j => (s3 o ho j).1) keys
  have := (mid.put (k := k) (g := g) (u := .opened ⟨⟨0, (ω k).sd, 0, cm, cm', 0, (ω k).y⟩, t.books.next, list, S, vw⟩ sent others keys) hg
    (by simp [St.put, Rec.shown]) (by simp [St.put, Rec.shown', hu])
    ⟨hl, (low _ _).trans H1, (ordered_other (by simp)).trans H2, fun o ho => ⟨(f1 o ho).1, fun l hl => (low _ _).trans ((f1 o ho).2 l hl),
      fun j => by
        show ordered T vw others keys _ = _
        rw [ho]; exact puts_self (order_inj vw _) keys j⟩⟩
    (fun sds hs => f2 sds fun l => by simpa only [low] using hs l)
    (fun tk n j hn => (ordered_other (by simp)).trans (h.unread k hk _ (by rw [hu]; exact hn)))).books
    ((t.books.opened ρ.ns).drawn ρ.K) t.flagged
  rw [put_put] at this
  exact this

def openReal (D : Draws ρ) (i : Fin ρ.T) (h : ℕ) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index) (s : State ρ) : Session ρ → Step D (Seed × State ρ)
  | .committed u => do
    let v ← RimeCapped.«open» D i (← need s.gid) s.books u list S
    pure (u.sd, { s with sessions := s.sessions.set h (.opened v), books := (s.books.opened ρ.ns).drawn ρ.K })
  | _ => failure
def openMid (i : Fin ρ.T) (a : Rho × Mat) (t : St ρ) (T : Table D) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index) (k : ℕ) : Rec ρ → PMF (Done D Seed)
  | .committed cm cm' sent => t.gid.elim (pure (none, T)) fun g => «open» i a t T k g cm cm' sent list S
  | _ => pure (none, T)
theorem step_open (h list S) : StepAt D i a x (.open h list S) := by
  intro t T' b Q N hQ hN
  have hc : cost (ρ := ρ) (.open h list S) = ρ.T + 3 * ρ.K + 7 := rfl
  have e1 : RimeCapped.answer D i a x (.open h list S) = fun s => s.take D h (openReal D i h list S s) := rfl
  have e2 : answer D i a x (.open h list S) (t, T') = take t T' h (openMid i a t T' list S) := rfl
  have cnt := answer_count (D := D) (i := i) (a := a) (x := x) (t := t) (T := T') (.open h list S) nofun
  rw [e2] at cnt
  rw [e1, e2]
  refine matches_take h (openReal D i h list S) (openMid i a t T' list S) le_self_add (fun _ => rfl) cnt fun k hk hs => ?_
  have hlt := hs.lt_count hk
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (hs.gid (by omega))
  have fail (p : PMF (Done D Seed)) (e : ℝ≥0∞) (d : Hidden ρ → Code D (Option (Seed × State ρ))) (hp : p = pure (none, T'))
      (hd : ∀ ω, d ω = (failure : Step D (Seed × State ρ)).run) : ∃ (eager : Hidden ρ → PMF (Done D Seed)) (err : Hidden ρ → ℝ≥0∞),
      (∀ ω T, Tabs i a b t ω T T' → Below (Ends i a (b + cost (.open h list S)) t k ω) (err ω) (d ω) T (eager ω)) ∧
      (∀ Φ : Done D Seed → Hidden ρ → ℝ≥0∞, Stable Φ → mean (hidden D a.2 t.count) (fun ω => mean (eager ω) (Φ · ω)) ≤
        mean p fun r => mean (hidden D a.2 t.count) (Φ r)) ∧ mean (hidden D a.2 t.count) err ≤ e :=
    ⟨fun _ => pure (none, T'), fun _ => 0, fun ω T hT => hd ω ▸ below_fail hT le_self_add, fun Φ _ => by simp [hp], by simp⟩
  rcases hu : t.log k with ⟨cm, cm', sent⟩ | _ | _ | _ | _ | _
  swap; · exact fail _ _ _ rfl fun _ => rfl
  swap; · exact fail _ _ _ rfl fun _ => rfl
  swap; · exact fail _ _ _ rfl fun _ => rfl
  swap; · exact fail _ _ _ rfl fun _ => rfl
  swap; · exact fail _ _ _ rfl fun _ => rfl
  have run1 (ω : Hidden ρ) := open_run (D := D) (i := i) (g := g) t.books ⟨(ω k).tk, (ω k).sd, (ω k).sd', cm, cm', (ω k).fine, (ω k).y⟩ list S
    fun v => ((ω k).sd, ({ t.real ω with
      sessions := (t.real ω).sessions.set h (.opened v), books := (t.books.opened ρ.ns).drawn ρ.K } : State ρ))
  by_cases c : list i = (cm, cm') ∧ t.books.att + ρ.K ≤ ρ.Qa ∧ t.books.Holds ρ.ns
  swap
  · refine fail _ _ _ (by simp only [openMid, hg, Option.elim, «open», if_neg c]) fun ω => ?_
    have := run1 ω
    rw [if_neg c, ← hg] at this
    exact this
  refine ⟨fun ω => (run (Code.ask D (.view g list S)) T').bind fun r => (each ρ.K fun _ => unif ρ.Keys).bind fun keys =>
    let v := opened i a t r.2 k g cm cm' sent list S r.1 (ω k).sd (ω k).y keys
    pure (some ((ω k).sd, v.1), v.2), fun _ => clash Q N, fun ω T hT => ?_, fun Φ hΦ => ?_, ?_⟩
  · have := run1 ω
    rw [if_pos c, ← hg] at this
    refine Below.congr (d := _) ?_ (congrArg (run · T) this) rfl
    have nk : ¬ Keyed i t ω (cell (.view g list S)) := by simp [Keyed, Hides]
    refine ((lockstep hT (open_ask nk) (Q := Q) (N := N) (by omega) (by omega)).bind (e' := 0) fun r r' ⟨e1, e2, _⟩ => ?_).weaken (by simp)
    obtain ⟨o1, o2⟩ := opened_tabs (S := S) e2 hg hlt hu c.1 r'.1
    have fin (keys) : Below (Ends i a (b + cost (.open h list S)) t k ω) 0 (pure (some ((ω k).sd, ({ t.real ω with
        sessions := (t.real ω).sessions.set h (.opened ⟨⟨(ω k).tk, (ω k).sd, (ω k).sd', cm, cm', (ω k).fine, (ω k).y⟩, t.books.next, list, S, r.1⟩),
        books := (t.books.opened ρ.ns).drawn ρ.K } : State ρ))))
        (ordered r.2 r'.1 (Front.found i (ω k).sd fun l x p => r'.2.low g l x = some ((list l).1, some p)) keys)
        (let v := opened i a t r'.2 k g cm cm' sent list S r'.1 (ω k).sd (ω k).y keys; pure (some ((ω k).sd, v.1), v.2)) := by
      refine Below.pure ⟨?_, (o2 keys).mono (by omega)⟩
      have := real_set (ω := ω) hs hk (.opened ⟨⟨0, (ω k).sd, 0, cm, cm', 0, (ω k).y⟩, t.books.next, list, S, r'.1⟩ sent
        (Front.found i (ω k).sd fun l x p => r'.2.low g l x = some ((list l).1, some p)) keys)
      rw [e1]
      exact congrArg (fun s => some ((ω k).sd, ({ t.real ω with sessions := s, books := (t.books.opened ρ.ns).drawn ρ.K } : State ρ))) this
    rcases ho : (Front.found i (ω k).sd fun l x p => r'.2.low g l x = some ((list l).1, some p)) with _ | o
    · rw [ho] at fin
      exact (Below.right _ (e := fun _ => 0) fun keys _ => fin keys).weaken (by simp)
    · rw [ho] at fin
      exact Below.puts (order_inj r'.1 _) (o1 o ho) (unif ρ.Keys) (fun _ v => v) (fun _ => (PMF.map_id _).symm) fin
  · simp only [openMid, hg, Option.elim, «open», if_pos c, mean_bind, mean_bind', mean_pure', unif_pi (n := ρ.K) (α := ρ.Keys)]
    rw [redraw_open hlt]
    simp only [update_self]
    rw [mean_comm (run _ _)]
    refine mean_mono _ fun sd _ => ?_
    rw [mean_comm (run _ _)]
    refine mean_mono _ fun y _ => ?_
    rw [mean_comm]
    refine mean_mono _ fun r _ => ?_
    rw [mean_comm]
    refine mean_mono _ fun keys _ => mean_mono _ fun ω _ => (hΦ _ _ _ _ fun k' _ => ?_).le
    by_cases e : k' = k
    · subst e; simp [opened, St.put, Rec.Same, Rec.shown]
    · rw [update_of_ne e]; exact .refl _ _
  · rw [mean_const, hc]
    refine le_trans ?_ le_self_add
    calc clash Q N ≤ 1 * (guess N + clash Q N) := by rw [one_mul]; exact le_add_self
      _ ≤ _ := by gcongr; exact_mod_cast (by omega : 1 ≤ ρ.T + 3 * ρ.K + 7)
end RimeCapped.Mid
