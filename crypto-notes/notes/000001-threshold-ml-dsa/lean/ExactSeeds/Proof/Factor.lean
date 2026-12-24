import ExactSeeds.Proof.FactorState
/-! # One attempt split off from a run

A run in which attempt `k` is answered by one core and all others by another equals the run of an outer driver under the
host with one attempt. The outer driver answers all other attempts itself, keeps all stages and the whole log, and passes
the steps on attempt `k` down as steps on attempt 0. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common Online
open LowerBounds.Exact (law Plain)
open scoped ENNReal
variable {δ ε α β : Type}

/-- A core that makes no calls. -/
abbrev FactorClosed (δ : Type) := Core Empty (fun _ => Unit) δ
/-- The answers to a driver's calls. -/
abbrev Down := Two (fun _ : Empty => Unit) Ask.Reply
/-- The host under a driver. -/
abbrev hostOf (S : Setting) (core : FactorClosed δ) := host (R₀ := fun _ : Empty => Unit) S (fun y => call y) core
/-- A step that is passed down. -/
def down (x : Ask) : Driver x.Reply := call (R := Down) (Sum.inr x)
/-- A program with no calls, run by a driver. -/
def lift (p : Plain α) : Driver α := p.via fun y => y.elim

/-- On the image of `ι`, the core `core` answers steps as `inner` does. -/
structure Embeds (ι : ε → δ) (inner : FactorClosed ε) (core : FactorClosed δ) : Prop where
  spoil : ∀ h, core.spoil (ι h) = inner.spoil h
  top : ∀ h m, core.top (ι h) m = (fun r => (r.1, ι r.2)) <$> inner.top h m
  low : ∀ h lie, core.low (ι h) lie = inner.low h lie
  nonce : ∀ h c lie, core.nonce (ι h) c lie = inner.nonce h c lie
  window : ∀ h c named, core.window (ι h) c named = inner.window h c named
  release : ∀ h, core.release (ι h) = inner.release h
/-- Attempt `k` is made by `inner` and the others by `core`. No attempt reads the data of the attempt that it carries. -/
def plant (k : ℕ) (ι : ε → δ) (inner : FactorClosed ε) (core : FactorClosed δ) : FactorClosed δ :=
  { core with make := fun j _ => if j = k then ι <$> inner.make 0 none else core.make j none }
/-- The answers of the outer driver: a step on the gap goes down, and `core` answers the others. -/
def relay (k : ℕ) (core : FactorClosed δ) : Core (Empty ⊕ Ask) Down (Option δ) where
  make j _ := if j = k then (fun _ => none) <$> down (.attempt none) else some <$> lift (core.make j none)
  spoil h := h.elim ((·.getD 0) <$> down (.spoil 0)) fun h => lift (core.spoil h)
  top h m := h.elim ((fun r => (r.getD 0, none)) <$> down (.top 0 m)) fun h =>
    (fun r => (r.1, some r.2)) <$> lift (core.top h m)
  low h lie := h.elim ((·.getD none) <$> down (.low 0 lie)) fun h => lift (core.low h lie)
  nonce h c lie := h.elim ((·.getD none) <$> down (.nonce 0 lie)) fun h => lift (core.nonce h c lie)
  window h c named := h.elim ((·.getD (0, none)) <$> down (.window 0 named)) fun h => lift (core.window h c named)
  release h := h.bind core.release
/-- The release of the attempt at the gap. -/
def releaseDown (a : ℕ) (m : Bytes) (st : State (Option δ)) : Driver (Option (Option Sig) × State (Option δ)) :=
  (fun r : Option (Option Sig) =>
    (some (r.getD none), st.put a ⟨none, .closed, m⟩ ((r.getD none).elim [] fun σ => [(m, some σ)]))) <$> down (.release 0)
/-- The host of the outer driver. -/
def outer (S : Setting) (k : ℕ) (core : FactorClosed δ) :
    (x : Empty ⊕ Ask) → State (Option δ) → Driver (Down x × State (Option δ))
  | .inr (.release a), st =>
    match st.attempts[a]? with
    | some ⟨none, .opened true, m⟩ => releaseDown a m st
    | _ => host (R₀ := fun _ : Empty => Unit) S (fun y => y.elim) (relay k core) (.inr (.release a)) st
  | x, st => host S (fun y => y.elim) (relay k core) x st
/-- The outer driver. -/
def factor (S : Setting) (k : ℕ) (core : FactorClosed δ) (P : Driver α) : Driver (α × State (Option δ)) :=
  P.serve (outer S k core) ⟨[], []⟩

theorem serve_lift {σ : Type} (h : (x : Empty ⊕ Ask) → σ → Plain (Down x × σ)) (p : Plain α) (s : σ) :
    (lift p).serve h s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b)
  | ask x k _ => exact x.elim
theorem serve_down {σ : Type} (h : (x : Empty ⊕ Ask) → σ → Plain (Down x × σ)) (x : Ask) (s : σ) :
    (down x).serve h s = h (.inr x) s := serve_call h (.inr x) s

variable {S : Setting} {k : ℕ} {ι : ε → δ} {d : ε} {inner : FactorClosed ε} {core : FactorClosed δ} {so : State (Option δ)} {si : State ε}

section Inner
variable (h : ε) (m : Bytes) (l : Log)
theorem down_attempt : (down (.attempt none)).serve (hostOf S inner) ⟨[], l⟩ =
    inner.make 0 none >>= fun h => pure (some (), ⟨[⟨h, .ready, []⟩], l⟩) := serve_down ..
theorem down_spoil : (down (.spoil 0)).serve (hostOf S inner) ⟨[⟨h, .ready, m⟩], l⟩ =
    inner.spoil h >>= fun y => pure (some y, ⟨[⟨h, .closed, m⟩], [] ++ l⟩) := serve_down ..
theorem down_top (msg : Bytes) : (down (.top 0 msg)).serve (hostOf S inner) ⟨[⟨h, .ready, m⟩], l⟩ =
    inner.top h msg >>= fun r => pure (some r.1, ⟨[⟨r.2, .topped, msg⟩], [(msg, none)] ++ l⟩) := serve_down ..
theorem down_low (lie) : (down (.low 0 lie)).serve (hostOf S inner) ⟨[⟨h, .topped, m⟩], l⟩ =
    inner.low h lie >>= fun o => pure (some o, ⟨[⟨h, .low o.isNone, m⟩], [] ++ l⟩) := serve_down ..
theorem down_nonce (c lie) : (down (.nonce 0 lie)).serve (hostOf S inner) ⟨[⟨h, .low c, m⟩], l⟩ =
    inner.nonce h c lie >>= fun o => pure (some o, ⟨[⟨h, .nonce c o.isNone, m⟩], [] ++ l⟩) := serve_down ..
theorem down_window (c) (named : Vec 6 ℤ) (hn : ∀ k, 0 ≤ named k ∧ named k ≤ S.f * 1023) :
    (down (.window 0 named)).serve (hostOf S inner) ⟨[⟨h, .nonce true c, m⟩], l⟩ =
    inner.window h c named >>= fun o => pure (some o, ⟨[⟨h, .opened c, m⟩], [] ++ l⟩) :=
  (serve_down ..).trans (by simp only [host, List.getElem?_cons_zero, if_pos hn]; rfl)
theorem down_release : (down (.release 0)).serve (hostOf S inner) ⟨[⟨h, .opened true, m⟩], l⟩ =
    pure (some (inner.release h), ⟨[⟨h, .closed, m⟩], ((inner.release h).elim [] fun σ => [(m, some σ)]) ++ l⟩) :=
  serve_down ..
end Inner

/-- A new attempt. -/
theorem make_matches (T : Tied k so si) (j j' : ℕ) (hj : j = so.attempts.length) (hj' : j' = j) (o : Option (Option δ))
    (o' : Option δ) :
    Matches ι d k
      (((relay k core).make j o >>= fun h =>
        (pure (some (), ⟨so.attempts ++ [⟨h, .ready, []⟩], so.log⟩) : Driver (Option Unit × State (Option δ)))).serve
        (hostOf S inner) si)
      ((plant k ι inner core).make j' o' >>= fun h =>
        pure (some (), ⟨(glue ι d so si).attempts ++ [⟨h, .ready, []⟩], so.log⟩)) := by
  subst hj'
  by_cases hk : j' = k
  · obtain ⟨l, lg⟩ := si
    obtain rfl : l = [] := T.before (by omega)
    simp only [relay, plant, if_pos hk, serve_seq, serve_pure, bind_map_left]
    erw [down_attempt, bind_assoc]
    refine .after _ fun h => .pure (T.append_here (by omega) h) ?_
    rw [glue_append, glue_before ι d T (by omega)]; rfl
  · simp only [relay, plant, if_neg hk, serve_seq, serve_lift, serve_pure, bind_map_left]
    exact .after _ fun h => .pure (T.append_other (by omega) h) (glue_append ..)

/-- Each step of the outer host, served by the inner host, is the step of the host of the whole run. -/
theorem outer_matches (E : Embeds ι inner core) (x : Empty ⊕ Ask) (T : Tied k so si) :
    Matches ι d k ((outer S k core x so).serve (hostOf S inner) si) (hostOf S (plant k ι inner core) x (glue ι d so si)) := by
  have stay : ∀ {β : Type}, Matches ι d k (β := Option β) (pure ((none, so), si)) (pure (none, glue ι d so si)) :=
    .pure T rfl
  rcases x with y | (⟨_ | a⟩ | a | ⟨a, msg⟩ | ⟨a, lie⟩ | ⟨a, lie⟩ | ⟨a, named⟩ | a)
  · exact y.elim
  · exact make_matches T _ _ rfl (glue_length ..) none none
  all_goals
    simp only [outer, host, glue_get]
    rcases e : so.attempts[a]? with _ | ⟨h, st, m⟩
    · exact stay
  · simp only [Option.map_some]
    split
    · have := make_matches (S := S) (ι := ι) (d := d) (inner := inner) (core := core) (T.close e) so.attempts.length _
        (by simp [State.put]) (glue_length ι d (so := so) (si := si)) (some h) (some (h.getD (fill ι d si)))
      rw [glue_put] at this
      exact this
    · exact stay
  · cases st <;> try exact stay
    cases h with
    | none =>
      obtain ⟨rfl, h, l, rfl⟩ := T.gap e (by simp)
      simp only [relay, plant, Option.map_some, Option.elim_none, Option.getD_none, fill_one, E.spoil, serve_seq,
        serve_pure, bind_map_left]
      erw [down_spoil, bind_assoc]
      exact .after _ fun y => .pure (T.put_here e h) (glue_put_here ι d T)
    | some h =>
      simp only [relay, plant, Option.map_some, Option.elim_some, Option.getD_some, serve_seq, serve_lift, serve_pure,
        bind_map_left]
      exact .after _ fun y => .pure (T.put_other (T.ne e) h) (glue_put ..)
  · cases st <;> try exact stay
    cases h with
    | none =>
      obtain ⟨rfl, h, l, rfl⟩ := T.gap e (by simp)
      simp only [relay, plant, Option.map_some, Option.elim_none, Option.getD_none, fill_one, E.top, serve_seq,
        serve_pure, bind_map_left]
      erw [down_top, bind_assoc]
      exact .after _ fun y => .pure (T.put_here e y.2) (glue_put_here ι d T)
    | some h =>
      simp only [relay, plant, Option.map_some, Option.elim_some, Option.getD_some, serve_seq, serve_lift, serve_pure,
        bind_map_left]
      exact .after _ fun y => .pure (T.put_other (T.ne e) y.2) (glue_put ..)
  · cases st <;> try exact stay
    cases h with
    | none =>
      obtain ⟨rfl, h, l, rfl⟩ := T.gap e (by simp)
      simp only [relay, plant, Option.map_some, Option.elim_none, Option.getD_none, fill_one, E.low, serve_seq,
        serve_pure, bind_map_left]
      erw [down_low, bind_assoc]
      exact .after _ fun y => .pure (T.put_here e h) (glue_put_here ι d T)
    | some h =>
      simp only [relay, plant, Option.map_some, Option.elim_some, Option.getD_some, serve_seq, serve_lift, serve_pure,
        bind_map_left]
      exact .after _ fun y => .pure (T.put_other (T.ne e) h) (glue_put ..)
  · cases st <;> try exact stay
    cases h with
    | none =>
      obtain ⟨rfl, h, l, rfl⟩ := T.gap e (by simp)
      simp only [relay, plant, Option.map_some, Option.elim_none, Option.getD_none, fill_one, E.nonce, serve_seq,
        serve_pure, bind_map_left]
      erw [down_nonce, bind_assoc]
      exact .after _ fun y => .pure (T.put_here e h) (glue_put_here ι d T)
    | some h =>
      simp only [relay, plant, Option.map_some, Option.elim_some, Option.getD_some, serve_seq, serve_lift, serve_pure,
        bind_map_left]
      exact .after _ fun y => .pure (T.put_other (T.ne e) h) (glue_put ..)
  · rcases st with _ | _ | _ | ⟨_ | _, c⟩ | _ | _
    iterate 4 exact stay
    rotate_left
    iterate 2 exact stay
    simp only [Option.map_some]
    split
    · rename_i hn
      cases h with
      | none =>
        obtain ⟨rfl, h, l, rfl⟩ := T.gap e (by simp)
        simp only [relay, plant, Option.elim_none, Option.getD_none, fill_one, E.window, serve_seq, serve_pure,
          bind_map_left]
        erw [down_window _ _ _ _ _ hn, bind_assoc]
        exact .after _ fun y => .pure (T.put_here e h) (glue_put_here ι d T)
      | some h =>
        simp only [relay, plant, Option.elim_some, Option.getD_some, serve_seq, serve_lift, serve_pure, bind_map_left]
        exact .after _ fun y => .pure (T.put_other (T.ne e) h) (glue_put ..)
    · exact stay
  · cases h with
    | none =>
      rcases st with _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> try exact stay
      obtain ⟨rfl, h, l, rfl⟩ := T.gap e (by simp)
      simp only [releaseDown, plant, Option.map_some, Option.getD_none, fill_one, E.release, serve_map]
      erw [down_release]
      exact .pure (T.put_here e h) (glue_put_here ι d T)
    | some h =>
      rcases st with _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> try exact stay
      exact .pure (T.put_other (T.ne e) h) (glue_put ..)

theorem serve_matches (E : Embeds ι inner core) (P : Driver α) (T : Tied k so si) :
    Matches ι d k ((P.serve (outer S k core) so).serve (hostOf S inner) si)
      (P.serve (hostOf S (plant k ι inner core)) (glue ι d so si)) := by
  induction P using Prog.induction_do generalizing so si with
  | hp a => exact .pure T rfl
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left]
    exact .after _ fun b => ih b T
  | hc x f ih =>
    simp only [serve_seq, serve_call]
    exact (outer_matches E x T).bind fun c so si T => ih c T

/-- **The factoring.** The whole run is the glued run of the outer driver under the inner core. -/
theorem run_factor (E : Embeds ι inner core) (d : ε) (P : Driver α) :
    run S (plant k ι inner core) P = (run S inner (factor S k core P)).map fun r => (r.1.1, glue ι d r.1.2 r.2) := by
  rw [run, run, ← LowerBounds.Exact.law_map]
  exact congrArg LowerBounds.Exact.law (serve_matches (d := d) E P tied_nil).1.symm
/-- The two states are tied at the end of that run. -/
theorem run_tied (E : Embeds ι inner core) (d : ε) (P : Driver α) :
    ∀ r ∈ (run S inner (factor S k core P)).support, Tied k r.1.2 r.2 :=
  leaves_support (serve_matches (d := d) E P tied_nil).2
/-- The mean of a test on the whole run is the mean of a test on the outer driver's result. -/
theorem value_factor (E : Embeds ι inner core) (d : ε) (P : Driver α) (g : α → Log → ℝ≥0∞) :
    value S (plant k ι inner core) P g = value S inner (factor S k core P) fun r _ => g r.1 r.2.log := by
  rw [value, run_factor E d, mean_map]; rfl
end ExactSeeds.Proof
