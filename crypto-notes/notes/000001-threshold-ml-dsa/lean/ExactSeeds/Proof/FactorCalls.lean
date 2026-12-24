import ExactSeeds.Proof.Factor
/-! # Counts of attempts, and cores that answer alike

The outer driver starts one attempt at most. A driver that starts `N` attempts leaves at most `N` records. A core may be
read inside a larger type of hidden data. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common Online
open LowerBounds.Exact (Plain)
open scoped ENNReal
variable {δ ε α β : Type}

/-- The mark on requests for a new attempt. -/
abbrev isNew {Q₀ : Type} : Q₀ ⊕ Ask → Bool := Sum.elim (fun _ => false) Ask.isAttempt

theorem lift_calls (o : Empty ⊕ Ask → Bool) (p : Plain α) : (lift p).Calls o 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k _ => exact x.elim
theorem down_calls (x : Ask) (h : x.isAttempt = false) : (down x).Calls isNew 0 :=
  Prog.Calls.call_zero (R := Down) (x := .inr x) h 0

section Host
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (S : Setting) (up : (y : Q₀) → Prog Q R (R₀ y)) (core : Core Q R δ)
/-- A step adds a record only if it asks for a new attempt. -/
theorem host_length (x : Q₀ ⊕ Ask) (st : State δ) :
    Leaves (fun r => r.2.attempts.length ≤ st.attempts.length + (isNew x).toNat) (host S up core x st) := by
  have stay : ∀ {β : Type} (b : β) (n : ℕ), Leaves (fun r : β × State δ => r.2.attempts.length ≤ st.attempts.length + n)
      (pure (b, st) : Prog Q R _) := fun _ _ => Nat.le_add_right _ _
  have put : ∀ a r more n, (st.put a r more).attempts.length ≤ st.attempts.length + n := fun _ _ _ _ => by simp [State.put]
  rcases x with y | (⟨_ | a⟩ | a | ⟨a, msg⟩ | ⟨a, lie⟩ | ⟨a, lie⟩ | ⟨a, named⟩ | a)
  · exact leaves_map_all _ fun _ => Nat.le_add_right _ _
  · exact leaves_seq _ fun _ => leaves_pure (by simp [Ask.isAttempt])
  case inr.window =>
    by_cases hn : ∀ k, 0 ≤ named k ∧ named k ≤ S.f * 1023
    · simp only [host, if_pos hn]; split
      exacts [leaves_seq _ fun _ => leaves_pure (put ..), stay _ _]
    · simp only [host, if_neg hn]; split <;> exact stay _ _
  all_goals simp only [host]; split
  · split
    · exact leaves_seq _ fun _ => leaves_pure (by simp [Ask.isAttempt])
    · exact stay _ _
  · exact stay _ _
  iterate 4 (exact leaves_seq _ fun _ => leaves_pure (put ..); exact stay _ _)
  · exact leaves_pure (put ..)
  · exact stay _ _
/-- A program that starts at most `N` attempts leaves at most `N` records. -/
theorem serve_length {P : Prog (Q₀ ⊕ Ask) (Two R₀ Ask.Reply) α} {N : ℕ} (hP : P.Calls isNew N) :
    Leaves (fun r => r.2.attempts.length ≤ N) (P.serve (host S up core) ⟨[], []⟩) := by
  refine factor_leaves_mono (serve_leaves_calls (Inv := fun m st => st.attempts.length + m ≤ N)
    (fun x st m hm h => factor_leaves_mono (host_length S up core x st) fun r hr => by omega) hP (by simp)) ?_
  rintro r ⟨m, h⟩; omega
/-- Two cores that differ only in how they make attempts from index `N` on give one run to a program that starts at most
`N` attempts. -/
theorem serve_make_congr (make : ℕ → Option δ → Prog Q R δ) {N : ℕ} (e : ∀ j < N, make j = core.make j)
    {P : Prog (Q₀ ⊕ Ask) (Two R₀ Ask.Reply) α} (hP : P.Calls isNew N) :
    P.serve (host S up core) ⟨[], []⟩ = P.serve (host S up { core with make := make }) ⟨[], []⟩ := by
  refine serve_congr_calls (Inv := fun m st => st.attempts.length + m ≤ N) (fun x st m hm h => ?_)
    (fun x st m hm h => factor_leaves_mono (host_length S up core x st) fun r hr => by omega) hP (by simp)
  rcases x with y | (⟨_ | a⟩ | a | ⟨a, msg⟩ | ⟨a, lie⟩ | ⟨a, lie⟩ | ⟨a, named⟩ | a)
  any_goals rfl
  all_goals
    have : st.attempts.length < N := by simp only [Sum.elim_inr, Ask.isAttempt, Bool.toNat_true] at hm; omega
    simp only [host, e _ this]
end Host

variable {S : Setting} {k : ℕ} {ι : ε → δ} {inner : FactorClosed ε} {core : FactorClosed δ}

/-- One request goes down while the gap is still to come. -/
def toCome (k : ℕ) (st : State (Option δ)) : ℕ := if st.attempts.length ≤ k then 1 else 0

theorem outer_pays (x : Empty ⊕ Ask) (st : State (Option δ)) :
    Pays isNew (fun r => toCome k r.2) (outer S k core x st) (toCome k st) := by
  have stay : ∀ {β : Type} (b : β), Pays isNew (fun r : β × State (Option δ) => toCome k r.2)
      (pure (b, st) : Driver _) (toCome k st) := fun _ => .pure le_rfl
  have put : ∀ a r more, toCome k (st.put a r more) ≤ toCome k st := fun _ _ _ => by simp [toCome, State.put]
  have step : ∀ {β γ : Type} {p : Driver β} {f : β → γ × State (Option δ)}, p.Calls isNew 0 →
      (∀ b, toCome k (f b).2 ≤ toCome k st) →
      Pays isNew (fun r => toCome k r.2) (p >>= fun b => pure (f b)) (toCome k st) :=
    fun hp hf => .after hp (fun b => .pure (hf b)) (by simp)
  have make : ∀ (o : Option (Option δ)) (l : List (Rec (Option δ))), l.length = st.attempts.length →
      Pays isNew (fun r : Option Unit × State (Option δ) => toCome k r.2) ((relay k core).make st.attempts.length o >>=
        fun h => pure (some (), ⟨l ++ [⟨h, .ready, []⟩], st.log⟩)) (toCome k st) := fun o l hl => by
    simp only [relay]
    split
    · refine .after (a := 1) (b := 0) (Prog.Calls.call_one _).map (fun h => .pure ?_) ?_
      · simp only [toCome, List.length_append, List.length_singleton]; rw [if_neg (by omega)]
      · simp only [toCome]; rw [if_pos (by omega)]
    · refine step (lift_calls _ _).map fun h => ?_
      simp only [toCome, List.length_append, List.length_singleton]
      split <;> split <;> omega
  rcases x with y | (⟨_ | a⟩ | a | ⟨a, msg⟩ | ⟨a, lie⟩ | ⟨a, lie⟩ | ⟨a, named⟩ | a)
  · exact y.elim
  · exact make none _ rfl
  case inr.window =>
    by_cases hn : ∀ k, 0 ≤ named k ∧ named k ≤ S.f * 1023
    · simp only [outer, host, if_pos hn]; split
      · rename_i h _ _ _; cases h
        exacts [step (down_calls _ rfl).map fun _ => put .., step (lift_calls _ _) fun _ => put ..]
      · exact stay _
    · simp only [outer, host, if_neg hn]; split <;> exact stay _
  all_goals simp only [outer, host]; split
  · split
    · exact make _ _ List.length_set
    · exact stay _
  · exact stay _
  · rename_i h _ _; cases h
    exacts [step (down_calls _ rfl).map fun _ => put .., step (lift_calls _ _) fun _ => put ..]
  · exact stay _
  · rename_i h _ _; cases h
    exacts [step (down_calls _ rfl).map fun _ => put .., step (lift_calls _ _).map fun _ => put ..]
  · exact stay _
  · rename_i h _ _; cases h
    exacts [step (down_calls _ rfl).map fun _ => put .., step (lift_calls _ _) fun _ => put ..]
  · exact stay _
  · rename_i h _ _ _; cases h
    exacts [step (down_calls _ rfl).map fun _ => put .., step (lift_calls _ _) fun _ => put ..]
  · exact stay _
  · exact step (down_calls _ rfl) fun _ => put ..
  · split
    · exact .pure (put ..)
    · exact stay _

/-- The outer driver starts one attempt at most. -/
theorem factor_starts (P : Driver α) : (factor S k core P).Starts 1 := by
  have := serve_pays (o := fun _ => false) (k := 0) (φ := toCome k) (h := outer S k core)
    (fun x s => by simpa using outer_pays x s) (Prog.Calls.none P 0) ⟨[], []⟩
  exact this.mono (by simp [toCome])

/-- The state with its hidden data read through `ι`. -/
def through (ι : ε → δ) (st : State ε) : State δ := ⟨st.attempts.map fun r => ⟨ι r.hidden, r.stage, r.msg⟩, st.log⟩
theorem through_put (st : State ε) (a h sg m more) :
    through ι (st.put a ⟨h, sg, m⟩ more) = (through ι st).put a ⟨ι h, sg, m⟩ more := by
  simp only [through, State.put, List.map_set]

theorem host_through (E : Embeds ι inner core) (hm : ∀ j o, core.make j (o.map ι) = ι <$> inner.make j o)
    (x : Empty ⊕ Ask) (st : State ε) :
    (fun r => (r.1, through ι r.2)) <$> hostOf S inner x st = hostOf S core x (through ι st) := by
  have get : ∀ a : ℕ, (through ι st).attempts[a]? = st.attempts[a]?.map fun r => ⟨ι r.hidden, r.stage, r.msg⟩ :=
    fun _ => List.getElem?_map
  have len : (through ι st).attempts.length = st.attempts.length := List.length_map _
  rcases x with y | (⟨_ | a⟩ | a | ⟨a, msg⟩ | ⟨a, lie⟩ | ⟨a, lie⟩ | ⟨a, named⟩ | a)
  · exact y.elim
  · have := hm st.attempts.length none
    simp only [Option.map_none] at this
    simp only [host, len, this, map_bind, map_pure, bind_map_left]
    simp [through]
  all_goals
    simp only [host, get]
    rcases st.attempts[a]? with _ | ⟨h, sg, m⟩
    · rfl
  · simp only [Option.map_some, len]
    split
    · have := hm st.attempts.length (some h)
      simp only [Option.map_some] at this
      simp only [this, map_bind, map_pure, bind_map_left]
      simp [through, List.map_set]
    · rfl
  · cases sg <;> try rfl
    simp only [Option.map_some, E.spoil, map_bind, map_pure, through_put]
  · cases sg <;> try rfl
    simp only [Option.map_some, E.top, map_bind, map_pure, through_put, bind_map_left]
  · cases sg <;> try rfl
    simp only [Option.map_some, E.low, map_bind, map_pure, through_put]
  · cases sg <;> try rfl
    simp only [Option.map_some, E.nonce, map_bind, map_pure, through_put]
  · rcases sg with _ | _ | _ | ⟨_ | _, c⟩ | _ | _
    iterate 4 rfl
    rotate_left
    iterate 2 rfl
    simp only [Option.map_some]
    split
    · simp only [E.window, map_bind, map_pure, through_put]
    · rfl
  · rcases sg with _ | _ | _ | _ | ⟨_ | _⟩ | _ <;> try rfl
    simp only [Option.map_some, E.release, map_pure, through_put]

/-- A core that makes and answers all attempts as `inner` does gives the same mean to each test. -/
theorem value_through (E : Embeds ι inner core) (hm : ∀ j o, core.make j (o.map ι) = ι <$> inner.make j o) (P : Driver α)
    (g : α → Log → ℝ≥0∞) : value S core P g = value S inner P g := by
  have := serve_abs (through ι) (host_through (S := S) E hm) P ⟨[], []⟩
  rw [value, value, run, run]
  erw [← this, LowerBounds.Exact.law_map, mean_map]; rfl
end ExactSeeds.Proof
