import MoulinHelped.Adaptive.Counted.Witness.WholeLate
/-! # Rounds of four stay within the bounds -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open Front
open MoulinHelped.Adaptive.Witness (leaves_bind leaves_map leaves_any leaves_mono rounds)
variable {G : Setup} {N B : ℕ} {s : State G} {l : List (Transcript G × Table G)} {x : Vals} [Bad]

/-- Tidy moves wrote the transcripts that have streams for pads. -/
abbrev Linked (l : List (Transcript G × Table G)) : Prop := ∀ y ∈ l, Told y.1
/-- The reply is one short sum, the bounds hold, and there are at most n runs. -/
abbrev Sums (N B n : ℕ) (y : Response G) (s : State G) (l : List (Transcript G × Table G)) : Prop := Summed y ∧ Late N B s ∧ s.runs.length ≤ n ∧ Linked l
omit [Bad] in
theorem Asks.more {x : Ask} (h : Asks 0 B x) : Asks N B x := by cases x <;> first | exact h | exact absurd h.2.1 (Nat.not_lt_zero _)
theorem fast_pad {a : OnlineRun G} {f} (ha : Told a.transcript) (hf : ∀ o, Short (f.body o).sum) (hv : ∀ v, Short (f.shown v)) (hx : Short x)
    (u : Late N B s) (hl : Linked l) :
    Leaves (fun r => Short r.1.1 ∧ Late N B r.1.2 ∧ r.1.2.runs = s.runs ∧ Linked r.2) ((rounds.hooks realHooks).pad a f x s l) := by
  refine leaves_bind (P := fun y => Linked y.2) (fun y h => ?_) ?_
  · dsimp only
    split_ifs
    exacts [⟨hv _, { u with marks := fun z m => (List.mem_cons.1 m).elim (· ▸ ⟨ha, ((hf _).add (short_padOver _ _ _ _)).add hx⟩) (u.marks z) }, rfl, h⟩,
      ⟨past_zero, u, rfl, h⟩]
  · cases l.lookup a.transcript
    exacts [leaves_map (fun _ _ z m => (List.mem_append.1 m).elim (hl z) fun e => List.mem_singleton.1 e ▸ ha) (leaves_any _), hl]
theorem fast_settle (c : ℕ) (hx : Short x) (p : PostCommit G Unit) (hp : Fast B p fun _ => True) (u : Late N B s) (hl : Linked l) :
    Leaves (fun r => Sums N B s.runs.length r.1.1 r.1.2 r.2) (State.fastSettle (rounds.hooks realHooks) c x p s l) := by
  induction p generalizing s with
  | done | fail => exact ⟨.inl rfl, u, le_rfl, hl⟩
  | ask y k ih =>
    simp only [State.fastSettle]
    cases s.runs[c]? with
    | none => exact ⟨.inl rfl, u, le_rfl, hl⟩
    | some a =>
      exact leaves_bind (P := fun r : (_ × State G) × _ => (Served y r.1.1 ∧ Late N B r.1.2 ∧ r.1.2.runs = s.runs) ∧ r.2 = l)
        (fun ⟨r, _⟩ ⟨h, e⟩ => by subst e; exact h.2.2 ▸ ih _ (hp.2 _ h.1) h.2.1) (leaves_map (fun _ h => ⟨h, rfl⟩) (late_serve hp.1.more u))
  | send f k =>
    simp only [State.fastSettle]
    cases ha : s.runs[c]? with
    | none => exact ⟨.inl rfl, u, le_rfl, hl⟩
    | some a =>
      have v := u.runs a (List.mem_of_getElem? ha)
      refine leaves_bind (fun r h => ?_) (fast_pad v.past hp.1 hp.2.1 hx u hl)
      exact ⟨.inr ⟨_, h.1, rfl⟩, { h.2.1.set c (a := { a with log := (f, { sum := r.1.1 }) :: a.log }) { v with step := fun _ e => Option.some.inj e ▸ hp.2.2.1 } with
          waits := fun y m => (List.mem_cons.1 m).elim (· ▸ hp.2.2.2) (h.2.1.waits y) }, (List.length_set.trans (congrArg _ h.2.2.1)).le, h.2.2.2⟩
theorem fast_open (c) {ts : List ℕ} {m : Bytes} (h : ts.length ≤ 32 ∧ ∀ τ ∈ ts, τ < 32) (hm : (code m).size ≤ B) (hx : Short x) (u : Late N B s)
    (hl : Linked l) : Leaves (fun r => Sums N B (s.runs.length + 1) r.1.1.1 r.1.2 r.2) (State.openFour (rounds.hooks realHooks) c ts m x s l) := by
  simp only [State.openFour]
  cases ha : s.runs[c]? with
  | none => exact ⟨.inl rfl, u, Nat.le_succ _, hl⟩
  | some a =>
    have v := u.runs a (List.mem_of_getElem? ha)
    dsimp only
    rcases a.result with _ | _ | pool <;> try exact ⟨.inl rfl, u, Nat.le_succ _, hl⟩
    dsimp only
    split_ifs
    · refine leaves_bind (fun _ h => ?_) (fast_settle _ hx _ (fast_signing _ (signers_le v.participants) _ h.1 h.2 hm) ((u.set c (by exact { v with })).add
        ⟨v.participants, v.tries, fun y e => (List.mem_cons.1 e).elim (· ▸ written_request m h _) (v.past y), v.own, nofun, nofun⟩) hl)
      exact ⟨h.1, h.2.1, by simpa using h.2.2.1, h.2.2.2⟩
    · exact ⟨.inl rfl, u, Nat.le_succ _, hl⟩
omit [Bad] in
theorem Late.waiting (u : Late N B s) {c k} (h : s.fast.waits.lookup c = some k) (r l) : Fast B (k r l) fun _ => True := by
  obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 h
  exact u.waits (c, k) (by simp [e]) r l
theorem fast_next (c) {r : Broadcast G} (hr : Written r) (hx : Short x) (u : Late N B s) (hl : Linked l) :
    Leaves (fun y => Sums N B s.runs.length y.1.1 y.1.2 y.2) (State.answer (rounds.hooks realHooks) (.fastNext c r x) s l) := by
  simp only [State.answer]
  rcases ha : s.runs[c]? with _ | a <;> rcases hk : s.fast.waits.lookup c with _ | k <;> try exact ⟨.inl rfl, u, le_rfl, hl⟩
  have v := u.runs a (List.mem_of_getElem? ha)
  refine leaves_mono (fun _ h => ?_) (fast_settle c hx _ (u.waiting hk r 0)
    { u.set c (a := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }) { v with past := fun y m => (List.mem_cons.1 m).elim (· ▸ hr) (v.past y) } with
      waits := fun y m => u.waits y (List.mem_of_mem_filter m) } hl)
  exact ⟨h.1, h.2.1, by simpa using h.2.2.1, h.2.2.2⟩
theorem fast_peek (c) (r : Broadcast G) (u : Late N B s) : Leaves (fun y => Stepped y.1 ∧ y.2 = s) (State.answer realHooks (.peek c r) s) := by
  have go (a : OnlineRun G) (p : PostCommit G Unit) (hp : Fast B p fun _ => True) : Leaves Stepped (State.peek realHooks a s p) := by
    induction p with
    | done | fail => trivial
    | send => exact hp.2.2.1
    | ask y k ih => exact leaves_bind (fun _ h => ih _ (hp.2 _ h.1)) (late_serve hp.1.more u)
  simp only [State.answer]
  split
  · rename_i a k e
    exact leaves_map (fun _ h => ⟨h, rfl⟩) (go a _ (u.waiting (Prod.mk.inj e).2 r 0))
  · exact ⟨trivial, rfl⟩
end MoulinHelped.Adaptive.Counted.Witness
