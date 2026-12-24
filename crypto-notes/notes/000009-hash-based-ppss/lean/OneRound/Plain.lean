import OneRound.Collision

/-! The full game with a fixed oracle: steps as functions, and invariants that hold for every protocol. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Scheme.Game

variable {X X' : Type} {Y : X → Type} {Y' : X' → Type} {Server W K : Type} {T : ℕ} {P : Scheme Y Server T W K}
  {G : P.Game}

variable (G) in
/-- `Parties` with the oracle fixed. -/
@[ext (iff := false)] structure Plain where
  ask : Oracle Y
  serve : Server → ℕ ⊕ G.C → P.State → P.Session → P.Req → Option P.Rep × P.State × P.Session
  next : G.C → G.I → P.Client → (Server → Option P.Rep) → P.Client × (Server → Option P.Req) × Option (Option K)
  key : K
  hide : K → K

def Parties.plain (H : G.Parties Y') (O : Oracle Y') : G.Plain :=
  ⟨fun x => (H.ask x).run O, fun k n a b r => (H.serve k n a b r).run O, fun c m a r => (H.next c m a r).run O,
    H.key, H.hide⟩

noncomputable def Run.served (s : G.Run) (k : Server) (n : ℕ ⊕ G.C) (r : P.State × P.Session) : G.Run :=
  { s with state := Function.update s.state k r.1
           session := Function.update s.session k (Function.update (s.session k) n r.2) }

/-- The replies that the client `c` reads. -/
noncomputable def Run.replies (s : G.Run) (c : G.C) (k : Server) : Option P.Rep :=
  if s.sent c k = none then none else (s.inbox c k).join

def Run.Waits (s : G.Run) (c : G.C) : Prop := ∃ k, s.sent c k ≠ none ∧ s.inbox c k = none

abbrev Run.Tests (s : G.Run) (c : G.C) : Prop :=
  (∃ k req, s.sent c k = some req ∧ P.Last req) ∧ ∀ k, s.sent c k ≠ none → s.inbox c k ≠ some none

noncomputable def Run.moved (s : G.Run) (c : G.C) (key : K) (r : P.Client × (Server → Option P.Req) × Option (Option K)) :
    G.Run :=
  { s with client := Function.update s.client c (some r.1)
           sent := Function.update s.sent c r.2.1
           inbox := Function.update s.inbox c fun _ => none
           tests := if s.Tests c then s.tests + 1 else s.tests
           wrong := s.wrong ∨ ∃ k, r.2.2 = some (some k) ∧ k ≠ key }

variable (G) in
noncomputable def seen (hide : K → K) (r : P.Client × (Server → Option P.Req) × Option (Option K)) :
    (Server → Option (P.Req ⊕ P.Shown)) × Option (Option K) :=
  (fun k => (r.2.1 k).map fun req => if k ∈ G.M then .inl req else .inr (P.shown req), r.2.2.map (Option.map hide))

noncomputable def Plain.step (H : G.Plain) (s : G.Run) : ∀ move : G.Move, move.Seen × G.Run
  | .query x _ => (H.ask x, { s with asked := x :: s.asked })
  | .request k n req =>
    if k ∈ G.M then (none, s) else
      let r := H.serve k (.inl n) (s.state k) (s.session k (.inl n)) req
      (r.1, { s.served k (.inl n) r.2 with requests := (k, req, r.1.isSome) :: s.requests })
  | .start c S => ((), if s.client c = none then { s with client := Function.update s.client c (some (P.start S)) } else s)
  | .deliver c k =>
    match s.sent c k with
    | none => (false, s)
    | some req =>
      if k ∈ G.M ∨ s.inbox c k ≠ none then (false, s) else
        let r := H.serve k (.inr c) (s.state k) (s.session k (.inr c)) req
        (r.1.isSome, (s.served k (.inr c) r.2).keep c k r.1)
  | .reply c k rep => ((), if k ∈ G.M ∧ s.inbox c k = none then s.keep c k (some rep) else s)
  | .refuse c k => ((), s.keep c k none)
  | .advance c m =>
    match s.client c with
    | none => ((fun _ => none, none), s)
    | some now =>
      if s.Waits c then ((fun _ => none, none), s) else
        let r := H.next c m now (s.replies c)
        (G.seen H.hide r, s.moved c H.key r)

theorem Parties.run_step (H : G.Parties Y') (O : Oracle Y') (s : G.Run) (x : G.Move) :
    (H.step s x).run O = (H.plain O).step s x := by
  cases x with
  | request k n req => simp only [step, Plain.step]; split_ifs <;> simp [handle, plain, Run.served]
  | deliver c k =>
    simp only [step, Plain.step]
    cases s.sent c k with
    | none => rfl
    | some req => dsimp only; split_ifs <;> simp [handle, plain, Run.served]
  | advance c m =>
    simp only [step, Plain.step]
    cases s.client c with
    | none => rfl
    | some now =>
      by_cases w : s.Waits c
      · exact (congrArg _ (ite_eq_left w)).trans (ite_eq_left w).symm
      · refine ((congrArg _ (ite_eq_right w)).trans (Alg.run_bind _ _ _)).trans (.trans ?_ (ite_eq_right w).symm)
        rfl
  | query x h => exact Alg.run_bind _ _ _
  | _ => rfl

theorem Parties.run_play (H : G.Parties Y') (O : Oracle Y') (ok : G.Run → Prop) (A : Alg (Move.Seen (G := G)) Bool) (s) :
    (A.play H.step ok s).run O = A.drive (H.plain O).step ok s := by
  simp only [Alg.run_play, run_step]

/-- A point that a move queries is queried by one of the parties. -/
theorem Parties.queried_step (H : G.Parties Y') (O : Oracle Y') (s : G.Run) (x : G.Move) {p : X'}
    (h : p ∈ (H.step s x).queried O) :
    (∃ y, p ∈ (H.ask y).queried O) ∨ (∃ k n a b r, p ∈ (H.serve k n a b r).queried O) ∨
      ∃ c m now, x = .advance c m ∧ s.client c = some now ∧ ¬ s.Waits c ∧ p ∈ (H.next c m now (s.replies c)).queried O := by
  cases x with
  | query x _ => exact .inl ⟨x, by simpa [step, bind, Alg.queried_bind, pure, Alg.queried] using h⟩
  | request k n req =>
    simp only [step] at h
    split_ifs at h
    · simp [pure, Alg.queried] at h
    · exact .inr (.inl ⟨_, _, _, _, _, by simpa [handle, bind, Alg.queried_bind, pure, Alg.queried] using h⟩)
  | deliver c k =>
    simp only [step] at h
    split at h
    · simp [pure, Alg.queried] at h
    · split_ifs at h
      · simp [pure, Alg.queried] at h
      · exact .inr (.inl ⟨_, _, _, _, _, by simpa [handle, bind, Alg.queried_bind, pure, Alg.queried] using h⟩)
  | advance c m =>
    simp only [step] at h
    split at h
    · simp [pure, Alg.queried] at h
    · by_cases w : s.Waits c
      · erw [ite_eq_left w] at h
        simp [pure, Alg.queried] at h
      · erw [ite_eq_right w] at h
        simp only [bind, Alg.queried_bind, pure, Alg.queried, union_empty] at h
        exact .inr (.inr ⟨c, m, _, rfl, ‹_›, w, h⟩)
  | _ => simp [step, pure, Alg.queried] at h

variable (H H' : G.Plain) (s : G.Run) (x : G.Move)

/-- Two sets of parties make the same move if they agree on what the move calls. -/
theorem Plain.step_congr (ask : ∀ y h, x = .query y h → H'.ask y = H.ask y) (serve : H'.serve = H.serve)
    (next : ∀ c m now, x = .advance c m → s.client c = some now → ¬ s.Waits c →
      G.seen H'.hide (H'.next c m now (s.replies c)) = G.seen H.hide (H.next c m now (s.replies c)) ∧
      s.moved c H'.key (H'.next c m now (s.replies c)) = s.moved c H.key (H.next c m now (s.replies c))) :
    H'.step s x = H.step s x := by
  cases x with
  | query y h => simp [step, ask y h rfl]
  | advance c m =>
    simp only [step]
    split
    · rfl
    · split_ifs with w
      · rfl
      · simp [next c m _ rfl ‹_› w]
  | _ => simp only [step, serve]

theorem Plain.asked_step : (H.step s x).2.asked = match x with | .query y _ => y :: s.asked | _ => s.asked := by
  cases x <;> simp only [step] <;> (try split) <;> (try split_ifs) <;> rfl

theorem Plain.requests_step : (H.step s x).2.requests = match x with
    | .request k n req =>
      if k ∈ G.M then s.requests else (k, req, (H.serve k (.inl n) (s.state k) (s.session k (.inl n)) req).1.isSome) :: s.requests
    | _ => s.requests := by
  cases x <;> simp only [step] <;> (try split) <;> (try split_ifs) <;> rfl

theorem Plain.tests_step : (H.step s x).2.tests = match x with
    | .advance c _ => if s.client c ≠ none ∧ ¬ s.Waits c ∧ s.Tests c then s.tests + 1 else s.tests
    | _ => s.tests := by
  cases x with
  | advance c m =>
    simp only [step]
    split
    · simp [*]
    · by_cases w : s.Waits c <;> simp [*, Run.moved]
  | _ => simp only [step] <;> (try split) <;> (try split_ifs) <;> rfl

/-- Whether a move stays within the bounds does not depend on what clients compute. -/
theorem Plain.within_congr {qS qH qU : ℕ} {s' : G.Run} (asked : s'.asked = s.asked) (requests : s'.requests = s.requests)
    (tests : s'.tests = s.tests) (state : s'.state = s.state) (session : s'.session = s.session)
    (client : s'.client = s.client) (waits : ∀ c, s'.Waits c ↔ s.Waits c) (test : ∀ c, s'.Tests c ↔ s.Tests c)
    (serve : ∀ k n, H'.serve k (.inl n) = H.serve k (.inl n)) :
    (H'.step s' x).2.Within qS qH qU ↔ (H.step s x).2.Within qS qH qU := by
  simp only [Run.Within, Run.answers, Run.hashes, asked_step, requests_step, tests_step]
  cases x <;> simp only [*]

theorem Plain.le_step : s.answers ≤ (H.step s x).2.answers ∧ s.hashes ≤ (H.step s x).2.hashes ∧
    s.tests ≤ (H.step s x).2.tests := by
  cases x <;> simp only [step] <;> (try split) <;> (try split_ifs) <;>
    simp [Run.answers, Run.hashes, Run.served, Run.keep, Run.moved, List.countP_cons]
  split_ifs <;> omega

theorem Plain.drive_within {qS qH qU : ℕ} (A : Alg (Move.Seen (G := G)) Bool)
    (h : (A.drive H.step (fun _ => True) s).2.Within qS qH qU) :
    A.drive H.step (·.Within qS qH qU) s = A.drive H.step (fun _ => True) s :=
  Alg.drive_of_ok (fun s x h => have := H.le_step s x; ⟨this.1.trans h.1, this.2.1.trans h.2.1, this.2.2.trans h.2.2⟩) A s h

/-- Replies from honest servers are replies to the requests that were sent. -/
def Plain.From (c : G.C) (sent : Server → Option P.Req) (replies : Server → Option P.Rep) : Prop :=
  ∀ k rep, k ∉ G.M → replies k = some rep → ∃ req a b, sent k = some req ∧ (H.serve k (.inr c) a b req).1 = some rep

def Plain.Sound (Link : G.C → Option P.Client → (Server → Option P.Req) → Prop) (s : G.Run) : Prop :=
  ∀ c, H.From c (s.sent c) (fun k => (s.inbox c k).join) ∧ Link c (s.client c) (s.sent c)

variable {H s} {Link : G.C → Option P.Client → (Server → Option P.Req) → Prop}

theorem Plain.Sound.replies (h : H.Sound Link s) (c : G.C) : H.From c (s.sent c) (s.replies c) := fun k rep hk e =>
  (h c).1 k rep hk (by unfold Run.replies at e; split_ifs at e; exact e)

theorem Plain.Sound.init (none : ∀ c, Link c none fun _ => none) : H.Sound Link (Run.init G) :=
  fun c => ⟨fun _ _ _ e => by simp [Run.init] at e, none c⟩

theorem Plain.Sound.step (start : ∀ c S sent, Link c none sent → Link c (some (P.start S)) sent)
    (next : ∀ c m now sent replies, Link c (some now) sent → H.From c sent replies →
      Link c (some (H.next c m now replies).1) (H.next c m now replies).2.1)
    (h : H.Sound Link s) : H.Sound Link (H.step s x).2 := by
  have keep (s' : G.Run) (c k rep) (h : H.Sound Link s')
      (good : ∀ r, k ∉ G.M → rep = some r → ∃ req a b, s'.sent c k = some req ∧ (H.serve k (.inr c) a b req).1 = some r) :
      H.Sound Link (s'.keep c k rep) := fun c' => ⟨fun k' r hk e => by
    by_cases hc : c' = c
    · subst hc
      by_cases hk' : k' = k
      · subst hk'; exact good r hk (by simpa [Run.keep] using e)
      · exact (h c').1 k' r hk (by simpa [Run.keep, hk'] using e)
    · exact (h c').1 k' r hk (by simpa [Run.keep, hc] using e), (h c').2⟩
  cases x with
  | query => exact h
  | request => simp only [Plain.step]; split_ifs <;> exact h
  | start c S =>
    simp only [Plain.step]
    split_ifs with e
    · refine fun c' => ⟨(h c').1, ?_⟩
      by_cases hc : c' = c
      · subst hc; simpa using start _ S _ (e ▸ (h c').2)
      · simpa [hc] using (h c').2
    · exact h
  | deliver c k =>
    simp only [Plain.step]
    split
    · exact h
    · split_ifs
      · exact h
      · exact keep _ _ _ _ h fun r _ e => ⟨_, _, _, ‹_›, e⟩
  | reply c k rep =>
    simp only [Plain.step]
    split_ifs with e
    exacts [keep _ _ _ _ h fun r hk => (hk e.1).elim, h]
  | refuse c k => exact keep _ _ _ _ h fun r _ e => nomatch e
  | advance c m =>
    simp only [Plain.step]
    split
    · exact h
    · rename_i now e
      split_ifs
      · exact h
      · intro c'
        by_cases hc : c' = c
        · subst hc
          exact ⟨fun _ _ _ e => by simp [Run.moved] at e,
            by simpa [Run.moved] using next _ m now _ _ (e ▸ (h c').2) (h.replies c')⟩
        · simpa [Run.moved, hc] using h c'

/-- The honest parties of the game, for an oracle and a draw. -/
noncomputable def honest (O : Oracle Y) (real : Bool) (d : G.Draw) : G.Plain :=
  let set := (P.setup (G.word d.1) d.2.2.1).run O
  { ask := O, key := set.1, hide k := if real then k else d.2.1
    serve k _ a b r := (P.serve k (set.2 k) a b r).run O
    next c m now r := (P.next now (G.typed m d.1) (d.2.2.2 c) r).run O }

/-- The adversary with its inputs. -/
noncomputable def Adversary.at (A : G.Adversary) (O : Oracle Y) (real : Bool) (d : G.Draw) :
    Alg (Move.Seen (G := G)) Bool :=
  let set := (P.setup (G.word d.1) d.2.2.1).run O
  A (if real then set.1 else d.2.1) fun k => set.2 k

theorem run_play (A : G.Adversary) (ok : G.Run → Prop) (real : Bool) (d : G.Draw) (O : Oracle Y) :
    (play A ok real d).run O = (A.at O real d).drive (honest O real d).step ok (Run.init G) := by
  simp only [play, Alg.run_bind', Parties.run_play]
  rfl

theorem result_eq {A : G.Adversary} {qS qH qU : ℕ} (hA : Within A qS qH qU) (real : Bool) (ω : G.Ω × G.Draw) :
    result A real ω = (A.at (G.oracle ω.1) real ω.2).drive (honest (G.oracle ω.1) real ω.2).step (·.Within qS qH qU)
      (Run.init G) := by
  have := hA real ω
  rw [result, run_play] at this ⊢
  exact (Plain.drive_within _ _ _ this).symm

end OneRound.Scheme.Game
