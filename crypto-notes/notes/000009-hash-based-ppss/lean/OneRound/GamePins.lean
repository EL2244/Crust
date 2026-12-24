import OneRound.Play

/-! The effect of each move of the full game, what the game counts, and small cases of the primitives' games. -/

open scoped BigOperators Classical

namespace OneRound.Pins

variable {X X' : Type} {Y : X → Type} {Y' : X' → Type} {Server W K : Type} {T : ℕ} {P : Scheme Y Server T W K}
  {G : P.Game}

open Scheme.Game

/-! ### Moves -/

section Moves
variable (H : G.Parties Y') (O : Oracle Y') (s : G.Run) {c : G.C} {k : Server}

/-- A query is answered and recorded. -/
theorem move_query (x h) : (H.step s (.query x h)).run O = ((H.ask x).run O, { s with asked := x :: s.asked }) := by
  simp [Parties.step]

theorem move_request_corrupt (hk : k ∈ G.M) (n req) : (H.step s (.request k n req)).run O = (none, s) := by
  simp [Parties.step, hk]

/-- An honest server replies from its state and the session `n`. The request is recorded. -/
theorem move_request (hk : k ∉ G.M) {n req rep a b}
    (h : (H.serve k (.inl n) (s.state k) (s.session k (.inl n)) req).run O = (rep, a, b)) :
    let t := (H.step s (.request k n req)).run O
    t.1 = rep ∧ t.2.requests = (k, req, rep.isSome) :: s.requests ∧ t.2.state k = a ∧ t.2.session k (.inl n) = b ∧
      (∀ k' ≠ k, t.2.state k' = s.state k' ∧ t.2.session k' = s.session k') ∧
      ∀ n' ≠ .inl n, t.2.session k n' = s.session k n' := by
  simp +contextual [Parties.step, Parties.handle, hk, h]

/-- A client starts once. -/
theorem move_start (S) : ((H.step s (.start c S)).run O).2.client c = some ((s.client c).getD (P.start S)) ∧
    ∀ c' ≠ c, ((H.step s (.start c S)).run O).2.client c' = s.client c' := by
  cases h : s.client c <;> simp +contextual [Parties.step, h]

/-- Only a request that was sent to an honest server and has no reply yet is delivered. -/
theorem move_deliver_none (h : s.sent c k = none ∨ k ∈ G.M ∨ s.inbox c k ≠ none) :
    (H.step s (.deliver c k)).run O = (false, s) := by
  cases e : s.sent c k <;> simp_all [Parties.step]

/-- The server works in the session of the client, the client gets the reply, and the adversary sees whether it is a
refusal. This is no request of the adversary. -/
theorem move_deliver (hk : k ∉ G.M) (empty : s.inbox c k = none) {req rep a b} (sent : s.sent c k = some req)
    (h : (H.serve k (.inr c) (s.state k) (s.session k (.inr c)) req).run O = (rep, a, b)) :
    let t := (H.step s (.deliver c k)).run O
    t.1 = rep.isSome ∧ t.2.inbox c k = some rep ∧ t.2.state k = a ∧ t.2.session k (.inr c) = b ∧
      t.2.requests = s.requests := by
  simp [Parties.step, Parties.handle, Run.keep, hk, empty, sent, h]

/-- The adversary replies once for a corrupt server, and never for an honest one. -/
theorem move_reply (rep) : ((H.step s (.reply c k rep)).run O).2.inbox c k =
    if k ∈ G.M then some ((s.inbox c k).getD (some rep)) else s.inbox c k := by
  by_cases hk : k ∈ G.M <;> cases h : s.inbox c k <;> simp [Parties.step, Run.keep, hk, h]

/-- A refusal replaces whatever the client was to read from `k`, and no other reply. -/
theorem move_refuse : let t := ((H.step s (.refuse c k)).run O).2
    t.inbox c k = some none ∧ (∀ k' ≠ k, t.inbox c k' = s.inbox c k') ∧ ∀ c' ≠ c, t.inbox c' = s.inbox c' := by
  simp +contextual [Parties.step, Run.keep]

/-- A client that has not started, or that lacks a reply, takes no step. -/
theorem move_advance_none (m) (h : s.client c = none ∨ (s.sent c k ≠ none ∧ s.inbox c k = none)) :
    (H.step s (.advance c m)).run O = ((fun _ => none, none), s) := by
  cases e : s.client c with
  | none => simp [Parties.step, e]
  | some now => simp only [Parties.step, e]; rw [ite_eq_left ⟨k, by simpa [e] using h⟩]; rfl

/-- Which moves can change which part of the state. -/
theorem move_frame (x : G.Move) : let t := ((H.step s x).run O).2
    (match x with | .query .. => True | _ => t.asked = s.asked) ∧
    (match x with | .request .. => True | _ => t.requests = s.requests) ∧
    (match x with | .request .. | .deliver .. => True | _ => t.state = s.state ∧ t.session = s.session) ∧
    (match x with | .start .. | .advance .. => True | _ => t.client = s.client) ∧
    (match x with | .query .. | .request .. | .start .. => t.inbox = s.inbox | _ => True) ∧
    (match x with | .advance .. => True | _ => t.sent = s.sent ∧ t.tests = s.tests ∧ t.wrong = s.wrong) := by
  cases x <;> simp only [Parties.step] <;> (repeat' split) <;> simp [Parties.handle, Run.keep]

/-- A move for one client leaves the other clients alone, and a move at one server the other servers and sessions. -/
theorem move_others {c' k'} (hc : c' ≠ c) (hk : k' ≠ k) (S rep m) :
    (∀ x ∈ [Move.start c S, .deliver c k, .reply c k rep, .refuse c k, .advance c m], let t := ((H.step s x).run O).2
      t.client c' = s.client c' ∧ t.sent c' = s.sent c' ∧ t.inbox c' = s.inbox c') ∧
    ∀ x ∈ [Move.deliver c k, .reply c k rep], let t := ((H.step s x).run O).2
      t.state k' = s.state k' ∧ t.session k' = s.session k' ∧ t.inbox c k' = s.inbox c k' ∧
        ∀ n ≠ .inr c, t.session k n = s.session k n := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Parties.step]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> (repeat' split) <;> simp +contextual [Parties.handle, Run.keep, hc, hk]

variable {m now later sent out} (started : s.client c = some now) (ready : ∀ k, s.sent c k ≠ none → s.inbox c k ≠ none)
  {replies} (read : ∀ k, replies k = (s.sent c k).bind fun _ => (s.inbox c k).join)
  (h : (H.next c m now replies).run O = (later, sent, out))
include started ready read h

theorem move_advance : let t := (H.step s (.advance c m)).run O
    (∀ k ∈ G.M, t.1.1 k = (sent k).map .inl) ∧ (∀ k ∉ G.M, t.1.1 k = (sent k).map fun req => .inr (P.shown req)) ∧
      t.1.2 = out.map (Option.map H.hide) ∧ t.2.client c = some later ∧ t.2.sent c = sent ∧ (∀ k, t.2.inbox c k = none) ∧
      (t.2.wrong ↔ s.wrong ∨ (out.join ≠ none ∧ out.join ≠ some H.key)) ∧
      (t.2.tests = s.tests ∨ t.2.tests = s.tests + 1) ∧
      (t.2.tests = s.tests ↔ (∀ k req, s.sent c k = some req → ¬ P.Last req) ∨
        ∃ k, s.sent c k ≠ none ∧ s.inbox c k = some none) := by
  have e : (fun k => if s.sent c k = none then none else (s.inbox c k).join) = replies :=
    funext fun k => by cases hk : s.sent c k <;> simp [read, hk]
  have go : ¬ ∃ k, s.sent c k ≠ none ∧ s.inbox c k = none := fun ⟨k, a, b⟩ => ready k a b
  simp only [Parties.step, started, ite_eq_right go, e, Alg.run_bind', h, Alg.run_pure]
  refine ⟨fun k hk => by simp [hk], fun k hk => by simp [hk], trivial, by simp, by simp, by simp, ?_, ?_, ?_⟩
  · rcases out with _ | _ | key <;> simp
  · split_ifs <;> simp
  · split_ifs with t
    · simpa using t
    · simp only [true_iff]; push Not at t; by_contra! n; exact (t n.1).elim fun k hk => n.2 k hk.1 hk.2

end Moves

/-! ### Counts -/

theorem init_empty : (Run.init G).Within 0 0 0 ∧ ¬ (Run.init G).wrong := by
  simp [Run.Within, Run.answers, Run.hashes, Run.init]

/-- An answer is a served request of the last round. -/
theorem answers_cons (s : G.Run) (k req served) :
    { s with requests := (k, req, served) :: s.requests }.answers = s.answers + 1 ↔ served = true ∧ P.Last req := by
  simp [Run.answers, List.countP_cons]

theorem hashes_cons (s : G.Run) (x) : { s with asked := x :: s.asked }.hashes = s.hashes + 1 ↔ P.Counted x := by
  simp [Run.hashes, List.countP_cons]

/-- Each count has its own bound, which it may reach. -/
theorem within_iff (s : G.Run) (a b c : ℕ) :
    s.Within (s.answers + a) (s.hashes + b) (s.tests + c) ∧
      ∀ qS qH qU, qS < s.answers ∨ qH < s.hashes ∨ qU < s.tests → ¬ s.Within qS qH qU := by
  simp only [Run.Within]
  exact ⟨by omega, fun _ _ _ _ => by omega⟩

/-- The bounds hold for both bits. -/
theorem within_both (A : G.Adversary) (qS qH qU) : Within A qS qH qU ↔
    ∀ ω, (result A true ω).2.Within qS qH qU ∧ (result A false ω).2.Within qS qH qU :=
  ⟨fun h _ => ⟨h .., h ..⟩, fun h real ω => by cases real; exacts [(h ω).2, (h ω).1]⟩

/-! ### The challenge and the honest parties -/

section Play
variable (real : Bool) (w : G.Ω) (pw : G.D) (random : K) (r₀ : P.Coins₀) (coins : G.C → P.Coins) {key stored}
  (set : (P.setup (G.word pw) r₀).run (G.oracle w) = (key, stored))
include set

/-- The adversary starts from the key or the random key, and from the values of the corrupt servers. -/
theorem play_start (out : K → (G.M → P.Stored) → Bool) :
    result (fun key st => .ret (out key st)) real (w, pw, random, r₀, coins) =
      (out (if real then key else random) fun k => stored k, Run.init G) := by
  simp [result, play, Alg.play, set]

omit set in
theorem play_query (x h) (out : Y x → Bool) :
    (result (fun _ _ => .ask (.query x h) fun y => .ret (out y)) real (w, pw, random, r₀, coins)).1 =
      out (G.oracle w x) := by
  simp [result, play, Alg.play, Parties.step]

theorem play_request {k} (hk : k ∉ G.M) (n req) (out : Option P.Rep → Bool) :
    (result (fun _ _ => .ask (.request k n req) fun y => .ret (out y)) real (w, pw, random, r₀, coins)).1 =
      out ((P.serve k (stored k) P.state P.session req).run (G.oracle w)).1 := by
  simp [result, play, Alg.play, set, Parties.step, Parties.handle, hk, Run.init]

/-- A client takes the typed word and its own coins. A key that it returns is hidden like the challenge. -/
theorem play_client (c S m) (out : Option (Option K) → Bool) :
    (result (fun _ _ => .ask (.start c S) fun _ => .ask (.advance c m) fun y => .ret (out y.2)) real
      (w, pw, random, r₀, coins)).1 =
      out (((P.next (P.start S) (G.typed m pw) (coins c) fun _ => none).run (G.oracle w)).2.2.map
        (Option.map fun k => if real then k else random)) := by
  simp [result, play, Alg.play, set, Parties.step, Run.init]

end Play

/-- A run goes on while it is within `ok`, and otherwise stops with output 0 in the state before. -/
theorem play_stops (O : Oracle Y) (x : X) (ok : ℕ → Prop) :
    ((Alg.ask x fun _ => .ret true).play (fun n x => .ask x fun y => .ret (y, n + 1)) ok 0).run O =
      if ok 1 then (true, 1) else (false, 0) := by
  simp only [Alg.play, Alg.bind, Alg.run]
  split_ifs <;> rfl

theorem advantage_blind [Fintype K] (b : Bool) : advantage (G := G) (fun _ _ => .ret b) = 0 := by
  simp [advantage, result, play, Alg.play]

/-- The advantage is the distance between the two bits. -/
theorem advantage_eq [Fintype K] (A : G.Adversary) : let p real := Pr fun ω => (result A real ω).1 = true
    advantage A = max (p true - p false) (p false - p true) := by
  simp only [advantage, abs_eq_max_neg, neg_sub]

/-! ### Recoveries -/

/-- If the client returns at once, the recovery succeeds exactly if it returns the key. -/
theorem recovers_now {O stored pw r key now replies st out} (h : ((P.next now pw r replies).run O).2.2 = some out) :
    P.Recovers O stored pw r key now replies st ↔ out = some key := by
  refine ⟨fun | .done e => by simpa [h] using e | .round e .. => by simp [e] at h, fun e => .done (e ▸ h)⟩

/-- Otherwise it succeeds exactly if it does after the servers have replied. -/
theorem recovers_later {O stored pw r key now replies st later sent}
    (h : (P.next now pw r replies).run O = (later, sent, none)) :
    P.Recovers O stored pw r key now replies st ↔ P.Recovers O stored pw r key later
      (fun k => (sent k).bind fun req => ((P.serve k (stored k) (st k).1 (st k).2 req).run O).1)
      fun k => ((sent k).map fun req => ((P.serve k (stored k) (st k).1 (st k).2 req).run O).2).getD (st k) := by
  constructor
  · rintro (e | ⟨e, served, rest⟩)
    · simp [h] at e
    · obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [h] using e
      convert rest using 2 <;> rw [served] <;> cases sent _ <;> rfl
  · intro rest
    refine .round h (fun _ => rfl) ?_
    convert rest using 2 <;> cases sent _ <;> rfl

/-! ### The primitives -/

section Primitives
variable [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]

theorem Pr_const {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Prop) : Pr (fun _ : Ω => p) = if p then 1 else 0 := by
  simp [Pr]

/-- A constant function is no PRF. -/
theorem prfAdv_constant : prfAdv (Y := Y) (fun (_ : Unit) (_ : Unit) => .ret true) (fun _ : Unit => .inr ()) = 1 / 2 := by
  have half (i) : @Pr _ i (fun ω : Oracle Y × (Unit → Bool) × Unit => ω.2.1 () = true) = 1 / 2 := by
    refine (@Pr_marginal _ Bool i _ (Oracle Y) _ _
      ⟨fun ω => (ω.2.1 (), ω.1), fun (b, O) => (O, fun _ => b, ()), fun _ => rfl, fun _ => rfl⟩ (· = true)).trans ?_
    simp [Pr, Finset.expect]
  simp only [prfAdv, Alg.inr, Alg.run, Oracle.both, Pr_const, half]
  norm_num

omit [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- In a hybrid, the place `i` has the challenge, those in `J` a table, and the others the PRF. -/
theorem hybrid_run {Key In V ι : Type} (F : Key → In → Alg Y V) (out : V → Bool) (J : Finset ι) (i j : ι) (x : In) (key f O g) :
    (hybrid F (fun _ : Unit => .ask (.inr (j, x)) fun v => .ret (out v)) J i ((), key, f)).run (Oracle.both O g) =
      out (if j = i then g x else if j ∈ J then f j x else (F (key j) x).run O) := by
  simp only [hybrid, Alg.run_sub, Alg.run]
  split_ifs <;> simp [Alg.inr, Alg.left, Alg.inl, Alg.run, Oracle.both]

omit [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- The second query gets the first answer. -/
theorem once_run {Γ : Type} (O : Oracle Y) (g : Bool → Γ) (x : X) :
    (Alg.ask (Y := Both Y fun _ : Bool => Γ) (.inl x) fun y => .ask (.inr true) fun a => .ask (.inr false) fun b =>
      .ask (.inl x) fun y' => .ret (y, a, b, y')).once.run (O.both g) = (O x, g true, g true, O x) := rfl

/-- The value in the clear. An opening names the context and the value, and the string is not tested. -/
@[reducible] noncomputable def clearCom : Commitment Y Bool (ZMod 2) where
  Rand := Unit
  Γ := ZMod 2
  Opening := Bool × ZMod 2
  commit c x _ := .ret (x, c, x)
  opens c _ x ω := .ret (decide (ω = (c, x)))
  complete := by simp

theorem hideAdv_clear (x) :
    hideAdv (clearCom (Y := Y)) (fun _ : Unit => .ask (.inr (true, x)) fun γ => .ret (decide (γ = (0 : ZMod 2)))) =
      if x = 0 then 0 else 1 := by
  simp only [hideAdv, Alg.once, Alg.sub, Alg.run, Oracle.both, Pr_const]
  by_cases h : x = 0 <;> simp [h, Pr]

/-- Binding is broken by two valid openings to different values, and by nothing less. -/
theorem bindAdv_clear (γ c x ω c' x' ω') :
    bindAdv (clearCom (Y := Y)) (fun _ : Unit => .ret (some (γ, (c, x, ω), c', x', ω'))) =
      if x ≠ x' ∧ ω = (c, x) ∧ ω' = (c', x') then 1 else 0 := by
  simp only [bindAdv, Alg.run, Pr_const]
  congr 1
  refine propext ⟨?_, fun h => ⟨_, _, _, _, _, _, _, rfl, by simpa using h⟩⟩
  rintro ⟨_, _, _, _, _, _, _, ⟨⟩, h⟩
  simpa using h

omit [∀ x, Nonempty (Y x)] in
theorem bindAdv_none : bindAdv (clearCom (Y := Y)) (fun _ : Unit => .ret none) = 0 := by simp [bindAdv, Pr]

end Primitives

end OneRound.Pins
