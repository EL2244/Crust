import Common.Hops.Proof.Eval
import MoulinHelped.Adaptive.Proof.MoreRounds
/-! # The form of a move of four rounds -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {a : OnlineRun G} {f : Outgoing G OutputShares} {x v : Vals} {L L₁ : Links G} {c : ℕ}
open Common.Hop (noDraw_bind noDraw_map noDraw_each noDraw_call noDraw_pure)

theorem four_turn {x : Move G} (h : Four x) : ∃ t : Turn G, x = t.move := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | ⟨c, ts, msg, x⟩ | ⟨c, r, x⟩ | _ <;> first | exact h.elim | skip
  exacts [⟨.sign c ts msg x, rfl⟩, ⟨.reply c r x, rfl⟩]
theorem Turn.four (t : Turn G) : Four t.move := by cases t <;> trivial

/-! ## What leaves in a round -/
/-- The hooks of a move of four rounds. -/
abbrev hooks4 (F D : Finset (Party G)) : Hooks G (StateT (Links G) (Sims G)) := (Sim.roundsAt F D).hooks (Sim.hooksAt D)
theorem pad_eq (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (L : Links G) (n : Notes G) :
    (hooks4 F D).pad a f x s L n = padAt F D a f x s L n := by
  simp only [hooks4, Rounds.hooks, padAt, linked]
  cases L.lookup a.transcript <;> by_cases h : f.holds (s.last a) <;> simp only [h, Option.elim, if_true, if_false] <;> rfl
/-- The uniform message of the round, with the notes once it is read. -/
def drew (a : OnlineRun G) (L : Links G) (n : Notes G) : Lot G × Notes G := spend a (fun v => (v.1, 0, v.2.2)) (linked a L n).2.2
/-- The notes with the message y of party i on d. -/
def wrote (n : Notes G) (d : Transcript G) (i : Party G) (y : Vals) : Notes G := { n with sent := update n.sent d (update (n.sent d) i y) }
/-- The state with the padded message y of run a. -/
def marked (s : State G) (a : OnlineRun G) (y : Vals) : State G := { s with fast.marks := ((a.party, a.transcript), y) :: s.fast.marks }
/-- The named pad with the pads for the parties of D that stand. -/
def padX (F D : Finset (Party G)) (π : Table G) (a : OnlineRun G) (x : Vals) : Vals :=
  x + padAmong π (insert a.party ((a.transcript.task.signers ∩ D) \ F)) a.party
/-- The message of a party that follows the game. -/
def played (F : Finset (Party G)) (π : Table G) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) : Vals :=
  (f.body (additiveShares a.transcript.task a.party a.own.2)).sum + padAmong π (a.transcript.task.signers \ F) a.party + x
/-- Each other signer outside D has formed its message. -/
def Lastly (D : Finset (Party G)) (s : State G) (a : OnlineRun G) : Prop := ∀ i ∈ (a.transcript.task.signers \ D).erase a.party, s.Marked i a.transcript
variable (g) in
/-- The four forms: the test fails, the party follows the game, it sends a uniform message, or it closes the round. -/
inductive Padded (F D : Finset (Party G)) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (L : Links G) (n : Notes G)
    (l : List KeyState) : Vals → State G → Notes G → Calls → List KeyState → Prop
  | mute : ¬ f.holds (s.last a) → Padded F D a f x s L n l 0 s (linked a L n).2.2 [] l
  | game : f.holds (s.last a) → a.party ∈ D → Padded F D a f x s L n l (f.shown (played F (linked a L n).1 a f x))
      (marked s a (played F (linked a L n).1 a f x)) (drew a L n).2 [] l
  | free : f.holds (s.last a) → a.party ∉ D → ¬ Lastly D s a →
      Padded F D a f x s L n l (f.shown (nth (drew a L n).1.2.1 + padX F D (linked a L n).1 a x))
        (marked s a (nth (drew a L n).1.2.1 + padX F D (linked a L n).1 a x)) (wrote (drew a L n).2 a.transcript a.party (nth (drew a L n).1.2.1)) [] l
  | last {S n₃ τ l₁ y} : f.holds (s.last a) → a.party ∉ D → Lastly D s a → Goes (box G g) (@Sim.close G (Bad.of D) a f s (drew a L n).2) l τ (S, n₃) l₁ →
      y = S - ∑ i ∈ (a.transcript.task.signers \ D).erase a.party, n₃.sent a.transcript i →
      Padded F D a f x s L n l (f.shown (y + padX F D (linked a L n).1 a x)) (marked s a (y + padX F D (linked a L n).1 a x))
        (wrote n₃ a.transcript a.party y) τ l₁
theorem say_eq (u : Vals) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (n : Notes G) :
    @Sim.say G (Bad.of D) u a f x s n = if Lastly D s a then (fun r => let y := r.1 - ∑ i ∈ (a.transcript.task.signers \ D).erase a.party, r.2.sent a.transcript i
      ((f.shown (y + x), marked s a (y + x)), wrote r.2 a.transcript a.party y)) <$> @Sim.close G (Bad.of D) a f s n
    else pure ((f.shown (u + x), marked s a (u + x)), wrote n a.transcript a.party u) := by
  have e : @State.Last (Bad.of D) G s a ↔ Lastly D s a := by unfold State.Last Lastly; rw [corrupt_of]; rfl
  unfold Sim.say
  by_cases h : Lastly D s a
  · simp only [if_pos h, if_pos (e.2 h), corrupt_of, pure_bind]
    rw [map_eq_pure_bind]
    show (@Sim.close G (Bad.of D) a f s n >>= _ >>= _ : OverIdeal _) = _
    rw [LawfulMonad.bind_assoc]; rfl
  · simp only [if_neg h, if_neg (mt e.1 h), pure_bind]; rfl
theorem goes_pad : Goes (box G g) (padAt F D a f x s L n) l τ (((v, s₁), L₁), n₁) l₁ ↔
    L₁ = (linked a L n).2.1 ∧ Padded g F D a f x s L n l v s₁ n₁ τ l₁ := by
  have game : @State.roundOn G (Bad.of F) (linked a L n).1 a f x s =
      (f.shown (played F (linked a L n).1 a f x), marked s a (played F (linked a L n).1 a f x)) := by
    simp only [State.roundOn, corrupt_of]; rfl
  unfold padAt
  dsimp only
  by_cases h : f.holds (s.last a)
  swap
  · rw [if_neg h, goes_pure]
    constructor
    · rintro ⟨rfl, e, rfl⟩; cases e; exact ⟨rfl, .mute h⟩
    · rintro ⟨rfl, p⟩; cases p <;> first | exact ⟨rfl, rfl, rfl⟩ | contradiction
  rw [if_pos h, goes_map, Sim.roundAt]
  by_cases hD : a.party ∈ D
  · rw [if_pos hD, game]
    constructor
    · rintro ⟨_, go, e⟩
      obtain ⟨rfl, rfl, rfl⟩ := goes_pure.1 go
      cases e; exact ⟨rfl, .game h hD⟩
    · rintro ⟨rfl, p⟩; cases p <;> first | exact ⟨_, goes_pure.2 ⟨rfl, rfl, rfl⟩, rfl⟩ | contradiction
  rw [if_neg hD, say_eq]
  by_cases hl : Lastly D s a
  · rw [if_pos hl]
    constructor
    · rintro ⟨_, go, e⟩
      obtain ⟨⟨S, n₃⟩, go', rfl⟩ := goes_map.1 go
      cases e; exact ⟨rfl, .last h hD hl go' rfl⟩
    · rintro ⟨rfl, p⟩
      cases p with
      | last _ _ _ go e => subst e; exact ⟨_, goes_map.2 ⟨_, go, rfl⟩, rfl⟩
      | _ => contradiction
  · rw [if_neg hl]
    constructor
    · rintro ⟨_, go, e⟩
      obtain ⟨rfl, rfl, rfl⟩ := goes_pure.1 go
      cases e; exact ⟨rfl, .free h hD hl⟩
    · rintro ⟨rfl, p⟩; cases p <;> first | exact ⟨_, goes_pure.2 ⟨rfl, rfl, rfl⟩, rfl⟩ | contradiction

/-! ## The steps up to the message -/
attribute [local irreducible] NoDraw each in
theorem pick_calm (r : Row) (A : Mat) (mu : Bytes) (v : Digits) : NoDraw (pickOffset r hash A mu v) := by
  unfold pickOffset
  refine noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_call _)) fun _ => ?_
  exact noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_call _)) fun _ => noDraw_pure _
attribute [local irreducible] NoDraw each pickOffset in
theorem serve_calm (s : State G) (a : OnlineRun G) (x : Ask) : NoDraw (s.serve a x) := by
  cases x with
  | matrix | weights => exact noDraw_map _ (noDraw_call _)
  | spend => exact noDraw_map _ (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _)
  | offsets r A mu wt =>
    refine noDraw_map _ (noDraw_each fun τ => ?_)
    cases wt τ with
    | none => exact noDraw_pure _
    | some v => exact pick_calm r A mu v
  | store | report => exact noDraw_pure _
/-- The end of these steps. -/
def ending (F D : Finset (Party G)) (c : ℕ) (a : OnlineRun G) (x : Vals) (s : State G) (L : Links G) (n : Notes G) :
    PostCommit G Unit → OverIdeal (((Response G × State G) × Links G) × Notes G)
  | .send f k => (fun y => ((y.1.1.2.flew c a f k y.1.1.1, y.1.2), y.2)) <$> padAt F D a f x s L n
  | _ => pure (((.quiet, s), L), n)
theorem brief_ask (h : s.runs[c]? = some a) (q : Ask) (k : q.Ans → PostCommit G Unit) :
    State.fastSettle (hooks4 F D) c x (.ask q k) s L n =
      viaIdeal (s.serve a q) >>= fun y => State.fastSettle (hooks4 F D) c x (k y.1) y.2 L n := by
  simp only [State.fastSettle, h, Option.elim]
  show ((fun r => ((r.1, L), r.2)) <$> ((·, n) <$> viaIdeal (s.serve a q)) >>= _ : OverIdeal _) = _
  rw [Functor.map_map, bind_map_left]
theorem brief_send (h : s.runs[c]? = some a) (k) :
    State.fastSettle (hooks4 F D) c x (.send f k) s L n = ending F D c a x s L n (.send f k) := by
  simp only [State.fastSettle, h, Option.elim, ending, ← pad_eq]
  rfl
theorem goes_brief {y} (p : PostCommit G Unit) : ∀ {s : State G} {τ}, s.runs[c]? = some a →
    Goes (box G g) (State.fastSettle (hooks4 F D) c x p s L n) l τ y l₁ →
    ∃ τ₂, seen τ₂ = seen τ ∧ Goes (box G g) (ending F D c a x (s.called g a p) L n (p.head g)) l τ₂ y l₁ := by
  let _ := Bad.of (∅ : Finset (Party G))
  induction p with
  | done b => exact fun _ go => ⟨_, rfl, go⟩
  | fail => exact fun _ go => ⟨_, rfl, go⟩
  | send f k _ => exact fun h go => ⟨_, rfl, brief_send (F := F) (D := D) h k ▸ go⟩
  | ask q k ih =>
    intro s τ h go
    rw [brief_ask h, goes_bind] at go
    obtain ⟨τ₁, τ₂, r, l₂, rfl, g₁, g₂⟩ := go
    obtain ⟨rfl, m⟩ := g₁.via
    rw [fixed_serve, PMF.mem_support_pure_iff] at m
    subst m
    obtain ⟨τ₃, e, g₃⟩ := ih _ (by rw [did_runs]; exact h) g₂
    exact ⟨τ₃, by rw [e, seen, seen, Talk.seen_append, show Talk.seen Quiet bare τ₁ = [] from g₁.via_seen.1, List.nil_append], g₃⟩
theorem brief_goes {y} (p : PostCommit G Unit) : ∀ {s : State G}, s.runs[c]? = some a →
    Goes (box G g) (ending F D c a x (s.called g a p) L n (p.head g)) l τ y l₁ →
    ∃ τ₁, seen τ₁ = seen τ ∧ Goes (box G g) (State.fastSettle (hooks4 F D) c x p s L n) l τ₁ y l₁ := by
  let _ := Bad.of (∅ : Finset (Party G))
  induction p with
  | done b => exact fun _ go => ⟨_, rfl, go⟩
  | fail => exact fun _ go => ⟨_, rfl, go⟩
  | send f k _ => exact fun h go => ⟨_, rfl, (brief_send (F := F) (D := D) h k).symm ▸ go⟩
  | ask q k ih =>
    intro s h go
    obtain ⟨τ₂, e, g₂⟩ := ih _ (s := s.did g a q) (by rw [did_runs]; exact h) go
    obtain ⟨τ₁, g₁, e₁⟩ := goes_via (G := G) (g := g) _ (fixed_serve g s a q) (serve_calm s a q) l
    refine ⟨τ₁ ++ τ₂, by rw [seen, Talk.seen_append, show Talk.seen Quiet bare τ₁ = [] from e₁, List.nil_append]; exact e, ?_⟩
    rw [brief_ask h]; exact g₁.bind g₂
theorem prelude_get (h : prelude z t = some u) : u.s.runs[u.c]? = some u.a := by
  let _ := Bad.of (∅ : Finset (Party G))
  cases t with
  | sign c ts msg x =>
    simp only [prelude, Option.bind_eq_some_iff] at h
    obtain ⟨a, -, pool, -, h⟩ := h
    split_ifs at h
    cases h
    have : (z.s.runs.set c (a.left pool ts)).length = z.s.runs.length := List.length_set
    exact this ▸ List.getElem?_concat_length ..
  | reply c r x =>
    simp only [prelude, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, k, -, rfl⟩ := h
    exact onward_get ha r
theorem moveAt_turn : moveAt ω D t.move z n = (prelude z t).elim (pure ((t.out .quiet, z), n)) fun u =>
    (fun y => ((t.out y.1.1.1, { z with s := y.1.1.2, opened := z.opened ++ u.op, links := y.1.2 }), y.2)) <$>
      State.fastSettle (hooks4 z.fallen D) u.c t.x u.p u.s z.links n := by
  let _ := Bad.of z.fallen
  cases t with
  | sign c ts msg x =>
    have none : StateT.run ((fun r : ((Response G × List (Party G × Task G × ℕ)) × State G) × Links G =>
        (r.1.1.1, { z with s := r.1.2, opened := z.opened ++ r.1.1.2, links := r.2 })) <$>
        (pure (((.quiet, []), z.s), z.links) : Sims G _)) n = pure ((Response.quiet, z), n) := by simp
    simp only [moveAt, Turn.move, Stand.move, State.openFour, prelude]
    cases z.s.runs[c]? with
    | none => exact none
    | some a =>
      dsimp only [Option.bind_some]
      rcases a.result with _ | _ | pool
      · exact none
      · exact none
      · dsimp only [Option.join, Option.bind_some, id]
        split_ifs
        · simp only [Option.elim, StateT.run_map]
          exact Functor.map_map (f := Prog _ _) _ _ (State.fastSettle (hooks4 z.fallen D) _ _ _ _ z.links n)
        · exact none
  | reply c r x =>
    simp only [moveAt, Turn.move, Stand.move, answer_onward, prelude]
    cases z.s.runs[c]? <;> cases z.s.fast.waits.lookup c <;> first | rfl | skip
    simp only [Option.bind_some, Option.map_some, Option.elim, List.append_nil]; rfl
theorem goes_turn {r : t.move.Reply} (go : Goes (box G g) (moveAt ω D t.move z n) l τ ((r, z₁), n₁) l₁) :
    ∃ τ₂, seen τ₂ = seen τ ∧ Turned g D z n l t r z₁ n₁ τ₂ l₁ := by
  rw [moveAt_turn] at go
  rcases e : prelude z t with _ | u <;> rw [e] at go
  · obtain ⟨rfl, e', rfl⟩ := goes_pure.1 go
    cases e'; exact ⟨_, rfl, .idle e⟩
  obtain ⟨y, g₁, e'⟩ := goes_map.1 go
  clear go
  cases e'
  obtain ⟨τ₂, es, g₂⟩ := goes_brief _ (prelude_get e) g₁
  refine ⟨τ₂, es, ?_⟩
  clear es g₁
  rcases hd : u.p.head g with b | _ | ⟨f, k⟩ | ⟨q, k⟩ <;> rw [hd] at g₂
  any_goals (obtain ⟨rfl, rfl, rfl⟩ := goes_pure.1 g₂; exact .stop e (by simp [hd]))
  obtain ⟨⟨⟨⟨v, s⟩, L⟩, n₁⟩, g₃, rfl⟩ := goes_map.1 g₂
  exact .send e hd g₃
theorem turn_goes {r : t.move.Reply} (h : Turned g D z n l t r z₁ n₁ τ l₁) :
    ∃ τ₁, seen τ₁ = seen τ ∧ Goes (box G g) (moveAt ω D t.move z n) l τ₁ ((r, z₁), n₁) l₁ := by
  rw [moveAt_turn]
  cases h with
  | idle e => rw [e]; exact ⟨_, rfl, goes_pure.2 ⟨rfl, rfl, rfl⟩⟩
  | @stop u e hd =>
    rw [e]
    have : Goes (box G g) (ending z.fallen D u.c u.a t.x (u.s.called g u.a u.p) z.links n (u.p.head g)) l [] (((.quiet, u.s.called g u.a u.p), z.links), n) l := by
      rcases q : u.p.head g with b | _ | ⟨f, k⟩ | ⟨q, k⟩
      any_goals exact goes_pure.2 ⟨rfl, rfl, rfl⟩
      exact absurd q (hd f k)
    obtain ⟨τ₁, es, go⟩ := brief_goes _ (prelude_get e) this
    exact ⟨τ₁, es, go.map _⟩
  | @send u f k τ v s L n₁ l₁ e hd go =>
    rw [e]
    have : Goes (box G g) (ending z.fallen D u.c u.a t.x (u.s.called g u.a u.p) z.links n (u.p.head g)) l τ ((s.flew u.c u.a f k v, L), n₁) l₁ := by
      rw [hd]; exact go.map _
    obtain ⟨τ₁, es, g₁⟩ := brief_goes _ (prelude_get e) this
    exact ⟨τ₁, es, g₁.map _⟩
theorem flow_send {f k} (h : (flowAt g C i d).head g = .send f k) :
    f = said g C i d ∧ 3 ≤ C.at d ∧ C.at d ≤ 6 ∧ (C.at d < 6 → ∀ v, f.holds v) := by
  let _ := Bad.of (∅ : Finset (Party G))
  unfold flowAt at h
  unfold said
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | _ | m <;> simp only [hn] at h ⊢
  · cases h
  · cases h
  · cases h
  · rw [short_eq] at h; cases h; exact ⟨rfl, by omega, by omega, fun _ _ => trivial⟩
  · change PartySteps.head g (if liveAt g C d ≠ [] then _ else _) = _ at h
    split_ifs at h
    · cases h; exact ⟨rfl, by omega, by omega, fun _ _ => trivial⟩
    · cases h
  · cases h; exact ⟨rfl, by omega, by omega, fun _ _ => trivial⟩
  · cases h; exact ⟨rfl, by omega, by omega, by omega⟩
  · cases h
end MoulinHelped.Adaptive.More
