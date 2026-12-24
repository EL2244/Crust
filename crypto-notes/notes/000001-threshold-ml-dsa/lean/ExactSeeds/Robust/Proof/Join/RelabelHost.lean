import ExactSeeds.Robust.Proof.Join.RelabelRules
import ExactSeeds.Robust.Proof.Join.RelabelPass
import ExactSeeds.Robust.Proof.FrontsCalls
/-! # The books of a party follow the passes of the ideal world -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Label
open Classical Finset Function Common Setup Engine
open RobustTools (Extra)
open SlotBatch.Joined.Proof.Label
open SlotRuns.Proof.Hop (quiet_bind quiet_foldlM)
open Robust.Proof (quiet_memory calls_front)

section After
variable {Q σ α β : Type} {R : Q → Type} {k : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {t : σ}
variable (k p t) in
/-- Each result and last state of the program under the host meet `P`. -/
def After (P : α → σ → Prop) : Prop := ∀ r ∈ (lawWith k p t).support, P r.1 r.2
theorem post_pure {a : α} {P : α → σ → Prop} (c : P a t) : After k (pure a) t P := fun _ hr => mem_lawWith_pure.1 hr ▸ c
theorem post_seq {f : α → Prog Q R β} {P : α → σ → Prop} {P' : β → σ → Prop} (c : After k p t P)
    (c' : ∀ a t', P a t' → After k (f a) t' P') : After k (p >>= f) t P' := fun r hr =>
  let ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr; c' _ _ (c x hx) r hr
theorem post_map {f : α → β} {P : β → σ → Prop} (c : After k p t fun a => P (f a)) : After k (f <$> p) t P := fun _ hr =>
  let ⟨x, hx, e⟩ := mem_lawWith_map.1 hr; e ▸ c x hx
theorem After.mono {P P' : α → σ → Prop} (c : After k p t P) (i : ∀ a t', P a t' → P' a t') : After k p t P' :=
  fun r hr => i _ _ (c r hr)
/-- A program with no marked call keeps each part of the state that unmarked calls keep. -/
theorem after_still {γ : Type} {o : Q → Bool} {g : σ → γ} (e : ∀ x t, o x = false → ∀ r ∈ (k x t).support, g r.2 = g t) {P : α → Prop}
    (q : p.Calls o 0) (l : Leaves P p) : After k p t fun a t' => P a ∧ g t' = g t := by
  induction p generalizing t with
  | ret a => exact post_pure ⟨l, rfl⟩
  | draw d k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (q b) (l b) r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rcases m : o x with _ | _
    · exact e x t m y hy ▸ ih y.1 (by simpa only [Nat.zero_sub] using q.2 y.1) (l y.1) r hb
    · exact absurd q.1 (by simp [m])
theorem via_still {Q' : Type} {R' : Q' → Type} {o : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, (g x).Calls o 0)
    (p : Prog Q R α) : (p.via g).Calls o 0 := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact ih
  | ask x k ih => exact quiet_bind (e x) ih
end After

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

variable (J h) in
/-- The table of the oracles of runs and accounts, and the state of the ideal world of batches. -/
abbrev Low := ((z : G.Hash ⊕ J.Hash) → Option (Two Engine.Hash.Ans Setup.Hash.Ans z)) × J.Inner' h × Flags J
variable (J h) in
/-- The answers to code that does not read the streams of batches. -/
def world : (x : J.extra.Call ⊕ G.Hash ⊕ J.Hash) → Low J h →
    PMF (Two (Extra.Call.Ans J.extra) (Two Engine.Hash.Ans Setup.Hash.Ans) x × Low J h) :=
  under (watched J h).answer (keeps J.laws)
variable (J h) in
/-- The answers to honest code. -/
def low : (x : J.Inner) → Low J h → PMF (J.Told x × Low J h) := fun x t => lawWith (world J h) (blind x) t
/-- Each result and last state of honest code meet `P`. -/
abbrev Post {α : Type} (p : J.Code α) (t : Low J h) (P : α → Low J h → Prop) : Prop := After (low J h) p t P

section Post
variable {α : Type} {t : Low J h}
theorem post_via {p : J.Code α} {P : α → Low J h → Prop} (c : Post p t P) : After (world J h) (p.via blind) t P := fun r hr =>
  c r (by rwa [lawWith_via] at hr)
theorem post_engine {c : J.extra.Call} {P : Extra.Call.Ans J.extra c × J.Inner' h × Flags J → Prop} (l : Leaves P (watch c t.2)) :
    Post (engine c) t fun a t' => P (a, t'.2) := by
  intro r hr
  rw [engine, lawWith_call, low, blind, lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  exact watched_leaves t.2 l z (lawWith_call (watched J h).answer c t.2 ▸ hz)
theorem world_oracle (z : G.Hash ⊕ J.Hash) : ∀ r ∈ (world J h (.inr z) t).support, r.2.2 = t.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  simp only [keeps] at hy
  split at hy
  · rw [mem_lawWith_pure.1 hy]
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    exact (mem_lawWith_sample.1 hz).2
/-- Code that calls oracles only keeps the state of the batches. -/
theorem world_still {p : Blind J α} {P : α → Prop} (q : p.Calls Sum.isLeft 0) (l : Leaves P p) :
    After (world J h) p t fun a t' => P a ∧ t'.2 = t.2 :=
  after_still (g := Prod.snd) (fun | .inl _, _, e => by cases e | .inr z, _, _ => world_oracle z) q l
theorem post_still {p : J.Code α} {P : α → Prop} (q : p.Calls Sum.isLeft 0) (l : Leaves P p) : Post p t fun a t' => P a ∧ t'.2 = t.2 :=
  after_still (g := Prod.snd) (fun
    | .inl _, _, e => by cases e
    | .inr z, _, _ => fun r hr => world_oracle z r (by rwa [low, blind, lawWith_call] at hr)) q l
end Post

/-- The party is ready on a batch with the last digest in the label. -/
def Has (books : List J.Book) (x : G.Tag) : Prop := ∃ B ∈ books, B.out.map (J.digest ·.digest) = some x.1
theorem Open.mono {T T' : G.Tag → Prop} {tasks ended} (o : Open T tasks ended) (i : ∀ x, T x → T' x) : Open T' tasks ended :=
  ⟨fun au u e a l => i _ (o.tasks au u e a l), fun z e => i _ (o.ended z e)⟩
/-- The memory of party `i` fits the functionality. -/
structure Fine (s : J.E.Func) (i : G.H) (p : J.Party) : Prop where
  salts : s.count (J.holder i) = p.salts
  owns : ∀ B ∈ p.books, Owns s (J.holder i) B.run B.rid
  passed : ∀ B ∈ p.books, ∀ o, B.out = some o → ∃ y, First s B.rid (o.digest, y)
  waits : ∀ b, p.mind.joined b = some true → i ∉ G.corrupt ∧ ∃ B, p.books[b]? = some B ∧ B.out = none
  tags : Open (Has p.books) p.notes.tasks p.notes.ended
/-- All parties fit it, and last digests are apart. -/
structure Good (st : J.State) (s : J.E.Func) : Prop where
  apart : Apart s
  fine : ∀ i, Fine s i (st.party i)

variable {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {streams : J.State → G.H → G.Streams} {st : J.State} {f f' : J.E.Func} {i : G.H}
theorem Fine.grow {p : J.Party} (c : Fine f i p) (g : Grows f f') (e : f'.count (J.holder i) = f.count (J.holder i)) : Fine f' i p :=
  ⟨e.trans c.salts, fun B m => g.owns _ _ _ (c.owns B m), fun B m o q => (c.passed B m o q).imp fun _ => g.first _ _, c.waits, c.tags⟩
theorem Good.grow (c : Good st f) (g : Grows f f') (e : f'.count = f.count) : Good st f' :=
  ⟨g.apart c.apart, fun i => (c.fine i).grow g (by rw [e])⟩
theorem Good.put (c : Good st f) {p : J.Party} (q : Fine f i p) : Good (st.put i p) f :=
  ⟨c.apart, fun j => by
    by_cases e : j = i
    · subst e; simpa only [Setup.State.put, update_self] using q
    · simpa only [Setup.State.put, update_of_ne e] using c.fine j⟩
/-- The book of a batch on which the party waits changes. -/
theorem Fine.set {p : J.Party} (q : Fine f i p) {b : ℕ} {B B' : J.Book} (w : p.mind.joined b = some true) (e : p.books[b]? = some B)
    (run : B'.run = B.run) (rid : B'.rid = B.rid) (o : ∀ o, B'.out = some o → ∃ y, First f B.rid (o.digest, y)) {mind : Local Γ}
    (k : Calm p.mind mind) (k' : mind.joined b = some true → B'.out = none) : Fine f i { p with mind := mind, books := p.books.set b B' } := by
  obtain ⟨honest, B₀, e', none⟩ := q.waits b w
  obtain rfl : B = B₀ := Option.some.inj (e.symm.trans e')
  refine ⟨q.salts, fun B'' e' => ?_, fun B'' e' => ?_, fun b' e' => ⟨honest, ?_⟩, q.tags.mono fun x ⟨B'', m', g⟩ => ?_⟩
  · rcases List.mem_or_eq_of_mem_set e' with e' | rfl
    exacts [q.owns _ e', run ▸ rid ▸ q.owns B (List.mem_of_getElem? e)]
  · rcases List.mem_or_eq_of_mem_set e' with e' | rfl
    exacts [q.passed _ e', rid ▸ o]
  · by_cases ne : b = b'
    · subst ne
      exact ⟨B', List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, k' e'⟩
    · simpa only [List.getElem?_set_ne ne] using (q.waits b' (k _ e')).2
  · obtain ⟨n', e''⟩ := List.getElem?_of_mem m'
    have ne : b ≠ n' := by
      rintro rfl
      obtain rfl := Option.some.inj (e.symm.trans e'')
      rw [none] at g; cases g
    exact ⟨B'', List.mem_of_getElem? (by rwa [List.getElem?_set_ne ne]), g⟩
theorem hears_same (B : J.Book) (e y) : (B.hears e y).run = B.run ∧ (B.hears e y).rid = B.rid ∧ (B.hears e y).out = B.out := by
  unfold Book.hears
  split
  rotate_left 2
  · exact ⟨rfl, rfl, rfl⟩
  all_goals
    rcases J.X.parse B.x with _ | z
    · exact ⟨rfl, rfl, rfl⟩
    · simp only [Option.bind_eq_bind, Option.bind_some]
      rcases J.X.read z.prog (B.said.length + 1) e with _ | m <;> simp

theorem still_rules (reqs x p) : (rules (J := J) H a s i reqs x p).Calls Sum.isLeft 0 := (quiet_memory ..).map
theorem still_acts (x) : (acts H a s streams st i x).Calls Sum.isLeft 0 := by
  have code {α : Type} (p : G.tallies.Code α) : (p.via fun z => oracle (J := J) (.tally z)).Calls Sum.isLeft 0 :=
    via_still (g := fun z => oracle (J := J) (.tally z)) (fun _ => Prog.Calls.call_zero rfl _) p
  refine Prog.Calls.map ((calls_front (k := fun _ => 0) (a := 0) (b := 0) (c := 0) (side := side H a s streams st i)
    (hash := fun z => pure (H z)) (fun y => y.elim) (fun _ _ => Prog.Calls.call_zero rfl _) (fun _ => Prog.Calls.call_zero rfl _)
    (fun _ => trivial) (fun _ _ => (still_rules ..).map) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => .ite (code _).map trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => (code _).map) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) _ _).mono ?_)
  unfold Robust.Proof.cost
  split <;> simp
theorem acts_good (c : Good st f) {x} (p : Plain (Has (st.party i).books) (mem (st.party i).books (st.party i).notes) i x) :
    Leaves (fun y => Good y.2 f) (acts H a s streams st i x) := by
  have q := c.fine i
  have k : Keeps (side H a s streams st i) fun x => Calm (st.party i).mind x.1 :=
    ⟨fun x y m o => leaves_map.2 (leaves_mono (rules_calm H a s i _ y.1 m) fun _ => o.trans), fun _ _ _ _ _ => id,
      fun _ _ _ _ _ o => leaves_ite (leaves_map.2 (leaves_all (fun _ => o) _)) o, fun _ _ _ _ => id,
      fun _ _ _ _ o => leaves_map.2 (leaves_all (fun _ => o) _)⟩
  refine leaves_map.2 (leaves_mono (front_kept _ _ _ _ k q.tags (.refl _) p) fun y o => ?_)
  have g := c.put (p := { st.party i with mind := y.2.2.1, notes := (st.party i).notes.after i y.2.1 })
    ⟨q.salts, q.owns, q.passed, fun b e => q.waits b (o.2 b e), o.1⟩
  exact ⟨g.apart, g.fine⟩
theorem ends_good (c : Good st f) {b : ℕ} {B : J.Book} (w : (st.party i).mind.joined b = some true)
    (e : (st.party i).books[b]? = some B) {out} (o : ∀ o, out = some o → ∃ y, First f B.rid (o.digest, y)) (t : Low J h) :
    Post (ends H a s st i b B out) t fun y t' => Good y f ∧ t'.2 = t.2 := by
  have q := c.fine i
  have l : b < (st.party i).books.length := (List.getElem?_eq_some_iff.1 e).1
  refine post_still (quiet_bind (quiet_foldlM (fun _ _ => (still_rules ..).map) _ _) fun _ => trivial) (leaves_seq.2 ?_)
  rw [List.foldlM_cons]
  refine leaves_seq.2 (leaves_map.2 (leaves_mono (leaves_and (rules_calm H a s i _ _ (x := .verdict i b out.isSome) trivial)
    (rules_verdict H a s i _ _ _ (q.waits b w).1 w (by simpa using l))) fun y k => ?_))
  refine leaves_mono (rules_fold H a s i _ y.2 _ ?_) fun m k' =>
    c.put (q.set (B' := { B with out := out }) w e rfl rfl o (k.1.trans k') fun e' => nomatch k.2.symm.trans (k' _ e'))
  cases out
  exacts [nofun, unused_mild i _ _ _]
/-- An account calls its oracle only, and keeps tasks and refused attempts. -/
theorem account_still {Q : Type} {R : Q → Type} {o : Q → Bool} {ask : (z : J.Hash) → Prog Q R z.Ans} (k : ∀ z, (ask z).Calls o 0) (pk books n j l)
    {prove} (k' : ∀ g S, (prove g S).Calls o 0) : (account ask pk books n j l prove).Calls o 0 ∧
      Leaves (fun y => y.2.tasks = n.tasks ∧ y.2.ended = n.ended) (account ask pk books n j l prove) := by
  unfold account
  refine ⟨.ite (quiet_bind (k _) fun g => ?_) trivial, leaves_ite (leaves_seq.2 (leaves_all (fun g => ?_) _)) ⟨rfl, rfl⟩⟩
  · split
    · trivial
    refine quiet_bind (k' ..) fun t => ?_
    cases t
    exacts [trivial, quiet_bind (k _) fun _ => trivial]
  · split
    · exact ⟨rfl, rfl⟩
    refine leaves_seq.2 (leaves_all (fun t => ?_) _)
    cases t
    exacts [⟨rfl, rfl⟩, leaves_seq.2 (leaves_all (fun _ => ⟨rfl, rfl⟩) _)]

theorem byDigest_some {books : List J.Book} {g : G.Dg} {n : ℕ} (e : byDigest books g = some n) :
    ∃ B, books[n]? = some B ∧ B.out.map (J.digest ·.digest) = some g := by
  obtain ⟨l, q, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
  exact ⟨_, List.getElem?_eq_getElem l, by simpa using q⟩
theorem own_found {books : List J.Book} {n : Notes (G := G)} {r : G.Named} {x : Request Γ} {z : List G.Lay} (e : own books r = some x) (g : G.Dg) :
    Tagged (Has books) ((mem (ρ := noRule) books n).first x z g) := by
  simp only [own, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨as, ha, gs, -, rfl⟩ := e
  intro m l
  have l' : m < as.length := l _ _ rfl
  obtain ⟨y, q⟩ := mapM_mem ha _ (List.getElem_mem l')
  obtain ⟨b, q, q'⟩ := Option.map_eq_some_iff.1 q
  obtain ⟨B, m', d⟩ := byDigest_some q
  refine ⟨B, List.mem_of_getElem? m', ?_⟩
  simp only [Mem.first, List.getElem?_eq_getElem l', Option.map_some, Option.getD_some, Mem.tag, mem]
  rw [show as[m] = (b, y.2.val) from q'.symm, m', Option.bind_some, d]
  rfl
end ExactSeeds.Robust.Join.Proof.Label
