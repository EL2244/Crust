import ExactSeeds.SlotBatch.Proof.Joined.RelabelRules
import ExactSeeds.SlotBatch.Proof.Joined.RelabelPass
import ExactSeeds.SlotRuns.Proof.BoxHopKeep
/-! # The books of a party follow the passes of the ideal world -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Label
open Classical Finset Function Common Setup
open SlotRuns SlotRuns.Engine
open SlotRuns.Proof.Hop (quiet_bind quiet_foldlM quiet_memory calls_front)
open SeedEngine.Setting (Call)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

variable (J h) in
/-- The table of the oracle of runs, and the state of the ideal world of batches. -/
abbrev Low := ((z : G.Hash) → Option z.Ans) × J.Inner h × Flags J
variable (J h) in
/-- The answers to honest code. -/
def low : (x : J.E.Call ⊕ G.Hash) → Low J h → PMF (Two (Call.Ans J.E) Engine.Hash.Ans x × Low J h) :=
  under (watched J h).answer (keeps G.uniform)
/-- Each result and last state of the code meet `P`. -/
def Post {α : Type} (p : J.Code α) (t : Low J h) (P : α → Low J h → Prop) : Prop := ∀ r ∈ (lawWith (low J h) p t).support, P r.1 r.2

section Post
variable {α β : Type} {p : J.Code α} {t : Low J h}
theorem post_pure {a : α} {P : α → Low J h → Prop} (c : P a t) : Post (pure a) t P := fun _ hr => mem_lawWith_pure.1 hr ▸ c
theorem post_seq {f : α → J.Code β} {P : α → Low J h → Prop} {P' : β → Low J h → Prop} (c : Post p t P)
    (c' : ∀ a t', P a t' → Post (f a) t' P') : Post (p >>= f) t P' := fun r hr =>
  let ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr; c' _ _ (c x hx) r hr
theorem post_map {f : α → β} {P : β → Low J h → Prop} (c : Post p t fun a => P (f a)) : Post (f <$> p) t P := fun _ hr =>
  let ⟨x, hx, e⟩ := mem_lawWith_map.1 hr; e ▸ c x hx
theorem Post.mono {P P' : α → Low J h → Prop} (c : Post p t P) (i : ∀ a t', P a t' → P' a t') : Post p t P' :=
  fun r hr => i _ _ (c r hr)
theorem post_engine {c : J.E.Call} {P : Call.Ans J.E c × J.Inner h × Flags J → Prop} (l : Leaves P (watch c t.2)) :
    Post (engine c) t fun a t' => P (a, t'.2) := by
  intro r hr
  rw [engine, lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  exact watched_leaves t.2 l z (lawWith_call (watched J h).answer c t.2 ▸ hz)
theorem low_oracle (z : G.Hash) : ∀ r ∈ (low J h (.inr z) t).support, r.2.2 = t.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  simp only [keeps] at hy
  split at hy
  · rw [mem_lawWith_pure.1 hy]
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    exact (mem_lawWith_sample.1 hz).2
/-- Code that does not call the engine keeps its state. -/
theorem post_still {P : α → Prop} (q : p.Calls Sum.isLeft 0) (l : Leaves P p) : Post p t fun a t' => P a ∧ t'.2 = t.2 := by
  induction p generalizing t with
  | ret a => exact post_pure ⟨l, rfl⟩
  | draw d k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (q b) (l b) r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rcases x with x | x
    · exact absurd q.1 (by simp)
    · exact low_oracle x y hy ▸ ih y.1 (q.2 y.1) (l y.1) r hb
end Post

/-- The party has passed a batch with the last digest `g`. -/
def Has (books : List J.Book) (g : G.Dg) : Prop := ∃ B ∈ books, B.out.map (J.digest ·.digest) = some g
/-- Each attempt of the view comes from such a batch. -/
def Found (books : List J.Book) (u : G.Sight) : Prop := ∀ a < u.req.attempts.length, Has books (u.seen a).tag.1
theorem found_stable (books : List J.Book) : Stable (Found books) := fun _ _ e e' f a l => e'.1 a ▸ f a (e ▸ l)
/-- The memory of party `i` fits the functionality. -/
structure Fine (C : Finset G.H) (s : J.E.Func) (i : G.H) (p : J.Party) : Prop where
  salts : s.count (J.holder i) = p.salts
  owns : ∀ B ∈ p.books, Owns s (J.holder i) B.run B.rid
  passed : ∀ B ∈ p.books, ∀ o, B.out = some o → ∃ y, First s B.rid (o.digest, y)
  waits : ∀ b, p.mind.joined b = some true → i ∉ C ∧ ∃ B, p.books[b]? = some B ∧ B.out = none
  tags : Open (Found p.books) p.sights
/-- All parties fit it, and last digests are apart. -/
structure Good (C : Finset G.H) (st : J.State) (s : J.E.Func) : Prop where
  apart : Apart s
  fine : ∀ i, Fine C s i (st.party i)

variable {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair} {streams : J.State → G.H → G.Streams} {st : J.State}
  {f f' : J.E.Func} {i : G.H}
theorem Fine.grow {p : J.Party} (c : Fine C f i p) (g : Grows f f') (e : f'.count (J.holder i) = f.count (J.holder i)) :
    Fine C f' i p :=
  ⟨e.trans c.salts, fun B m => g.owns _ _ _ (c.owns B m), fun B m o q => (c.passed B m o q).imp fun _ => g.first _ _, c.waits, c.tags⟩
theorem Good.grow (c : Good C st f) (g : Grows f f') (e : f'.count = f.count) : Good C st f' :=
  ⟨g.apart c.apart, fun i => (c.fine i).grow g (by rw [e])⟩
theorem Good.put (c : Good C st f) {p : J.Party} (q : Fine C f i p) : Good C (st.put i p) f :=
  ⟨c.apart, fun j => by
    by_cases e : j = i
    · subst e; simpa only [State.put, update_self] using q
    · simpa only [State.put, update_of_ne e] using c.fine j⟩

theorem still_rules (reqs x p) : (rules (J := J) H C a s i reqs x p).Calls Sum.isLeft 0 := (quiet_memory ..).map
theorem still_acts (x) : (acts H C a s streams st i x).Calls Sum.isLeft 0 := by
  refine Prog.Calls.map ((calls_front (a := 0) (b := 0) (side := side H C a s streams st i) (hash := fun z => pure (H z))
    (fun y => y.elim) (fun _ => Prog.Calls.call_zero rfl _) (fun _ => trivial) (fun _ _ => still_rules ..) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) _ _).mono ?_)
  unfold SlotRuns.Proof.Hop.cost
  split <;> rfl
theorem acts_good (c : Good C st f) {x} (p : Plain (Found (st.party i).books) (st.party i).mem i x) :
    Leaves (fun y => Good C y.2 f) (acts H C a s streams st i x) := by
  have q := c.fine i
  refine leaves_map.2 (leaves_mono (leaves_and (front_open _ _ _ _ (found_stable _) q.tags p _)
    (front_keeps _ _ _ _ (I := Calm (st.party i).mind) (fun x y m o => leaves_mono (rules_calm H C a s i _ y m) fun _ => o.trans)
      (fun _ _ _ _ => id) (fun _ _ _ _ _ => id) (fun _ _ _ _ _ => id) (fun _ _ _ _ _ => id) p (.refl _))) fun y o => ?_)
  exact c.put ⟨q.salts, q.owns, q.passed, fun b e => q.waits b (o.2 b e), o.1⟩
theorem ends_good (c : Good C st f) {b : ℕ} {B : J.Book} (w : (st.party i).mind.joined b = some true)
    (e : (st.party i).books[b]? = some B) {out} (o : ∀ o, out = some o → ∃ y, First f B.rid (o.digest, y)) (t : Low J h) :
    Post (ends H C a s st i b B out) t fun y t' => Good C y.2 f ∧ t'.2 = t.2 := by
  have q := c.fine i
  obtain ⟨honest, B', e', none⟩ := q.waits b w
  obtain rfl : B = B' := Option.some.inj (e.symm.trans e')
  have l : b < (st.party i).books.length := (List.getElem?_eq_some_iff.1 e).1
  refine post_still (quiet_bind (quiet_foldlM (fun _ _ => (still_rules ..).map) _ _) fun _ => trivial) (leaves_seq.2 ?_)
  rw [List.foldlM_cons]
  refine leaves_seq.2 (leaves_map.2 (leaves_mono (leaves_and (rules_calm H C a s i _ _ (x := .verdict i b out.isSome) trivial)
    (rules_verdict H C a s i _ _ _ honest w (by simpa [Party.mem] using l))) fun y k => ?_))
  refine leaves_mono (rules_fold H C a s i _ y.2 _ ?_) fun m k' => c.put ⟨q.salts, fun B' e' => ?_, fun B' e' => ?_, fun b' e' => ?_,
    fun x u e' n l' => ?_⟩
  · cases out
    exacts [nofun, unused_mild i _ _ _]
  · rcases List.mem_or_eq_of_mem_set e' with e' | rfl
    exacts [q.owns _ e', q.owns B (List.mem_of_getElem? e)]
  · rcases List.mem_or_eq_of_mem_set e' with e' | rfl
    exacts [q.passed _ e', o]
  · have ne : b ≠ b' := by rintro rfl; cases k.2.symm.trans (k' _ e')
    simpa only [List.getElem?_set_ne ne] using q.waits b' (k.1 _ (k' _ e'))
  · obtain ⟨B', m', g⟩ := q.tags x u e' n l'
    obtain ⟨n', e''⟩ := List.getElem?_of_mem m'
    have ne : b ≠ n' := by
      rintro rfl
      obtain rfl := Option.some.inj (e.symm.trans e'')
      rw [none] at g; cases g
    exact ⟨B', List.mem_of_getElem? (by rwa [List.getElem?_set_ne ne]), g⟩

theorem byDigest_some {books : List J.Book} {g : G.Dg} {n : ℕ} (e : byDigest books g = some n) :
    ∃ B, books[n]? = some B ∧ B.out.map (J.digest ·.digest) = some g := by
  obtain ⟨l, q, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e
  exact ⟨_, List.getElem?_eq_getElem l, by simpa using q⟩
theorem mapM_mem {α β : Type} {k : α → Option β} {l : List α} {l' : List β} (e : l.mapM k = some l') :
    ∀ y ∈ l', ∃ x, k x = some y := by
  induction l generalizing l' with
  | nil => obtain rfl : [] = l' := Option.some.inj e; nofun
  | cons x l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, hb, bs, hbs, rfl⟩ := e
    intro y m
    rcases List.mem_cons.1 m with rfl | m
    exacts [⟨x, hb⟩, ih hbs y m]
theorem own_found {p : J.Party} {r : G.Named} {x : RunReq Γ.N} {z : G.Plan} (e : own p.books r = some x) (g : G.Dg) :
    Found p.books (p.mem.first x z g) := by
  simp only [own, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨as, ha, gs, -, rfl⟩ := e
  intro n l
  obtain ⟨y, q⟩ := mapM_mem ha _ (List.getElem_mem l)
  obtain ⟨b, q, q'⟩ := Option.map_eq_some_iff.1 q
  obtain ⟨B, m, d⟩ := byDigest_some q
  refine ⟨B, List.mem_of_getElem? m, ?_⟩
  have l' : n < as.length := l
  simp only [Mem.first, List.getElem?_eq_getElem l', Option.map_some, Option.getD_some, Mem.tag, Party.mem]
  rw [show as[n] = (b, y.2.val) from q'.symm, m, Option.bind_some, d]
  rfl
end ExactSeeds.SlotBatch.Joined.Proof.Label
