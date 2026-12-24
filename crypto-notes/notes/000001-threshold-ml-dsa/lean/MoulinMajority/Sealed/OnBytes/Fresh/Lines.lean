import MoulinMajority.Sealed.OnBytes.Fresh.Statement
import MoulinMajority.Sealed.OnBytes.Proof.GuardTop
/-! # With no collision, no copy and no repeated draw, the steps of each party lie on one line -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Fresh
open Classical Finset Function Common Common.Threshold Common.Hop Guard
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}

/-- The draws of the starts at machine i. -/
def sources (w : Log (layered D)) (i : Party G) : List Source := w.events.filterMap fun
  | .step j _ (.inr (.start _ _ s _)) _ _ => if j = i then some s else none
  | _ => none
/-- A copy onto itself is a refusal. -/
def Unhit (w : Log (layered D)) : Prop := (∀ i run p p' y notes, .step i run (.inr (.copy p p')) y notes ∈ w.events → p = p') ∧ ∀ i, (sources w i).Nodup
variable {g : Tbl G} {i : Party G} {s : Mid G} {l : Shares G} {a : Proc G}
def Post (g : Tbl G) (i : Party G) (p : Steps G α) (s : Mid G) (Q : α → Mid G → Prop) : Prop := Q (runs g false false i p s).1 (runs g false false i p s).2
theorem Post.bind {p : Steps G α} {f : α → Steps G β} {Q Q'} (h : Post g i p s Q) (h' : ∀ a s', s.seen ⊆ s'.seen → Q a s' → Post g i (f a) s' Q') :
    Post g i (p >>= f) s Q' := by unfold Post; rw [runs_bind]; exact h' _ _ (runs_seen ..) h
theorem Post.of {p : Steps G α} {P : α → Prop} (h : Leaves P p) : Post g i p s fun a _ => P a := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask x k ih => unfold Post; rw [runs_ask]; exact ih _ (h _)
theorem post_hash (x : Hashed G) : Post g i (want (.hash x)) s fun y s' => (.inl x, y) ∈ s'.seen := List.mem_cons_self ..
theorem Post.any {p : Steps G α} : Post g i p s fun _ _ => True := trivial
theorem Post.mono {p : Steps G α} {Q Q' : α → Mid G → Prop} (h : Post g i p s Q) (u : ∀ a s', s.seen ⊆ s'.seen → Q a s' → Q' a s') : Post g i p s Q' :=
  u _ _ (runs_seen ..) h
theorem leaves_inner {c old new k x} {P : Memory G → Prop} (h : Leaves (fun y => P y.2) (Sessions.step D.level i l c a.memory k x)) :
    Leaves (fun y => P y.2) (a.inner i D l c old new k x) := by
  refine Rule.leaves_bind (Guard.leaves_via h _) fun y u => ?_
  dsimp only; split
  · split_ifs
    exacts [Rule.leaves_bind (Rule.leaves_true _) fun _ _ => u, u]
  · exact u
theorem depth_ne : a.depth ≠ 0 ↔ a.memory.batch.isSome := by unfold Proc.depth; split_ifs with h <;> simp [h]
/-- The identifier is the hash of the parts and of a row of nonces that holds the nonce of the process. -/
def Rooted (s : Mid G) (i : Party G) (a : Proc G) : Prop := ∃ nonces : Party G → Dig, nonces i = a.nonce ∧
  (.inl (.rid a.t ⟨only a.t.parties nonces, a.parts, (a.t.parties.sort (· ≤ ·)).map nonces⟩), a.rid) ∈ s.seen
/-- What a step keeps of a process. -/
def Same (a b : Proc G) : Prop := b.t = a.t ∧ b.source = a.source ∧ b.nonce = a.nonce ∧ b.parts = a.parts
def Goes (i : Party G) (a : Proc G) (y : Option (Word G × Proc G)) (s : Mid G) : Prop := ∀ b ∈ y, Same a b.2 ∧
  (a.depth ≠ 0 → b.2.depth ≠ 0 ∧ b.2.rid = a.rid) ∧ (a.depth = 0 → b.2.depth ≠ 0 → Rooted s i b.2)
theorem post_take (h : Sane a.memory) (armed x) : Post g i (a.take i D l armed x) s (Goes i a) := by
  have late {p : Steps G (Option (Word G × Proc G))} (b : a.memory.batch.isSome)
      (u : Leaves (fun y => ∀ z ∈ y, Same a z.2 ∧ z.2.memory.batch.isSome ∧ z.2.rid = a.rid) p) : Post g i p s (Goes i a) :=
    (Post.of u).mono fun y _ _ v z m => ⟨(v z m).1, fun _ => ⟨depth_ne.2 (v z m).2.1, (v z m).2.2⟩, fun c => (depth_ne.2 b c).elim⟩
  have no : Post g i (pure none : Steps G (Option (Word G × Proc G))) s (Goes i a) := nofun
  have drop {s} (w) : Post g i (a.drop w) s (Goes i a) := fun _ e => by cases e; exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun c => ⟨c, rfl⟩, fun c c' => (c' c).elim⟩
  unfold Proc.take
  split
  · exact no
  cases x with
  | first nonces list =>
    dsimp only; split
    swap; · exact no
    rename_i d
    refine Post.any.bind fun _ _ _ _ => ?_
    split
    · exact drop _
    rename_i c
    refine (post_hash _).bind fun rid _ _ u₁ => Post.any.bind fun th _ e₂ _ => Post.any.bind fun y _ e₃ _ =>
      Post.any.bind fun _ _ e₄ _ => Post.any.bind fun _ _ e₅ _ => Post.any.bind fun _ _ e₆ _ b e => ?_
    cases e
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun v => (v d).elim, fun _ _ => ⟨nonces, not_not.1 fun v => c (.inr v), e₆ (e₅ (e₄ (e₃ (e₂ u₁))))⟩⟩
  | reply r handed tags sum list own =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have b := h.waits w
    refine late b (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_)
    split
    · exact fun _ e => by cases e; exact ⟨⟨rfl, rfl, rfl, rfl⟩, b, rfl⟩
    have rest (ok : Bool) : Leaves (fun y : Option (Word G × Proc G) => ∀ z ∈ y, Same a z.2 ∧ z.2.memory.batch.isSome ∧ z.2.rid = a.rid)
        (if ¬ ok ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r { list with of := only (taggers a.t a.depth) list }))
        let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent b => do
          let last := i ∉ a.t.signers ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing : Steps G _) := by
      split
      · exact fun _ e => by cases e; exact ⟨⟨rfl, rfl, rfl, rfl⟩, b, rfl⟩
      rename_i q
      have q : r.request.1 = [] := by by_contra c; exact q (.inr c)
      refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind
        (leaves_inner (P := fun m => m.batch.isSome) (leaves_imp (leaves_reply _ _ _ _ h w q handed tags) fun _ u => u.2.1)) fun y u => ?_
      dsimp only
      split
      · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ _ e => by cases e; exact ⟨⟨rfl, rfl, rfl, rfl⟩, u, rfl⟩
      · exact fun _ e => by cases e; exact ⟨⟨rfl, rfl, rfl, rfl⟩, u, rfl⟩
      · split <;> exact fun _ e => by cases e; exact ⟨⟨rfl, rfl, rfl, rfl⟩, u, rfl⟩
    dsimp only
    split
    · exact rest _
    · cases sum
      · exact rest false
      · exact Rule.leaves_bind (Rule.leaves_true _) fun ok _ => rest ok
  | handed marks =>
    dsimp only; split
    exacts [Post.any.bind fun _ _ _ _ => drop _, no]
  | stop =>
    dsimp only; split
    swap; · exact no
    unfold Proc.stop; split
    exacts [no, Post.any.bind fun _ _ _ _ => Post.any.bind fun _ _ _ _ => Post.any.bind fun _ _ _ _ => drop _]
  | sign k r =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have b : a.memory.batch.isSome := h.after 0 (by have := w.1; unfold ready at this; cases e : a.memory.phases 0 <;> simp_all)
    unfold Proc.sign; split
    swap; · exact no
    refine late b (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind
      (leaves_inner (P := fun m => m.batch = a.memory.batch) (leaves_imp (leaves_phase _ _ _ _ h k _) fun _ u => u.2.1)) fun y u z e => ?_)
    split at e <;> cases e
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, u ▸ b, rfl⟩
  | online k x tags =>
    dsimp only; unfold Proc.online; split
    swap; · exact no
    rename_i q
    split
    swap; · exact no
    have b := h.after _ (by rw [q]; rfl)
    refine late b (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind
      (leaves_inner (P := fun m => m.batch = a.memory.batch) (leaves_imp (leaves_phase _ _ _ _ h k _) fun _ u => u.2.1)) fun y u z e => ?_)
    cases e
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, u ▸ b, rfl⟩
  | drop =>
    dsimp only; split
    exacts [drop _, no]
  | spoil k =>
    intro b e
    obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun c => ⟨c, rfl⟩, fun c c' => (c' c).elim⟩
  | pass => exact no

/-- A process of machine i: it is a party of its task, its nonce and its identifier are in the log of hashes, and its draw is among L. -/
structure Born (s : Mid G) (i : Party G) (L : List Source) (a : Proc G) : Prop where
  (party : i ∈ a.t.parties) (nonce : (.inr (i, a.source), a.nonce) ∈ s.seen) (drawn : a.source ∈ L) (rooted : a.depth ≠ 0 → Rooted s i a)
theorem Born.mono {L L' s'} (h : Born s i L a) (u : s.seen ⊆ s'.seen) (v : L ⊆ L') : Born s' i L' a :=
  ⟨h.1, u h.2, v h.3, fun c => let ⟨n, e, m⟩ := h.4 c; ⟨n, e, u m⟩⟩
theorem same_source [Naming G] {L} {b : Proc G} (A : s.Apart) (ha : Born s i L a) (hb : Born s i L b) (na : Naming.task a.parts = some a.t) (nb : Naming.task b.parts = some b.t)
    (da : a.depth ≠ 0) (db : b.depth ≠ 0) (e : a.rid = b.rid) : a.source = b.source := by
  obtain ⟨n, en, m⟩ := ha.rooted da; obtain ⟨n', en', m'⟩ := hb.rooted db
  rw [← e] at m'
  obtain ⟨e₁, e₂⟩ : a.parts = b.parts ∧ (a.t.parties.sort (· ≤ ·)).map n = (b.t.parties.sort (· ≤ ·)).map n' := Raw.rid.inj (raw_eq A m m')
  have t : a.t = b.t := Option.some.inj (na.symm.trans ((congrArg Naming.task e₁).trans nb))
  rw [← t] at e₂
  have := List.map_inj_left.1 e₂ i ((mem_sort _).2 ha.party)
  exact (Prod.mk.inj (Sum.inr.inj (A _ ha.nonce _ hb.nonce (en.symm.trans (this.trans en'))))).2
/-- What holds of the processes and the record of machine i, where L lists its draws and E its steps under identifiers. -/
structure Lined (s : Mid G) (i : Party G) (d : Desk G V) (L : List Source) (E : List (Dig × ℕ)) (clean : Prop) : Prop where
  born : ∀ p, ∀ a ∈ d.procs p, Born s i L a
  older : ∀ y ∈ E, ∃ p, ∃ a ∈ d.procs p, a.depth ≠ 0 ∧ a.rid = y.1 ∧ y.2 < a.age
  apart : clean → ∀ p p', ∀ a ∈ d.procs p, ∀ b ∈ d.procs p', a.source = b.source → p = p'
  line : clean → s.Apart → E.Nodup
theorem Lined.mono {d : Desk G V} {L L' E c c' s'} (h : Lined s i d L E c) (u : s.seen ⊆ s'.seen) (v : L ⊆ L') (w : c' → c) : Lined s' i d L' E c' :=
  ⟨fun p a m => (h.1 p a m).mono u v, h.2, fun x => h.3 (w x), fun x A => h.4 (w x) (raw_mono A u)⟩
def said (y : Said G) : List (Dig × ℕ) := y.2.toList.map (·.2)
theorem post_give [Naming G] {d : Desk G V} {L E c} (h : Lined s i d L E c) (hp : ∀ p, ∀ a ∈ d.procs p, Sane a.memory ∧ Naming.task a.parts = some a.t) (p x) :
    Post g i (d.give i D l p x) s fun y s' => Lined s' i y.2 L (said y.1 ++ E) c := by
  unfold Desk.give; split
  swap; · exact h
  rename_i a e
  refine (post_take (hp p a e).1 _ _).bind fun y s' u v => ?_
  have h := h.mono u (List.Subset.refl _) id
  split
  swap; · exact h
  rename_i w b
  obtain ⟨⟨t, so, no, pa⟩, up, first⟩ := v _ rfl
  dsimp only at t so no pa up first
  let b' : Proc G := { b with age := if b.depth = 0 then 0 else a.age + 1 }
  have ba := h.born p a e
  have bb : Born s' i L b' := ⟨t ▸ ba.1, by show (Sum.inr (i, b.source), b.nonce) ∈ s'.seen; rw [so, no]; exact ba.2, so ▸ ba.3, fun c => by
    by_cases z : a.depth = 0
    · exact first z c
    · obtain ⟨n, en, m⟩ := ba.4 z
      exact ⟨n, en.trans no.symm, by show (Sum.inl (Hashed.rid b.t ⟨only b.t.parties n, b.parts, (b.t.parties.sort (· ≤ ·)).map n⟩), b.rid) ∈ s'.seen; rw [t, pa, (up z).2]; exact m⟩⟩
  have at' {q z} (m : z ∈ update d.procs p (some b') q) : q = p ∧ z = b' ∨ q ≠ p ∧ z ∈ d.procs q := by
    by_cases c : q = p
    · subst c; rw [update_self] at m; cases m; exact .inl ⟨rfl, rfl⟩
    · rw [update_of_ne c] at m; exact .inr ⟨c, m⟩
  show Lined s' i { d with procs := update d.procs p (some b') } L (said (w, if b.depth = 0 then none else some (b.t, b.rid, a.age)) ++ E) c
  refine ⟨fun q z m => (at' m).elim (fun c => c.2 ▸ bb) fun c => h.born q z c.2, fun y m => ?_, fun x q q' z m z' m' es => ?_, fun x A => ?_⟩
  · rcases List.mem_append.1 m with m | m
    · by_cases z : b.depth = 0 <;> simp only [said, z, if_true, if_false, Option.toList, List.map_nil, List.map_cons, List.mem_singleton, List.not_mem_nil] at m
      subst m
      exact ⟨p, b', by simp, z, rfl, by simp [b', z]⟩
    · obtain ⟨q, z, mz, d₁, d₂, d₃⟩ := h.older y m
      by_cases c : q = p
      · subst c; cases e.symm.trans mz
        exact ⟨q, b', by simp, (up d₁).1, (up d₁).2.trans d₂, by simp only [b', if_neg (up d₁).1]; omega⟩
      · exact ⟨q, z, by simpa only [update_of_ne c] using mz, d₁, d₂, d₃⟩
  · rcases at' m with ⟨e₁, e₂⟩ | ⟨c, m₁⟩ <;> rcases at' m' with ⟨e₃, e₄⟩ | ⟨c', m₂⟩
    exacts [e₁.trans e₃.symm, e₁.trans (h.apart x _ _ a e z' m₂ (so.symm.trans ((e₂ ▸ rfl : b.source = z.source).trans es))),
      (h.apart x _ _ z m₁ a e (es.trans ((e₄ ▸ rfl : z'.source = b.source).trans so))).trans e₃.symm, h.apart x _ _ z m₁ z' m₂ es]
  · by_cases z : b.depth = 0 <;> simp only [said, z, if_true, if_false, Option.toList, List.map_nil, List.map_cons, List.nil_append, List.singleton_append]
    · exact h.line x A
    refine List.nodup_cons.2 ⟨fun m => ?_, h.line x A⟩
    obtain ⟨q, o, mo, d₁, d₂, d₃⟩ := h.older _ m
    have := same_source A (h.born q o mo) bb (hp q o mo).2 (by show Naming.task b.parts = some b.t; rw [pa, t]; exact (hp p a e).2) d₁ z d₂
    cases h.apart x q p o mo a e (this.trans so)
    cases e.symm.trans mo
    exact lt_irrefl _ d₃
def drawn : Command (types G V) ⊕ Order G V → List Source | .inr (.start _ _ s _) => [s] | _ => []
theorem post_desk [Naming G] {d : Desk G V} {L E c c'} (h : Lined s i d L E c) (hp : ∀ p, ∀ a ∈ d.procs p, Sane a.memory ∧ Naming.task a.parts = some a.t) (x)
    (back : c' → c) (new : c' → (drawn x ++ L).Nodup) (copy : c' → ∀ p p', x = .inr (.copy p p') → p = p') :
    Post g i (d.step i D l x) s fun y s' => Lined s' i y.2 (drawn x ++ L) (said y.1 ++ E) c' := by
  have h' := h.mono (List.Subset.refl _) (List.subset_append_right (drawn x) L) back
  unfold Desk.step
  split
  · exact ⟨h'.1, h'.2, h'.3, h'.4⟩
  · exact h'
  · rename_i p t so parts
    split
    swap; · exact h'
    rename_i k
    refine Post.bind (p := want (.nonce so)) (Q := fun y s' => (.inr (i, so), y) ∈ s'.seen) (List.mem_cons_self ..) fun u s' e m => ?_
    have h₁ := h'.mono e (List.Subset.refl _) id
    let b : Proc G := { t := t, source := so, nonce := u, parts := parts }
    have at' {q z} (m : z ∈ update d.procs p (some b) q) : q = p ∧ z = b ∨ q ≠ p ∧ z ∈ d.procs q := by
      by_cases c : q = p
      · subst c; rw [update_self] at m; cases m; exact .inl ⟨rfl, rfl⟩
      · rw [update_of_ne c] at m; exact .inr ⟨c, m⟩
    have fresh (x : c') {q z} (m : z ∈ d.procs q) : z.source ≠ so := fun e => (List.nodup_cons.1 (new x)).1 (e ▸ (h.born q z m).drawn)
    show Lined s' i { d with procs := update d.procs p (some b) } _ E c'
    refine ⟨fun q z mz => (at' mz).elim (fun c => c.2 ▸ ⟨k.2.1.2.2.1, m, List.mem_cons_self .., fun v => (v rfl).elim⟩) fun c => h₁.born q z c.2, fun y my => ?_,
      fun x q q' z mz z' mz' es => ?_, h₁.line⟩
    · obtain ⟨q, z, mz, r⟩ := h₁.older y my
      exact ⟨q, z, (update_of_ne (a := q) (a' := p) (fun c => by rw [c, k.1] at mz; cases mz) (some b) d.procs).trans mz, r⟩
    · rcases at' mz with ⟨e₁, e₂⟩ | ⟨c, m₁⟩ <;> rcases at' mz' with ⟨e₃, e₄⟩ | ⟨c', m₂⟩
      exacts [e₁.trans e₃.symm, (fresh x m₂ (es.symm.trans (e₂ ▸ rfl))).elim, (fresh x m₁ (es.trans (e₄ ▸ rfl))).elim, h₁.apart x _ _ z m₁ z' m₂ es]
  · rename_i p p'
    show Lined s i (if _ then _ else _) _ _ _
    split
    swap; · exact h'
    rename_i k
    have at' {q z} (m : z ∈ update d.procs p' (d.procs p) q) : q = p' ∧ z ∈ d.procs p ∨ q ≠ p' ∧ z ∈ d.procs q := by
      by_cases c : q = p'
      · subst c; rw [update_self] at m; exact .inl ⟨rfl, m⟩
      · rw [update_of_ne c] at m; exact .inr ⟨c, m⟩
    refine ⟨fun q z mz => (at' mz).elim (fun c => h'.born _ z c.2) fun c => h'.born q z c.2, fun y my => ?_, fun x => ?_, h'.line⟩
    · obtain ⟨q, z, mz, r⟩ := h'.older y my
      exact ⟨q, z, (update_of_ne (a := q) (a' := p') (fun c => by rw [c, k] at mz; cases mz) (d.procs p) d.procs).trans mz, r⟩
    · cases copy x p p' rfl
      simpa only [update_eq_self] using h'.apart x
  · exact post_give h' hp _ _
  · rename_i p y
    exact Post.any.bind fun x s₀ e _ => (post_give (h'.mono e (List.Subset.refl _) id) hp p x).bind fun z _ _ u => u

/-- The steps of machine i under identifiers. -/
def steps (w : Log (layered D)) (i : Party G) : List (Dig × ℕ) := w.events.flatMap fun | .step j _ _ y _ => if j = i then said y else [] | _ => []
theorem ages_nodup {w : Log (layered D)} (h : (steps w i).Nodup) (rid) : (ages w i rid).Nodup := by
  have : ages w i rid = ((steps w i).filter (·.1 = rid)).map (·.2) := by
    unfold ages steps
    induction w.events with
    | nil => rfl
    | cons e l ih =>
      rw [List.flatMap_cons, List.filter_append, List.map_append, ← ih]
      rcases e with ⟨j, _, _, ⟨_, _ | ⟨t, x, n⟩⟩, _⟩ | _
      · simp [said]
      · by_cases c : j = i <;> by_cases c' : x = rid <;> simp [said, c, c']
      · simp
  rw [this]
  exact (h.filter _).map_on fun x mx y my e => Prod.ext ((of_decide_eq_true (List.mem_filter.1 mx).2).trans (of_decide_eq_true (List.mem_filter.1 my).2).symm) e
def Inv' (s : Seats D × Mid G) : Prop := Guard.Inv s ∧ ∀ i, Lined s.2 i (s.1.desk i) (sources s.1.log i) (steps s.1.log i) (Unhit s.1.log)
theorem inv_step (x) {s : Seats D × Mid G} (h : Inv' s) : Inv' (replied g false x s).2 := by
  rcases x with (_ | _) | ⟨j, run, x⟩ | _ | ⟨_, x⟩
  · exact h
  · exact h
  rotate_left
  · exact h
  · exact x.elim
  simp only [replied]
  split
  swap; · exact h
  let := naming (D := D) s.1.recs
  obtain ⟨e, p, -⟩ := fine_desk (g := g) (D := D) (l := mine s.1.recs j) h.1.1 (h.1.2 j) (fun _ => by rw [mine_pub]; rfl) x
  set y := runs g false false j ((s.1.desk j).step j D (mine s.1.recs j) x) s.2
  let w := s.1.log.add (.step j run x y.1.1 [])
  have so (k) : sources w k = (if j = k then drawn x else []) ++ sources s.1.log k := by
    rcases x with _ | _ | _ | _ | _ <;> by_cases c : j = k <;> simp [w, sources, Log.add, drawn, c]
  have back (u : Unhit w) : Unhit s.1.log := ⟨fun _ _ _ _ _ _ m => u.1 _ _ _ _ _ _ (.tail _ m), fun k => (so k ▸ u.2 k).of_append_right⟩
  refine ⟨⟨e.fair h.1.1, fun k => ?_⟩, fun k => ?_⟩
  · by_cases c : k = j
    · subst c; simpa only [update_self] using p
    · simp only [update_of_ne c]; exact fun q a m => (h.1.2 k q a m).mono e
  · show Lined y.2 k (update s.1.desk j y.1.2 k) (sources w k) (steps w k) (Unhit w)
    rw [so, show steps w k = (if j = k then said y.1.1 else []) ++ steps s.1.log k from rfl]
    by_cases c : j = k
    · subst c
      rw [update_self, if_pos rfl, if_pos rfl]
      exact post_desk (h.2 j) (fun q a m => ⟨(h.1.2 j q a m).sane, (h.1.2 j q a m).named⟩) x back (fun u => by simpa only [so, if_true] using u.2 j)
        fun u q q' e => u.1 j run q q' y.1.1 [] (by rw [← e]; exact List.mem_cons_self ..)
    · rw [update_of_ne (Ne.symm c), if_neg c, if_neg c]
      exact (h.2 k).mono e.seen (List.Subset.refl _) back
/-- The verdict: no copy, no repeated draw, and a fork. -/
def hit (D : Form G V) (_ : α) (s : Seats D) : X Bool := pure (decide (Unhit s.log ∧ Forks s.log))
theorem logged_zero (A : Threshold.Adversary (layered D) α) : (logged G).chance ((worldBy D (hit D)).run A) ≤ 0 := by
  have := countable_below (G := G)
  rw [logged, staged, world_on', chance_on]
  refine le_of_eq (ENNReal.toReal_eq_zero_iff _ |>.2 (.inl (le_antisymm ?_ zero_le)))
  have keep (g : Tbl G) (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) : ∀ s, Inv' s →
      ∀ r ∈ (fixed g (p.serve (Law.nest moving' (mid false false)) s)).support, Inv' r.2 := by
    induction p with
    | ret a => exact fun c s z m => by cases (PMF.mem_support_pure_iff ..).1 m; exact s
    | draw q k ih => exact fun c s z m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b c s z m
    | ask x k ih =>
      intro c s z m
      obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 (Hop.fixed_bind .. ▸ m :)
      rw [nest_eq, PMF.mem_support_pure_iff] at my
      exact ih _ _ (my ▸ inv_step x s) z m
  refine le_trans (lazy_le (belowLaw G) _ (pure false) (pure false) 0 0 fun g => le_of_eq_of_le ((PMF.apply_eq_zero_iff _ _).2 fun m => ?_) zero_le) (by simp [lazy_pure])
  rw [play, fixed_bind] at m
  obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  rw [fixed_bind] at m
  obtain ⟨r, mr, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  have first : Inv' y.2 := by
    have fine : Leaves (fun y : Start D × Seats D × Mid G => y.2.2.formed = [] ∧ y.2.1.desk = (fun _ => {}) ∧ ∀ e ∈ y.2.1.log.events, ∃ i, e = .corrupt i)
        (((fun K => ((), ({ keys := K } : Mid G))) <$> sample (unif (Keys G))) >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (opening' D).serve (mid false false) y.2) := by
      refine Rule.leaves_bind (P := fun y : Unit × Mid G => y.2.formed = []) (fun _ => by exact rfl) fun y e => Rule.leaves_bind
        (P := fun r => r.2 = y.2 ∧ r.1.2.desk = (fun _ => {}) ∧ ∀ e ∈ r.1.2.log.events, ∃ i, e = .corrupt i) ?_ fun r u => ⟨by rw [show _ = y.2 from u.1, e], u.2⟩
      exact leaves_both (mute_opening.serve _).2 (leaves_served (P := fun r : Start D × Seats D => r.2.desk = (fun _ => {}) ∧ ∀ e ∈ r.2.log.events, ∃ i, e = .corrupt i)
        (Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ =>
          by exact ⟨rfl, fun e m => let ⟨i, _, q⟩ := List.mem_map.1 m; ⟨i, q.symm⟩⟩) _ _)
    obtain ⟨u₁, u₂, u₃⟩ := leaves_fixed fine y my
    refine ⟨⟨fun _ m => (by rw [u₁] at m; cases m), fun i => by rw [u₂]; exact nofun⟩, fun i => ?_⟩
    rw [show steps y.2.1.log i = [] from List.flatMap_eq_nil_iff.2 fun e m => by obtain ⟨_, rfl⟩ := u₃ e m; rfl, u₂]
    exact ⟨nofun, nofun, fun _ _ _ => nofun, fun _ _ => List.nodup_nil⟩
  have last := keep g _ _ first r mr
  have e := (PMF.mem_support_pure_iff ..).1 (show true ∈ (PMF.pure (decide (Unhit r.2.1.log ∧ Forks r.2.1.log) && decide (true = true → r.2.2.Apart))).support from m)
  obtain ⟨e₁, e₂⟩ := Bool.and_eq_true_iff.1 e.symm
  obtain ⟨u, j, rid, n⟩ := of_decide_eq_true e₁
  exact n (ages_nodup ((last.2 j).line u (of_decide_eq_true e₂ rfl)) rid)
end MoulinMajority.Sealed.OnBytes.Fresh
