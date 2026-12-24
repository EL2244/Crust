import Graupel.Moves.Proof.RareReads
/-! # What holds along every run of the stores on hidden keys -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type}

/-- The events in a ledger. -/
def events (l : List (Mark L CT)) : List (Event L CT) := l.filterMap fun | .event y => some y | _ => none
theorem mem_events {l : List (Mark L CT)} {e} : e ∈ events l ↔ .event e ∈ l := by
  simp only [events, List.mem_filterMap]
  exact ⟨fun ⟨a, m, z⟩ => by cases a <;> cases z; exact m, fun m => ⟨_, m, rfl⟩⟩
/-- Two capsules that were sent take two places, and give each number of a request one machine. -/
def Apart (s : Seat L) (r : ℕ) (me k : Number) (tid : Digest) (d s' : Seat L) (r' : ℕ) (me' k' : Number) (tid' : Digest) (d' : Seat L) : Prop :=
  (s', r', k') ≠ (s, r, k) ∧ (tid' = tid → ∀ a ∈ [(me, s), (k, d)], ∀ b ∈ [(me', s'), (k', d')], a.1 = b.1 → a.2 = b.2)
/-- What holds of the mark e beside the marks t before it. -/
structure Past (t : List (Mark L CT)) (e : Mark L CT) : Prop where
  shut : ∀ h k x, e.Claims h k x → Shut t h
  known : ∀ h k x, e = .event (.used h k x false) → ¬ Shut t h
  shape : ∀ h k x, e.Uses h k x → (Sealed h ↔ Paired x) ∧ (Coined x → ∃ s, h = .hk s)
  sealed : ∀ c a b k x, e.Uses (.capsule c a b) k x → (∃ k', .event (.wrapped c k' a b true) ∈ t) ∧ (.odd ∉ t → sentIn x = some c)
  wrapped : ∀ c k a b u, e = .event (.wrapped c k a b u) → .fell a ∉ t ∧ (u ↔ .fell b ∉ t)
  aimed : ∀ s r me k tid d, e = .aimed s r me k tid d → .odd ∉ t → me ≠ k ∧ d ≠ s ∧
    ∀ s' r' me' k' tid' d', .aimed s' r' me' k' tid' d' ∈ t → Apart s r me k tid d s' r' me' k' tid' d'
/-- What holds of the stores and the ledger, for the ML-KEM keys κ and at most Q reads of the public table. -/
structure Sane (κ : Pairs L kem) (Q : ℕ) (ρ : Room L) (s : St L kem) : Prop where
  log : events s.2 = s.1.log
  fell : ∀ a, .fell a ∈ s.2 ↔ a ∈ s.1.fallen
  fallen : ∀ a, a ∈ s.1.fallen ↔ a ∈ ρ.C
  keys : s.1.keys = publics κ
  dk : ∀ a, (s.1.ring a).dk = (κ a.1 a.2).2
  first : ∀ a, (s.1.start a).dk = (s.1.ring a).dk ∧ (s.1.start a).hk = (s.1.ring a).hk ∧ (s.1.start a).sent = (fun _ _ => none) ∧
    (s.1.start a).made = fun _ _ => 0
  blank : ¬ ρ.b → s.1.ring = s.1.start ∧ s.1.origin = (fun _ => none) ∧ s.1.dest = (fun _ _ _ => none) ∧ s.1.link = (fun _ _ _ => none) ∧
    ∀ e ∈ s.2, (∃ k x, e = .event (.asked k x)) ∨ (∃ a, e = .fell a) ∨ ∃ r, e = .joined r
  sent : ∀ a r k y, (s.1.ring a).sent r k = some y → ∃ me tid d, .aimed a r me k tid d ∈ s.2 ∧
    (s.1.dest a r k = some d ∧ .wrapped y.1 y.2 a d true ∈ s.1.log ∨ s.1.dest a r k = none ∧ d ∈ s.1.fallen)
  link : ∀ a r k h, s.1.link a r k = some h → ∃ tid lo hi b, h = .link tid lo hi a b ∨ h = .link tid lo hi b a
  kept : ∀ a k h r, .kept a k h r ∈ s.2 → k = (s.1.ring a).hk ∧ s.1.origin a ≠ none
  origin : ∀ a o, s.1.origin a = some o → ∃ r, .kept a (s.1.ring a).hk o.2.1 r ∈ s.2
  past : ∀ e t, e :: t <:+ s.2 → Past t e
  asked : s.1.log.countP isAsked + ρ.q + 128 * ρ.m ≤ Q
variable {κ : Pairs L kem} {Q : ℕ} {ρ : Room L} {s : St L kem}
theorem Sane.start (κ : Pairs L kem) (f q m n) : Sane κ (q + 128 * m) (.first L q m n) (start κ f, []) :=
  ⟨rfl, by simp [Rare.start, Vault.first], by simp [Rare.start, Vault.first, Room.first], rfl, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl, nofun⟩, nofun, nofun, nofun, nofun, fun _ _ i => by simp at i, by simp [Rare.start, Vault.first, Room.first]⟩
theorem Sane.mem (a : Sane κ Q ρ s) {e} : .event e ∈ s.2 ↔ e ∈ s.1.log := a.log ▸ mem_events.symm
theorem Sane.hidden (a : Sane κ Q ρ s) {h} : s.1.Hidden h ↔ Shut s.2 h := and_congr (a.fell _).not.symm (a.fell _).not.symm
/-- A mark of the ledger with the marks before it. -/
theorem Sane.of_mem (a : Sane κ Q ρ s) {e} (m : e ∈ s.2) : ∃ t, e :: t <:+ s.2 ∧ Past t e :=
  let ⟨p, t, z⟩ := List.append_of_mem m; ⟨t, ⟨p, z.symm⟩, a.past e t ⟨p, z.symm⟩⟩
theorem Apart.symm {s : Seat L} {r me k tid d s' r' me' k' tid' d'} (a : Apart s r me k tid d s' r' me' k' tid' d') :
    Apart s' r' me' k' tid' d' s r me k tid d := ⟨a.1.symm, fun z x i y j o => (a.2 z.symm y j x i o.symm).symm⟩
/-- With no odd call, two capsules that were sent are the same or apart. -/
theorem Sane.seated (a : Sane κ Q ρ s) {l} (i : l <:+ s.2) (o : .odd ∉ l) {b r me k tid d b' r' me' k' tid' d'}
    (m : .aimed b r me k tid d ∈ l) (m' : .aimed b' r' me' k' tid' d' ∈ l) : me ≠ k ∧ d ≠ b ∧
    ((b', r', me', k', tid', d') = (b, r, me, k, tid, d) ∨ Apart b r me k tid d b' r' me' k' tid' d') := by
  induction l with
  | nil => cases m
  | cons e l ih =>
    have o' : .odd ∉ l := fun z => o (List.mem_cons_of_mem _ z)
    have i' := (List.suffix_cons e l).trans i
    have p := (a.past e l i).aimed
    rcases List.mem_cons.1 m with u | m <;> rcases List.mem_cons.1 m' with u' | m'
    · have := p _ _ _ _ _ _ u.symm o'; cases u.trans u'.symm; exact ⟨this.1, this.2.1, .inl rfl⟩
    · have := p _ _ _ _ _ _ u.symm o'; exact ⟨this.1, this.2.1, .inr (this.2.2 _ _ _ _ _ _ m')⟩
    · obtain ⟨t, j, z⟩ := List.append_of_mem m
      have := (a.past _ j (z ▸ (List.suffix_append ..) |>.trans i')).aimed _ _ _ _ _ _ rfl fun y => o' (z ▸ by simp [y])
      exact ⟨this.1, this.2.1, .inr ((p _ _ _ _ _ _ u'.symm o').2.2 _ _ _ _ _ _ m).symm⟩
    · exact ih i' o' m m'

/-! ## One step -/
/-- Each mark meets Past. -/
def Fine (l : List (Mark L CT)) : Prop := ∀ e t, e :: t <:+ l → Past t e
theorem Fine.cons {l : List (Mark L CT)} {e} (a : Fine l) (b : Past l e) : Fine (e :: l) := fun e' t i =>
  (List.suffix_cons_iff.1 i).elim (fun z => by cases z; exact b) (a e' t)
theorem Fine.append {n l : List (Mark L CT)} (a : Fine l) (b : ∀ e ∈ n, ∀ t, l ⊆ t → (∀ m ∈ t, m ∈ n ∨ m ∈ l) → Past t e) : Fine (n ++ l) := by
  induction n with
  | nil => exact a
  | cons e n ih =>
    exact (ih fun e j t u v => b e (List.mem_cons_of_mem _ j) t u fun m k => (v m k).imp_left (List.mem_cons_of_mem _)).cons
      (b e List.mem_cons_self _ (List.subset_append_right ..) fun m j => (List.mem_append.1 j).imp_left (List.mem_cons_of_mem _))
/-- Marks of which Past asks nothing. -/
def Plain : Mark L CT → Prop | .event (.used ..) | .event (.wrapped ..) | .kept .. | .aimed .. => False | _ => True
theorem Past.plain {t} {e : Mark L CT} (p : Plain e) : Past t e := by
  have c {h k x} (z : e.Claims h k x) : False := by unfold Mark.Claims at z; split at z; exacts [p, p, z]
  have u {h k x} (z : e.Uses h k x) : False := z.elim c fun z => by subst z; exact p
  exact ⟨fun _ _ _ z => (c z).elim, fun _ _ _ z => by subst z; exact p.elim, fun _ _ _ z => (u z).elim, fun _ _ _ _ _ z => (u z).elim,
    fun _ _ _ _ _ z => by subst z; exact p.elim, fun _ _ _ _ _ _ z => by subst z; exact p.elim⟩
theorem uses_used {h h' : Label L CT} {k k' x x' b} (z : (Mark.event (.used h k x b)).Uses h' k' x') : h' = h ∧ k' = k ∧ x' = x := by
  rcases z with z | z
  · cases b; exacts [z.elim, ⟨z.1.symm, z.2.1.symm, z.2.2.symm⟩]
  · cases z; exact ⟨rfl, rfl, rfl⟩
theorem Past.used {t} {h : Label L CT} {k x b} (a : b = true ↔ Shut t h) (c : (Sealed h ↔ Paired x) ∧ (Coined x → ∃ s, h = .hk s))
    (d : ∀ c a b, h = .capsule c a b → (∃ k', .event (.wrapped c k' a b true) ∈ t) ∧ (.odd ∉ t → sentIn x = some c)) :
    Past t (.event (.used h k x b)) :=
  ⟨fun _ _ _ z => by cases b; exacts [z.elim, z.1 ▸ a.1 rfl], fun _ _ _ z => by cases z; exact fun o => (nomatch a.2 o),
    fun _ _ _ z => by obtain ⟨rfl, -, rfl⟩ := uses_used z; exact c, fun _ _ _ _ _ z => by obtain ⟨e, -, rfl⟩ := uses_used z; exact d _ _ _ e.symm,
    nofun, nofun⟩
variable (F : Prims E L kem.CT) (g : Table L kem) {x : Door L kem}
theorem mem_warned {l} {v : Vault L kem} {e} (m : e ∈ warned l v x) : ∃ s ek y, x = .key s ek y ∧
    (e = .odd ∨ ∃ r me fresh k tid d, y = .send r me fresh k tid d ∧ e = .aimed s r me k tid d) := by
  rcases x with ⟨s, ek, y⟩ | _ | _ | _ | _ <;> try cases m
  refine ⟨s, ek, y, rfl, ?_⟩
  rcases List.mem_append.1 m with m | m
  · split at m; exacts [.inr ⟨_, _, _, _, _, _, rfl, List.mem_singleton.1 m⟩, nomatch m]
  · split at m; exacts [.inl (List.mem_singleton.1 m), nomatch m]
theorem mem_noted {v v' : Vault L kem} {y e} (m : e ∈ noted F v v' x y) : (∃ a share, x = .fall a share ∧ e = .fell a) ∨
    (∃ s ek r rid handle share N, x = .key s ek (.keep r rid handle share N) ∧ ∃ c, e = .kept s (v.ring s).hk handle c) ∨
    Plain e ∧ (∀ a, e ≠ .fell a) ∧ ∀ z, e ≠ .event z := by
  unfold noted at m
  split at m
  case h_4 =>
    rcases List.mem_cons.1 m with m | m
    · exact .inr (.inl ⟨_, _, _, _, _, _, _, rfl, _, m⟩)
    · split at m; exacts [by cases List.mem_singleton.1 m; exact .inr (.inr ⟨trivial, nofun, nofun⟩), nomatch m]
  case h_5 => split at m; exacts [by cases List.mem_singleton.1 m; exact .inr (.inr ⟨trivial, nofun, nofun⟩), nomatch m]
  case h_7 => exact .inl ⟨_, _, rfl, List.mem_singleton.1 m⟩
  case h_8 => cases m
  case h_3 | h_6 => cases List.mem_singleton.1 m; exact .inr (.inr ⟨trivial, nofun, nofun⟩)
  all_goals
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m)
    exact .inr (.inr ⟨trivial, nofun, nofun⟩)
theorem events_added : events (added F g x s) = news F g .own x s.1 := by
  have a {n : List (Mark L kem.CT)} (h : ∀ e ∈ n, ∀ z, e ≠ .event z) : events n = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun z m => h _ (mem_events.1 m) z rfl
  have b : events (added F g x s) = events (noted F s.1 (turn F g .own x s.1).2 x (turn F g .own x s.1).1) ++
      events ((news F g .own x s.1).map .event) ++ events (warned s.2 s.1 x) := by simp only [added, events, List.filterMap_append]
  rw [b, a fun e m => ?_, a (n := warned ..) fun e m => ?_]
  · simp [events, List.filterMap_map, Function.comp_def]
  · obtain ⟨_, _, _, -, rfl | ⟨_, _, _, _, _, _, -, rfl⟩⟩ := mem_warned m <;> nofun
  · rcases mem_noted F m with ⟨_, _, -, rfl⟩ | ⟨_, _, _, _, _, _, _, -, _, rfl⟩ | z; exacts [nofun, nofun, z.2.2]
theorem fell_added {a} : .fell a ∈ added F g x s ↔ ∃ share, x = .fall a share := by
  refine ⟨fun m => ?_, by rintro ⟨_, rfl⟩; exact List.mem_cons_self⟩
  simp only [added, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at m
  rcases m with m | m
  · rcases mem_noted F m with ⟨_, _, z, ⟨⟩⟩ | ⟨_, _, _, _, _, _, _, -, _, ⟨⟩⟩ | z; exacts [⟨_, z⟩, absurd rfl (z.2.1 a)]
  · obtain ⟨_, _, _, -, z | ⟨_, _, _, _, _, _, -, z⟩⟩ := mem_warned m <;> cases z
theorem kept_added {a k h r} (m : .kept a k h r ∈ added F g x s) :
    k = (s.1.ring a).hk ∧ ∃ ek n rid share N, x = .key a ek (.keep n rid h share N) := by
  simp only [added, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at m
  rcases m with m | m
  · rcases mem_noted F m with ⟨_, _, -, ⟨⟩⟩ | ⟨_, _, _, _, _, _, _, z, _, ⟨⟩⟩ | z; exacts [⟨rfl, _, _, _, _, _, z⟩, z.1.elim]
  · obtain ⟨_, _, _, -, z | ⟨_, _, _, _, _, _, -, z⟩⟩ := mem_warned m <;> cases z
section
variable (w : Caps L kem) (v : Vault L kem) (b : Seat L) (ek : Seat L → kem.EK) (y : KeyCall L kem.CT)
theorem turn_key : let v' := (turn F g w (.key b ek y) v).2
    v'.keys = v.keys ∧ v'.start = v.start ∧ v'.fallen = v.fallen ∧ v'.inner = v.inner ∧ v'.ring = update v.ring b (ringed F g w v b ek y) := by
  cases y <;> simp only [turn, Vault.after] <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem ringed_keys : (ringed F g w v b ek y).dk = (v.ring b).dk ∧ (ringed F g w v b ek y).hk = (v.ring b).hk := by
  cases y <;> simp only [ringed, and_self]
  cases (v.ring b).sent _ _ <;> exact ⟨rfl, rfl⟩
theorem turn_fallen (x) (a) : a ∈ (turn F g w x v).2.fallen ↔ a ∈ v.fallen ∨ ∃ share, x = .fall a share := by
  rcases x with _ | _ | _ | _ | _
  · simp [(turn_key ..).2.2.1]
  · simp [turn, more]
  · simp [turn, or_comm, eq_comm]
  all_goals simp [turn, Vault.join]
end
theorem mem_put {β : Type} {f : ℕ → Number → Option β} {r r' k k' v y} (z : put f r k v r' k' = some y) :
    (r', k') = (r, k) ∧ v = some y ∨ (r', k') ≠ (r, k) ∧ f r' k' = some y := by
  unfold put at z
  by_cases a : r' = r
  · subst a
    by_cases c : k' = k
    · subst c; exact .inl ⟨rfl, by simpa using z⟩
    · exact .inr ⟨fun e => c (Prod.mk.inj e).2, by simpa [c] using z⟩
  · exact .inr ⟨fun e => a (Prod.mk.inj e).1, by simpa [a] using z⟩
theorem put_ne {β : Type} {f : ℕ → Number → β} {r r' k k' v} (n : (r', k') ≠ (r, k)) : put f r k v r' k' = f r' k' := by
  unfold put
  by_cases a : r' = r
  · subst a; simp [show k' ≠ k from fun c => n (c ▸ rfl)]
  · simp [a]
/-- The name and the input of each read fit. -/
theorem Sane.reads (a : Sane κ Q ρ s) {b ek y r h} (m : r ∈ reads F g .own s.1 b y) (i : s.1.label b r.1 = some h) :
    ((Sealed h ↔ Paired r.2.2) ∧ (Coined r.2.2 → ∃ s, h = .hk s)) ∧ ∀ c a' b', h = .capsule c a' b' →
      (∃ k, .wrapped c k a' b' true ∈ s.1.log) ∧ (.odd ∉ warned s.2 s.1 (.key b ek y) ++ s.2 → sentIn r.2.2 = some c) := by
  have held {j h} (i : s.1.label b (.held j) = some h) : ¬ Sealed h := by
    simp only [Vault.label, Option.some.injEq] at i; subst i; split <;> exact id
  have made {r k h} (i : s.1.label b (.made r k) = some h) : ¬ Sealed h := by
    obtain ⟨_, _, _, _, rfl | rfl⟩ := a.link _ _ _ _ i <;> exact id
  have coin {me h} (i : s.1.label b (coinAt b me) = some h) : ¬ Sealed h := by
    unfold coinAt at i; split at i; exacts [held i, by cases i; exact id]
  have ref {r h} (i : s.1.label b (refAt r) = some h) : ¬ Sealed h := by cases r; exacts [held i, made i]
  have out {x : PrfIn kem.CT} {P : _ → _ → _ → Prop} (n : ¬ Sealed h) (p : ¬ Paired x) (c : Coined x → ∃ s, h = .hk s) :
      ((Sealed h ↔ Paired x) ∧ (Coined x → ∃ s, h = .hk s)) ∧ ∀ c a' b', h = .capsule c a' b' → P c a' b' :=
    ⟨⟨iff_of_false n p, c⟩, fun _ _ _ z => absurd (z ▸ trivial) n⟩
  rcases y with _ | _ | _ | ⟨n, me, k, tid, got⟩ | _ | _ | _ | _ <;> simp only [Rare.reads] at m
  case link =>
    cases z : (s.1.ring b).sent n k <;> simp only [z, Option.elim, List.mem_cons, List.not_mem_nil, or_false] at m
    obtain ⟨me', tid', d, j, u⟩ := a.sent _ _ _ _ z
    rcases m with rfl | rfl
    · obtain ⟨_, _, rfl, i'⟩ := got_spec i
      refine ⟨⟨iff_of_true trivial trivial, nofun⟩, fun _ _ _ e => ?_⟩
      cases e
      refine ⟨⟨_, i'⟩, fun o => ?_⟩
      have o' : ¬ Odd s.2 s.1 b (.link n me k tid got) := fun p => o (by simp [warned, p])
      simp only [Odd, z, Option.isSome_some, true_and, not_forall, not_not] at o'
      have := (a.seated (List.suffix_refl _) (fun p => o (List.mem_append_right _ p)) o'.choose_spec o'.choose_spec).1
      rcases lt_or_gt_of_ne this with p | p <;> simp [sentIn, half, p, p.not_gt]
    · obtain ⟨d', i', rfl⟩ := Option.map_eq_some_iff.1 i
      refine ⟨⟨iff_of_true trivial trivial, nofun⟩, fun _ _ _ e => ?_⟩
      cases e
      rcases u with u | u <;> rw [u.1] at i' <;> cases i'
      exact ⟨⟨_, u.2⟩, fun _ => by by_cases p : me < k <;> simp [sentIn, half, p]⟩
  case keep =>
    rcases List.mem_cons.1 m with rfl | m
    · cases i; exact out id id fun _ => ⟨_, rfl⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact out (made i) id nofun
  all_goals
    obtain rfl := List.mem_singleton.1 m
    first | exact out (held i) id nofun | exact out (made i) id nofun | exact out (coin i) id nofun | exact out (ref i) id nofun
theorem Sane.fine (a : Sane κ Q ρ s) (o : ρ.Lets x) : Fine (added F g x s ++ s.2) := by
  have fw {c} : .fell c ∉ warned s.2 s.1 x := fun m => by obtain ⟨_, _, _, -, z | ⟨_, _, _, _, _, _, -, z⟩⟩ := mem_warned m <;> cases z
  have fe {t c} (u : warned s.2 s.1 x ++ s.2 ⊆ t) (v : ∀ m ∈ t, m ∈ (news F g .own x s.1).map .event ∨ m ∈ warned s.2 s.1 x ++ s.2) :
      .fell c ∈ t ↔ c ∈ s.1.fallen :=
    ⟨fun m => (a.fell c).1 (by simpa [fw] using v _ m), fun m => u (List.mem_append_right _ ((a.fell c).2 m))⟩
  have hb {b ek y} (z : x = .key b ek y) : b ∉ s.1.fallen := by subst z; exact mt (a.fallen b).1 o.1
  rw [added, List.append_assoc, List.append_assoc]
  refine Fine.append (Fine.append ?_ fun e m t u v => ?_) fun e m t u v => ?_
  · rcases x with ⟨b, ek, y⟩ | _ | _ | _ | _ <;> try exact a.past
    have base : Fine ((if Odd s.2 s.1 b y then [.odd] else []) ++ s.2) := Fine.append a.past fun e m t _ _ => .plain (by
      split at m; exacts [List.mem_singleton.1 m ▸ trivial, nomatch m])
    rcases y with _ | _ | ⟨r, me, fresh, k, tid, d⟩ | _ | _ | _ | _ | _ <;> try exact base
    refine base.cons ?_
    refine ⟨nofun, nofun, fun _ _ _ z => z.elim nofun nofun, fun _ _ _ _ _ z => z.elim nofun nofun, nofun, fun _ _ _ _ _ _ z p => ?_⟩
    cases z
    have q : ¬ Odd s.2 s.1 b (.send r me fresh k tid d) := fun q => p (by simp [q])
    simp only [Odd, not_or, not_exists, not_and] at q
    refine ⟨q.2.1, q.2.2.1, fun s' r' me' k' tid' d' i => ?_⟩
    have := q.2.2.2 s' r' me' k' tid' d' (by simpa [apply_ite (Mark.aimed s' r' me' k' tid' d' ∈ ·)] using i)
    exact ⟨this.1, fun e x i y j z => not_not.1 (this.2 e x i y j z)⟩
  · obtain ⟨e, m', rfl⟩ := List.mem_map.1 m
    clear m; rename' m' => m
    have sh {h} : s.1.Hidden h ↔ Shut t h := and_congr (fe u v).not.symm (fe u v).not.symm
    rcases x with ⟨b, ek, y⟩ | _ | ⟨b, share⟩ | _ | _
    · rw [news_key] at m
      rcases List.mem_append.1 m with m | m
      · cases y <;> simp only [closing, List.mem_singleton, List.not_mem_nil] at m <;> subst m
        · exact ⟨nofun, nofun, fun _ _ _ z => z.elim nofun nofun, fun _ _ _ _ _ z => z.elim nofun nofun,
            fun _ _ _ _ _ z => by cases z; exact ⟨mt (fe u v).1 (hb rfl), by simp [fe u v]⟩, nofun⟩
        · exact .plain trivial
      · obtain ⟨r, i, m⟩ := List.mem_flatMap.1 m
        rcases mem_marks m with ⟨rfl, -⟩ | ⟨h, j, m⟩
        · exact .plain trivial
        have z := a.reads F g (ek := ek) i j
        have y (c a' b') (e) : (∃ k', .event (.wrapped c k' a' b' true) ∈ t) ∧ (.odd ∉ t → sentIn r.2.2 = some c) :=
          (z.2 c a' b' e).imp (.imp fun _ p => u (List.mem_append_right _ (a.mem.2 p))) fun p q => p fun q' => q (u q')
        rcases m with ⟨rfl, p, -⟩ | ⟨rfl, p⟩
        · exact .used (iff_of_true rfl (sh.1 p)) z.1 y
        · exact .used (iff_of_false nofun (mt sh.2 p)) z.1 y
    · cases List.mem_singleton.1 m; exact .plain trivial
    · simp only [news] at m
      cases z : s.1.origin b <;> simp only [z, Option.elim, List.mem_singleton, List.not_mem_nil] at m
      subst m
      have : b ∉ s.1.fallen := mt (a.fallen b).1 o.1
      exact .used (iff_of_true rfl (sh.1 ⟨this, this⟩)) ⟨.rfl, fun _ => ⟨_, rfl⟩⟩ nofun
    all_goals cases m
  · rcases mem_noted F m with ⟨_, _, -, rfl⟩ | ⟨b, ek, _, _, _, _, _, z, _, rfl⟩ | z
    · exact .plain trivial
    · have : .fell b ∉ t := fun p => by
        rcases v _ p with p | p
        · obtain ⟨_, q⟩ := (fell_added F g (s := s)).1 (List.mem_append_left _ (List.mem_append_left _ p)); cases z.symm.trans q
        · exact hb z ((fe (List.subset_append_right ..) fun _ => List.mem_append.1).1 p)
      have u {h : Label L kem.CT} {k x k' c d} (y : (Mark.kept b k' c d).Uses h k x) : h = .hk b ∧ k' = k ∧ x = .coinKey c d :=
        y.resolve_right nofun
      exact ⟨fun _ _ _ y => y.1 ▸ ⟨this, this⟩, nofun, fun _ _ _ y => (u y).1 ▸ (u y).2.2 ▸ ⟨.rfl, fun _ => ⟨_, rfl⟩⟩,
        fun _ _ _ _ _ y => (nomatch (u y).1), nofun, nofun⟩
    · exact .plain z.1
theorem Sane.step (a : Sane κ Q ρ s) {x : Door L kem} (o : ρ.Lets x) : Sane κ Q (ρ.next x) (step F g x s).2 := by
  have up {e} (m : e ∈ s.2) : e ∈ added F g x s ++ s.2 := List.mem_append_right _ m
  have ul {e} (m : e ∈ s.1.log) : e ∈ (turn F g .own x s.1).2.log := turn_log .. ▸ List.mem_append_right _ m
  have ring (b) : ((turn F g .own x s.1).2.ring b).dk = (s.1.ring b).dk ∧ ((turn F g .own x s.1).2.ring b).hk = (s.1.ring b).hk := by
    rcases x with ⟨c, _, _⟩ | _ | _ | _ | _ <;> try exact ⟨rfl, rfl⟩
    · rw [(turn_key ..).2.2.2.2]
      by_cases e : b = c
      · subst e; rw [update_self]; exact ringed_keys ..
      · rw [update_of_ne e]; exact ⟨rfl, rfl⟩
    · exact ⟨(a.first b).1, (a.first b).2.1⟩
  have origin (b) : (turn F g .own x s.1).2.origin b = s.1.origin b ∨ ∃ ek r rid h share N, x = .key b ek (.keep r rid h share N) ∧
      (turn F g .own x s.1).2.origin b = some (rid, h, N) := by
    rcases x with ⟨c, _, y⟩ | _ | _ | _ | _ <;> try exact .inl rfl
    cases y <;> simp only [turn, Vault.after] <;> try exact .inl rfl
    · split <;> exact .inl rfl
    · by_cases e : b = c
      · subst e; exact .inr ⟨_, _, _, _, _, _, rfl, update_self ..⟩
      · exact .inl (update_of_ne e ..)
  refine ⟨?_, fun b => ?_, fun b => ?_, ?_, fun b => (ring b).1.trans (a.dk b), fun b => ?_, fun n => ?_, fun b r k y z => ?_,
    fun b r k h z => ?_, fun b k h r m => ?_, fun b c z => ?_, a.fine F g o, ?_⟩ <;> dsimp only [Rare.step] at *
  · rw [turn_log, ← events_added, ← a.log]; exact List.filterMap_append
  · rw [List.mem_append, fell_added, turn_fallen, a.fell, or_comm]
  · rw [turn_fallen, a.fallen]; cases x <;> simp [Room.next, or_comm, eq_comm]
  · rcases x with _ | _ | _ | _ | _; exacts [(turn_key ..).1.trans a.keys, a.keys, a.keys, a.keys, a.keys]
  · rw [(ring b).1, (ring b).2]
    rcases x with _ | _ | _ | _ | _; exacts [by rw [(turn_key ..).2.1]; exact a.first b, a.first b, a.first b, a.first b, a.first b]
  · rcases x with _ | _ | ⟨b, _⟩ | _ | _ <;> first | exact absurd rfl n | skip
    all_goals
      obtain ⟨p, q, u, v, w⟩ := a.blank n
      refine ⟨p, q, u, v, fun e m => (List.mem_append.1 m).elim (fun m => ?_) (w e)⟩
      simp only [added, noted, news, warned, q, Option.elim, List.map_cons, List.map_nil, List.append_nil, List.nil_append,
        List.mem_singleton] at m
      simp [m]
  · have old (u : (s.1.ring b).sent r k = some y) (v : (turn F g .own x s.1).2.dest b r k = s.1.dest b r k) :
        ∃ me tid d, .aimed b r me k tid d ∈ added F g x s ++ s.2 ∧ ((turn F g .own x s.1).2.dest b r k = some d ∧
          .wrapped y.1 y.2 b d true ∈ (turn F g .own x s.1).2.log ∨ (turn F g .own x s.1).2.dest b r k = none ∧ d ∈ (turn F g .own x s.1).2.fallen) :=
      let ⟨me, tid, d, i, j⟩ := a.sent _ _ _ _ u
      ⟨me, tid, d, up i, v ▸ j.imp (.imp_right ul) (.imp_right fun p => (turn_fallen ..).2 (.inl p))⟩
    rcases x with ⟨c, ek, x⟩ | _ | _ | _ | _ <;> try exact old z rfl
    swap; · cases (congrFun₂ (a.first b).2.2.1 r k).symm.trans z
    rw [(turn_key ..).2.2.2.2] at z
    by_cases e : b = c
    swap
    · refine old (update_of_ne e _ s.1.ring ▸ z) ?_
      cases x <;> simp only [turn, Vault.after] <;> first | rfl | (split <;> rfl) | rw [update_of_ne e]
    subst e
    rw [update_self] at z
    rcases x with _ | _ | ⟨r', me, fresh, k', tid, d⟩ | ⟨r', me, k', tid, got⟩ | _ | _ | _ | _ <;> try exact old z rfl
    · rcases mem_put z with ⟨e, z'⟩ | ⟨e, z⟩
      · cases e; cases z'
        refine ⟨me, tid, d, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self), ?_⟩
        by_cases p : d ∈ s.1.fallen <;> simp [turn, Vault.after, put, more, logged, p]
      · exact old z (by simp only [turn, Vault.after, update_self, put_ne e])
    · refine old ?_ (by simp only [turn, Vault.after]; split <;> rfl)
      simp only [ringed] at z
      cases e : (s.1.ring b).sent r' k' <;> simp only [e, Option.elim] at z
      exacts [z, ((mem_put z).resolve_left nofun).2]
  · rcases x with ⟨c, ek, x⟩ | _ | _ | _ | _ <;> try exact a.link _ _ _ _ z
    cases x <;> simp only [turn, Vault.after] at z <;> try exact a.link _ _ _ _ z
    split at z
    swap; · exact a.link _ _ _ _ z
    by_cases e : b = c
    · subst e
      simp only [update_self] at z
      rcases mem_put z with ⟨-, z⟩ | ⟨-, z⟩
      · cases z; split; exacts [⟨_, _, _, _, .inl rfl⟩, ⟨_, _, _, _, .inr rfl⟩]
      · exact a.link _ _ _ _ z
    · simp only [update_of_ne e] at z; exact a.link _ _ _ _ z
  · rw [(ring b).2]
    rcases List.mem_append.1 m with m | m
    · obtain ⟨p, _, _, _, _, _, rfl⟩ := kept_added F g m
      exact ⟨p, by simp [turn, Vault.after]⟩
    · refine (a.kept _ _ _ _ m).imp_right fun p => ?_
      rcases origin b with z | ⟨_, _, _, _, _, _, -, z⟩ <;> simp [z, p]
  · rw [(ring b).2]
    rcases origin b with p | ⟨_, _, _, _, _, _, rfl, p⟩
    · exact (a.origin b c (p ▸ z)).imp fun _ => up
    · cases p.symm.trans z; exact ⟨_, List.mem_cons_self⟩
  · have p := news_asked (F := F) (g := g) (w := .own) (v := s.1) x
    have := a.asked; have := o.2.1; have := o.2.2.1
    rw [turn_log, List.countP_append]
    simp only [Room.next]
    cases z : x.asks <;> simp only [z, Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false] at * <;> omega
end Graupel.Reshare.Moves.Rare
