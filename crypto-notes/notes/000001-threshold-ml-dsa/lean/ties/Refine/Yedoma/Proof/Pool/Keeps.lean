import Refine.Yedoma.Proof.Pool.Drops
/-! # Each call but pass keeps the invariant -/
namespace Refine.Yedoma.Proof
open Refine.Yedoma Classical List Pool
variable {p : Profile} {P : Pool} {α : Type}

theorem cleared_names (s : P.Sound p) : ((cleared P).parts.map (·.name)).Nodup ∧ ((cleared P).gates.map (·.name)).Nodup ∧
    ((cleared P).attempts.map (·.name)).Nodup :=
  ⟨left_nodup _ (shut_cut s (·.started)).names.1, left_nodup _ s.names.2.1, (shut_cut s (·.started)).names.2.2⟩

theorem closeRun_gates {y : Held Gate} : y ∈ P.closeRun.gates ↔ ∃ x ∈ P.gates, x.state ≠ .spent ∧ y = { x with state := .free } := by
  rw [closeRun_eq]
  simp [mem_release, cleared_gates, and_assoc]

theorem closeRun_sound (s : P.Sound p) : P.closeRun.Sound p := by
  have n := cleared_names s
  rw [closeRun_eq]
  refine ⟨⟨n.1, by simpa using n.2.1, n.2.2⟩, fun y hy => ?_, fun y hy => ?_, fun a ha => ?_⟩
  · obtain ⟨x, hx, -, rfl⟩ := (cleared_parts s).1 hy
    refine ⟨(s.parts x hx).1, fun z e => ?_⟩
    rcases freed_state (P := P) (g := (·.started)) x with ⟨e', no⟩ | ⟨e', -⟩ <;> rw [e'] at e
    · obtain ⟨a, ha, rfl, k⟩ := (s.parts x hx).2 z e
      exact ⟨a, cleared_attempts.2 ⟨ha, fun t => no ⟨a, ha, t, e⟩⟩, rfl, k⟩
    · cases e
  · obtain ⟨x, hx, -, rfl⟩ := closeRun_gates.1 hy
    exact ⟨(s.gates x hx).1, by simp⟩
  · obtain ⟨ha, ns⟩ := cleared_attempts.1 ha
    obtain ⟨f1, f2, f3, k, there⟩ := s.attempts a ha
    have bound : ∀ x ∈ P.parts, x.name = a.kept → x.state = .bound a.name := fun x hx e => (k x hx e).2.resolve_right fun t => ns t.2
    refine ⟨f1, f2, f3, fun y hy e => ?_, .inl ?_⟩
    · obtain ⟨x, hx, -, rfl⟩ := (cleared_parts s).1 hy
      refine ⟨(k x hx e).1, .inl ?_⟩
      rcases freed_state (P := P) (g := (·.started)) x with ⟨e', -⟩ | ⟨-, b, hb, gb, eb⟩
      · rw [e', bound x hx e]
      · rw [bound x hx e] at eb
        exact absurd (same_of_name s.names.2.2 ha hb (State.bound.inj eb) ▸ gb) ns
    · obtain ⟨x, hx, e⟩ := there.resolve_right fun t => ns t.1
      exact ⟨_, (cleared_parts s).2 ⟨x, hx, by simp [bound x hx e], rfl⟩, e⟩

theorem closeRun_keeps (s : P.Sound p) : P.closeRun.Sound p ∧ P.closeRun.size ≤ P.size ∧ (∀ c, P.Locks c → P.closeRun.Locks c) ∧
    (∀ a ∈ P.closeRun.attempts, a.started = false) ∧ (∀ x ∈ P.closeRun.parts, x.state ≠ .spent) ∧
    ∀ x ∈ P.closeRun.gates, x.state = .free := by
  refine ⟨closeRun_sound s, ?_, fun c k a ha => ⟨?_, fun y hy e => ?_⟩, fun a ha => by simpa using (cleared_attempts.1 ha).2,
    fun x hx => (mem_left.1 hx).2, fun x hx => ?_⟩
  · have a := left_length (·.state = .spent) (P.shut (·.started)).parts
    have b := left_length (·.state = .spent) (P.shut (·.started)).gates
    have c := (shut_cut s (·.started)).size
    simp only [size, closeRun, release_length] at c ⊢
    omega
  · obtain ⟨x, hx, e⟩ := (k a ha).1
    exact ⟨_, (cleared_parts s).2 ⟨x, hx, by simp [((k a ha).2 x hx e).1], rfl⟩, e⟩
  · obtain ⟨x, hx, -, rfl⟩ := (cleared_parts s).1 hy
    have := (k a ha).2 x hx e
    rwa [freed_of_not_bound (by simp [this.1])]
  · obtain ⟨z, -, -, rfl⟩ := closeRun_gates.1 hx
    rfl

theorem Hooked.keeps {Q S} (k : Hooked P Q S) (ns : ∀ x ∈ P.parts, S x.name → x.state ≠ .spent) : Q.size ≤ P.size ∧ P.Spares Q := by
  refine ⟨by have := k.length; simp only [size, k.parts, k.gates, length_map]; omega, fun nb => ?_⟩
  have n := mt k.broken.2 (by simp [nb])
  simp only [not_or, not_exists, not_and] at n
  refine ⟨by simpa using n.1, fun a ha st => (k.attempts a).2 ⟨ha, fun t => n.2 a ha t st⟩, fun x hx _ => k.gates ▸ hx, fun x hx st => ?_⟩
  exact k.parts ▸ mem_map.2 ⟨x, hx, if_neg fun t => ns x hx t st⟩

theorem lock_keeps (s : P.Sound p) {o U places} (h : P.admits o U = .ok places) : (∀ i ∈ places, i < P.parts.length) ∧
    (P.lock places).Sound p ∧ (P.lock places).size ≤ P.size ∧ P.Spares (P.lock places) ∧ (P.lock places).Locks o.carried := by
  obtain ⟨serve, inside, k⟩ := admits_ok s h
  have := k.keeps fun x hx ⟨c, hc, e⟩ => by
    obtain ⟨z, hz, n, sv⟩ := serve c hc
    exact same_of_name s.names.1 hz hx (n.trans e) ▸ sv.2.2.2.2
  refine ⟨inside, k.sound s, this.1, this.2, fun c hc => ⟨?_, fun y hy e => ?_⟩⟩
  · obtain ⟨z, hz, n, -⟩ := serve c hc
    exact ⟨_, k.parts ▸ mem_map.2 ⟨z, hz, rfl⟩, by rw [locking_name, n]⟩
  obtain ⟨x, hx, rfl⟩ := mem_map.1 (k.parts ▸ hy)
  obtain ⟨z, hz, n, sv⟩ := serve c hc
  rw [locking_name] at e
  obtain rfl := same_of_name s.names.1 hz hx (n.trans e.symm)
  exact ⟨by rw [locking, if_pos ⟨c, hc, n.symm⟩], by simpa using sv.1⟩

/-- A change at some places, which keeps the name and is the same if made twice. -/
theorem modify_all {f : α → α} (twice : ∀ x, f (f x) = f x) : ∀ (places : List ℕ) (l : List α) (k : ℕ),
    (places.foldl (·.modify · f) l)[k]? = (l[k]?).map fun x => if k ∈ places then f x else x := by
  intro places
  induction places with
  | nil => simp
  | cons i rest ih =>
    intro l k
    rw [foldl_cons, ih, getElem?_modify]
    cases l[k]? with
    | none => rfl
    | some x => by_cases a : i = k <;> by_cases b : k ∈ rest <;> simp [a, b, twice, eq_comm]
theorem mem_modify_all {f : α → α} (twice : ∀ x, f (f x) = f x) {places : List ℕ} {l : List α} {y : α} :
    y ∈ places.foldl (·.modify · f) l ↔ ∃ k x, l[k]? = some x ∧ y = if k ∈ places then f x else x := by
  simp only [mem_iff_getElem?, modify_all twice, Option.map_eq_some_iff]
  exact exists_congr fun k => exists_congr fun x => and_congr_right fun _ => eq_comm
theorem modify_all_map {β : Type} {f : α → α} (twice : ∀ x, f (f x) = f x) {g : α → β} (same : ∀ x, g (f x) = g x) (places : List ℕ)
    (l : List α) : (places.foldl (·.modify · f) l).map g = l.map g := by
  refine List.ext_getElem? fun k => ?_
  rw [getElem?_map, getElem?_map, modify_all twice]
  cases l[k]? <;> simp; split <;> simp [same]

theorem claim_attempts {places locks} {b : Attempt} : b ∈ (P.claim places locks).attempts ↔
    ∃ k a, P.attempts[k]? = some a ∧ b = if k ∈ places then { a with started := true } else a :=
  mem_modify_all (f := fun x : Attempt => { x with started := true }) fun _ => rfl
theorem claim_gates {places locks} {y : Held Gate} : y ∈ (P.claim places locks).gates ↔
    ∃ k x, P.gates[k]? = some x ∧ y = if k ∈ locks then { x with state := .locked } else x :=
  mem_modify_all (f := fun x : Held Gate => { x with state := .locked }) fun _ => rfl

theorem claim_sound (s : P.Sound p) (places locks) : (P.claim places locks).Sound p := by
  refine ⟨⟨s.names.1, ?_, ?_⟩, fun x hx => ⟨(s.parts x hx).1, fun y e => ?_⟩, fun y hy => ?_, fun b hb => ?_⟩
  · exact (modify_all_map (f := fun x : Held Gate => { x with state := .locked }) (fun _ => rfl) (g := (·.name)) (fun _ => rfl) locks _).symm ▸ s.names.2.1
  · exact (modify_all_map (f := fun x : Attempt => { x with started := true }) (fun _ => rfl) (g := (·.name)) (fun _ => rfl) places _).symm ▸ s.names.2.2
  · obtain ⟨a, ha, t, u⟩ := (s.parts x hx).2 y e
    obtain ⟨k, ek⟩ := mem_iff_getElem?.1 ha
    exact ⟨_, claim_attempts.2 ⟨k, a, ek, rfl⟩, by split <;> exact t, by split <;> exact u⟩
  · obtain ⟨k, x, e, rfl⟩ := claim_gates.1 hy
    have := s.gates x (mem_of_getElem? e)
    split
    · exact ⟨this.1, by simp⟩
    · exact this
  · obtain ⟨k, a, e, rfl⟩ := claim_attempts.1 hb
    have := s.attempts a (mem_of_getElem? e)
    split
    · exact ⟨this.1, this.2.1, this.2.2.1, fun x hx t => (this.2.2.2.1 x hx t).imp_right (·.imp_right fun u => ⟨u.1, rfl⟩),
        this.2.2.2.2.imp_right fun u => ⟨rfl, u.2⟩⟩
    · exact this

theorem mem_mark {l : List (Held α)} (n : (l.map (·.name)).Nodup) {i : ℕ} {x y : Held α} (e : l[i]? = some x) (t : State) :
    y ∈ mark l i t ↔ y = { x with state := t } ∨ y ∈ l ∧ y.name ≠ x.name := by
  have hx := mem_of_getElem? e
  rw [mark_eq n e, mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    split
    · rename_i c; exact .inl (by rw [same_of_name n hz hx c])
    · rename_i c; exact .inr ⟨hz, c⟩
  · rintro (rfl | ⟨hy, c⟩)
    · exact ⟨x, hx, if_pos rfl⟩
    · exact ⟨y, hy, if_neg c⟩

theorem spendGate_sound (s : P.Sound p) (i) : (P.spendGate i).Sound p := by
  cases e : P.gates[i]? with
  | none => simpa [spendGate, mark_none e] using s
  | some x =>
    refine ⟨⟨s.names.1, by simpa [spendGate] using s.names.2.1, s.names.2.2⟩, s.parts, fun y hy => ?_, s.attempts⟩
    rcases (mem_mark s.names.2.1 e _).1 hy with rfl | ⟨hy, -⟩
    · exact ⟨(s.gates x (mem_of_getElem? e)).1, by simp⟩
    · exact s.gates y hy

theorem spendPart_keeps (s : P.Sound p) {a} (ha : a ∈ P.attempts) (st : a.started) {i} (f : find P.parts a.kept = some i) :
    (P.spendPart i).Sound p ∧ ∀ c, P.Locks c → (P.spendPart i).Locks c := by
  obtain ⟨x, e, n⟩ := find_some f
  have hx := mem_of_getElem? e
  have mem {y} := mem_mark (y := y) s.names.1 e .spent
  have own := (s.attempts a ha).2.2.2.1 x hx n
  refine ⟨⟨⟨by simpa [spendPart] using s.names.1, s.names.2⟩, fun y hy => ?_, s.gates, fun b hb => ?_⟩, fun c k d hd => ⟨?_, fun y hy t => ?_⟩⟩
  · rcases mem.1 hy with rfl | ⟨hy, -⟩
    · exact ⟨(s.parts x hx).1, by simp⟩
    · exact s.parts y hy
  · obtain ⟨f1, f2, f3, k, there⟩ := s.attempts b hb
    refine ⟨f1, f2, f3, fun y hy t => ?_, there.imp_left fun ⟨z, hz, t⟩ => ?_⟩
    · rcases mem.1 hy with rfl | ⟨hy, -⟩
      · refine ⟨own.1, .inr ⟨rfl, ?_⟩⟩
        rcases (k x hx t).2 with u | u
        · rcases own.2 with v | v
          · exact same_of_name s.names.2.2 ha hb (State.bound.inj (v.symm.trans u)) ▸ st
          · rw [u] at v; cases v.1
        · exact u.2
      · exact k y hy t
    · by_cases c : z.name = x.name
      · exact ⟨_, mem.2 (.inl rfl), c.symm.trans t⟩
      · exact ⟨z, mem.2 (.inr ⟨hz, c⟩), t⟩
  · obtain ⟨z, hz, t⟩ := (k d hd).1
    by_cases c : z.name = x.name
    · exact ⟨_, mem.2 (.inl rfl), c.symm.trans t⟩
    · exact ⟨z, mem.2 (.inr ⟨hz, c⟩), t⟩
  · rcases mem.1 hy with rfl | ⟨hy, -⟩
    · have := ((k d hd).2 x hx t).1
      rcases own.2 with v | v <;> simp [this] at v
    · exact (k d hd).2 y hy t

theorem fail_keeps (s : P.Sound p) : P.fail.Sound p ∧ P.fail.size ≤ P.size ∧ P.Spares P.fail :=
  ⟨(fail_cut s).sound s fun _ _ _ _ t u => by simp [t] at u, (fail_cut s).size, (fail_cut s).spares⟩
theorem dropNamed_keeps (s : P.Sound p) (short) :
    (P.dropNamed short).Sound p ∧ (P.dropNamed short).size ≤ P.size ∧ P.Spares (P.dropNamed short) :=
  ⟨(dropNamed_cut s short).sound s fun _ _ x hx t u => .inr ⟨x, hx, t, u⟩, (dropNamed_cut s short).size, (dropNamed_cut s short).spares⟩
theorem empty_sound : Pool.empty.Sound p := ⟨by simp [empty], by simp [empty], by simp [empty], by simp [empty]⟩
end Refine.Yedoma.Proof
