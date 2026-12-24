import Refine.Serac.Proof.Book.Base
/-! # A step that changes the flight of one attempt -/
noncomputable section
namespace Refine.Serac.Model
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open _root_.MoulinCores (Book Call Act Item Hold Request Program Phase Code Counts Name Split)
open Refine.NunatakCores (Ident Stand out block atCore)
open Common (Bytes)
variable {π : MoulinCores.Profile} {η : Naming π} {sh : key.Share} {j : π.Party} {C : Finset π.Party} {N : Counts} {B B' : Book π}
  {m m' : Memory Flying} {w : Option (ℕ × order.Order)} {i : ℕ} {a : Opened Flying} {x x' : Flying}

/-- Attempt i takes the flight x. -/
def flown (m : Memory Flying) (i : ℕ) (x : Flying) : Memory Flying :=
  { m with attempts := m.attempts.modify i fun a => { a with flight := some x } }
/-- The book keeps its key, its requests and the status of all. -/
def Still (B B' : Book π) : Prop := B'.key = B.key ∧ B'.keyed = B.keyed ∧ B'.requests = B.requests ∧ B'.status = B.status

theorem key_inj (t : m.Apart) {a b : Opened Flying} (ha : a ∈ m.attempts) (hb : b ∈ m.attempts) (e : a.key = b.key) : a = b :=
  List.inj_on_of_nodup_map t.2.2.2.1 ha hb e
theorem flown_keys : (flown m i x).keys = m.keys := by
  refine List.ext_getElem? fun k => ?_
  simp only [flown, Memory.keys, List.getElem?_map, List.getElem?_modify]
  cases m.attempts[k]? <;> simp only [Option.map_none, Option.map_some, Option.map_eq_map]
  split_ifs <;> rfl
theorem mem_flown (t : m.Apart) (e : m.attempts[i]? = some a) {b : Opened Flying} :
    b ∈ (flown m i x).attempts ↔ b = { a with flight := some x } ∨ b ∈ m.attempts ∧ b.key ≠ a.key := by
  have ha := List.mem_of_getElem? e
  have other {k : ℕ} {c : Opened Flying} (hk : m.attempts[k]? = some c) : c.key = a.key ↔ i = k := by
    refine ⟨fun q => ?_, fun q => by subst q; rw [Option.some.inj (hk.symm.trans e)]⟩
    obtain rfl := key_inj t (List.mem_of_getElem? hk) ha q
    have nd : m.attempts.Nodup := List.Nodup.of_map _ t.2.2.2.1
    obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 e
    obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hk
    exact (List.Nodup.getElem_inj_iff nd).1 (e1.trans e2.symm)
  simp only [flown, List.mem_iff_getElem?, List.getElem?_modify]
  constructor
  · rintro ⟨k, hk⟩
    cases hc : m.attempts[k]? with
    | none => simp [hc] at hk
    | some c =>
      by_cases q : i = k
      · subst q
        obtain rfl := Option.some.inj (hc.symm.trans e)
        exact .inl (by simpa [hc] using hk.symm)
      · obtain rfl : c = b := by simpa [hc, q] using hk
        exact .inr ⟨⟨k, hc⟩, fun z => q ((other hc).1 z)⟩
  · rintro (rfl | ⟨⟨k, hk⟩, ne⟩)
    · exact ⟨i, by simp [e]⟩
    · exact ⟨k, by simp [hk, show i ≠ k from fun q => ne ((other hk).2 q)]⟩
theorem find_flown (t : m.Apart) (e : m.attempts[i]? = some a) :
    ((flown m i x).attempts.find? (·.key = a.key)).bind (·.flight) = some x := by
  cases h : (flown m i x).attempts.find? (·.key = a.key) with
  | none => exact absurd (List.find?_eq_none.1 h _ ((mem_flown t e).2 (.inl rfl))) (by simp)
  | some b =>
    rcases (mem_flown t e).1 (List.mem_of_find?_eq_some h) with rfl | ⟨_, ne⟩
    · rfl
    · exact absurd (by simpa using List.find?_some h) ne
theorem find_gone {k : Ident} (h : k ∉ m.keys) : (m.attempts.find? (·.key = k)).bind (·.flight) = none := by
  rw [List.find?_eq_none.2 fun b hb q => h (List.mem_map.2 ⟨b, hb, by simpa using q⟩)]; rfl
/-- The state of an item that is bound to attempt i, and of the other items after its step. -/
theorem hold_own (t : m.Apart) (e : m.attempts[i]? = some a) : hold η sh id m w (.bound a.key) =
    if ∃ f ∈ a.flight, stages sh.group.profile < f.sent then .free else .bound (nameOf η a.key) := by
  have ha := List.mem_of_getElem? e
  refine if_congr ⟨?_, fun h => ⟨a, ha, rfl, h⟩⟩ rfl rfl
  rintro ⟨b, hb, q, h⟩
  exact key_inj t hb ha q ▸ h
theorem hold_flown (t : m.Apart) (e : m.attempts[i]? = some a) (s : Stand) : hold η sh id (flown m i x) w s =
    if s = .bound a.key then (if stages sh.group.profile < x.sent then .free else .bound (nameOf η a.key)) else hold η sh id m w s := by
  cases s with
  | free | locked => simp [hold]
  | bound y =>
    by_cases q : y = a.key
    · subst q
      rw [if_pos rfl]
      refine if_congr ⟨?_, fun h => ⟨_, (mem_flown t e).2 (.inl rfl), rfl, x, rfl, h⟩⟩ rfl rfl
      rintro ⟨b, hb, q, f, hf, h⟩
      rcases (mem_flown t e).1 hb with rfl | ⟨_, ne⟩
      · obtain rfl : x = f := Option.some.inj hf
        exact h
      · exact absurd q ne
    · rw [if_neg (by simpa using q)]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨b, hb, rfl, h⟩
        rcases (mem_flown t e).1 hb with rfl | ⟨hb, _⟩
        · exact absurd rfl q
        · exact ⟨b, hb, rfl, h⟩
      · rintro ⟨b, hb, rfl, h⟩
        exact ⟨b, (mem_flown t e).2 (.inr ⟨hb, q⟩), rfl, h⟩

theorem Still.born (s : Still B B') {g p S} (h : Born η j B g p S) : Born η j B' g p S := by
  unfold Born at *; rwa [s.2.2.1, s.2.2.2]
theorem Still.named (s : Still B B') {y part S} (h : Named η sh j B y part S) : Named η sh j B' y part S := by
  unfold Named at *
  split_ifs at h ⊢
  exacts [s.born h, ⟨s.born h.1, h.2⟩]
theorem Open.same (s : Still B B') (h : Open η sh j id B a) (p : B'.phase j (nameOf η a.key) = B.phase j (nameOf η a.key))
    (r : B'.releases (nameOf η a.key) j = B.releases (nameOf η a.key) j) : Open η sh j id B' a := by
  refine ⟨s.born h.born, ⟨h.names.1, fun part y hy => s.named (h.names.2 part y hy)⟩, s.2.2.1 ▸ h.request, ?_⟩
  have := h.phase
  cases hf : a.flight <;> simp only [hf, Flies] at this ⊢
  · rwa [p]
  · rwa [p, r]
theorem Open.fly (s : Still B B') (h : Open η sh j id B a) (p : Flies η sh j B' (nameOf η a.key) x) :
    Open η sh j id B' { a with flight := some x } :=
  ⟨s.born h.born, ⟨h.names.1, fun part y hy => s.named (h.names.2 part y hy)⟩, s.2.2.1 ▸ h.request, p⟩

/-- The reading after a change of the book and of the attempts. -/
theorem InBook.update (r : InBook η sh j id m w B) (l : List (Opened Flying)) (hk : l.map (·.key) = m.keys) (s : Still B B')
    (opens : ∀ a ∈ l, Open η sh j id B' a)
    (held : ∀ h ∈ m.items, (signersOf h.item).testBit j.val → ∀ y, Stands η sh h y →
      B'.held j y = some (hold η sh id { m with attempts := l } w h.state))
    (kits : ∀ κ ∈ m.kits, B'.held j (.kit (nameOf η κ.1)) = some .free)
    (lock : ∀ y n, B.held j y = some (.locked n) → B'.held j y = some (.locked n)) : InBook η sh j id { m with attempts := l } w B' := by
  have e : ({ m with attempts := l } : Memory Flying).keys = m.keys := hk
  refine ⟨by rw [s.1, s.2.1]; exact r.key, ?_, e ▸ r.bound, r.locked, fun h hh q => ⟨s.named (r.items h hh q).1, held h hh q, (r.items h hh q).2.2⟩,
    fun κ hκ => ⟨s.born (r.kits κ hκ).1, kits κ hκ⟩, fun y hy q => s.born (r.pools y hy q), opens, fun y hy => ?_⟩
  · have := r.apart
    unfold Memory.Apart at this ⊢
    rw [e]; exact this
  · obtain ⟨o, c, k⟩ := r.work y hy
    refine ⟨o, c, fun q => ⟨by rw [s.2.2.1, s.2.2.2]; exact (k q).joined, fun z hz => lock _ _ ((k q).locked z hz),
      fun z hz => ⟨s.named ((k q).named z hz).1, ((k q).named z hz).2⟩, (k q).pool⟩⟩
/-- The same for one flight. The book changes the phase and the release of this attempt alone. -/
theorem InBook.fly (f : Fits η sh j C) (r : InBook η sh j id m w B) (e : m.attempts[i]? = some a) (s : Still B B')
    (phase : ∀ y ≠ nameOf η a.key, B'.phase j y = B.phase j y) (releases : ∀ y ≠ nameOf η a.key, B'.releases y j = B.releases y j)
    (flies : Flies η sh j B' (nameOf η a.key) x)
    (held : ∀ h ∈ m.items, (signersOf h.item).testBit j.val → ∀ y, Stands η sh h y → B'.held j y = some (hold η sh id (flown m i x) w h.state))
    (kits : ∀ κ ∈ m.kits, B'.held j (.kit (nameOf η κ.1)) = some .free)
    (lock : ∀ y n, B.held j y = some (.locked n) → B'.held j y = some (.locked n)) : InBook η sh j id (flown m i x) w B' := by
  refine r.update _ flown_keys s (fun b hb => ?_) held kits lock
  rcases (mem_flown r.apart e).1 hb with rfl | ⟨hb, ne⟩
  · exact (r.attempts a (List.mem_of_getElem? e)).fly s flies
  · have q : nameOf η b.key ≠ nameOf η a.key := fun q => ne (nameOf_inj f.batch q)
    exact (r.attempts b hb).same s (phase _ q) (releases _ q)
/-- A step that leaves all items in the book as they are. -/
theorem InBook.flyStill (f : Fits η sh j C) (r : InBook η sh j id m w B) (e : m.attempts[i]? = some a) (s : Still B B')
    (phase : ∀ y ≠ nameOf η a.key, B'.phase j y = B.phase j y) (releases : B'.releases = B.releases) (held : B'.held = B.held)
    (flies : Flies η sh j B' (nameOf η a.key) x)
    (past : stages sh.group.profile < x.sent ↔ ∃ f ∈ a.flight, stages sh.group.profile < f.sent) : InBook η sh j id (flown m i x) w B' := by
  refine r.fly f e s phase (fun _ _ => by rw [releases]) flies (fun h hh q y hy => ?_) (fun κ hκ => held ▸ (r.kits κ hκ).2) fun _ _ h => held ▸ h
  rw [held, (r.items h hh q).2.1 y hy, hold_flown r.apart e]
  by_cases z : h.state = .bound a.key
  · rw [if_pos z, z, hold_own r.apart e]; exact congrArg some (if_congr past.symm rfl rfl)
  · rw [if_neg z]
/-- A step that erases entries and closes nothing keeps the reading in the same book. -/
theorem InBook.erased (f : Fits η sh j C) (r : InBook η sh j id m w B) (t : Thins m m') (e : m'.keys = m.keys) : InBook η sh j id m' w B := by
  have := r.thin f t
  rwa [e, List.filter_eq_nil_iff.2 (by simp)] at this

/-- The request of an open attempt, and the key. -/
theorem InBook.act (r : InBook η sh j id m w B) (ha : a ∈ m.attempts) : ∃ (k : Common.KeyOnly.Public) (q : Request π), k.pk.encode = bytes sh.group.pk.val ∧
    B.requests[η.batch a.key.1]? = some q ∧ q.crew = η.crew a.signers ∧
    ∀ y, Book.step C N (.act (η.batch a.key.1) y) B = B.act C N k.pk (η.batch a.key.1) q y := by
  obtain ⟨k, hk, e⟩ := r.key.2
  obtain ⟨q, hq, _, c⟩ := (r.attempts a ha).born.2
  exact ⟨k, q, e, hq, c, fun y => by simp only [Book.step, Option.mem_def.1 hk, Option.mem_def.1 hq]⟩
theorem takes_one {P : Book π → Prop} {y : Call π} : Takes C N [y] B P ↔ Always (fun r => Accepted y r.1 ∧ P r.2) (Book.step C N y B) := Iff.rfl

end Refine.Serac.Model
