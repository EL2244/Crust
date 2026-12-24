import Refine.ChainDesk.Proof.EnsuredHeard
import Refine.ChainStreams.Proof.Drawn
/-! # Shelf and room keep their invariants -/
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open Common (Bytes)
open varve (setup.Setup)
open Refine.ChainBoard.Spec (Session Post Place Entry Parties Dig partOf)
set_option linter.unusedSectionVars false

variable {P : Type} [LinearOrder P] {B : ℕ}

theorem foldl_ind {α β : Type} (I : β → Prop) (f : β → α → β) (l : List α) (b : β) (h0 : I b)
    (hs : ∀ b, I b → ∀ a ∈ l, I (f b a)) : I (l.foldl f b) := List.foldlRecOn (motive := I) l f h0 hs

/-- The shelf s' is good, and its streams have at most k more entries than those of s, at the same tick. -/
structure Shelf.Keeps (B k : ℕ) (s s' : Shelf P) : Prop where
  good : s'.Good B
  entries : s'.streams.entries ≤ s.streams.entries + k
  ticks : s'.streams.ticks = s.streams.ticks

namespace Shelf
variable {s : Shelf P}
theorem Keeps.refl (g : s.Good B) : Keeps B 0 s s := ⟨g, le_rfl, rfl⟩
theorem Keeps.trans {a b c : Shelf P} {j k : ℕ} (h : Keeps B j a b) (h' : Keeps B k b c) : Keeps B (j + k) a c :=
  ⟨h'.good, by have := h.entries; have := h'.entries; omega, h'.ticks.trans h.ticks⟩
theorem Keeps.fold {α : Type} (f : Shelf P → α → Shelf P) (l : List α) (g : s.Good B)
    (hs : ∀ t : Shelf P, t.Good B → ∀ a ∈ l, Keeps B 0 t (f t a)) : Keeps B 0 s (l.foldl f s) :=
  foldl_ind (Keeps B 0 s) f l s (.refl g) fun t ht a ha => ht.trans (hs t ht.good a ha)

theorem fresh_good : ({} : Shelf P).Good B := ⟨by simp [Rises], by simp, by simp, Streams.fresh_good⟩
theorem Good.stream (g : s.Good B) (x : Call P) (hx : x.Fits B) (ht : x.isTick = false) :
    Keeps B x.adds s { s with streams := (step s.streams x).1 } := by
  have := step_good g.streams hx
  exact ⟨⟨g.maps, g.short, g.voted, this.1⟩, this.2.1, by simpa [ht] using this.2.2.1⟩

theorem grant_keeps (g : s.Good B) (n S r) : Keeps B 0 s (s.grant n S r) := by
  have a := g.stream (.renew n) trivial rfl
  unfold grant
  dsimp only
  split_ifs
  · exact ⟨⟨⟨g.maps.1, g.maps.2.1.put .., g.maps.2.2⟩, g.short, g.voted, a.good.streams⟩, a.entries, a.ticks⟩
  · exact ⟨⟨⟨g.maps.1, g.maps.2.1.put .., g.maps.2.2⟩, g.short, g.voted, g.streams⟩, le_rfl, rfl⟩
theorem forget_keeps (g : s.Good B) (r e) : Keeps B 0 s (s.forget r e) := by
  have a := g.stream (.forget fun n => (look (s.forget r e).pieces n).isSome) trivial rfl
  exact ⟨⟨⟨g.maps.1.filter _, g.maps.2.1.filter _, g.maps.2.2⟩, fun x hx => g.short x (List.mem_filter.1 hx).1, g.voted,
    a.good.streams⟩, a.entries, a.ticks⟩
theorem change_keeps (g : s.Good B) (n : Name) (f : Piece → Piece) (hb : ∀ x, (f x).bytes = x.bytes)
    (hf : ∀ x, (∀ b ∈ x.fragment, b.length < 2 ^ 32) → ∀ b ∈ (f x).fragment, b.length < 2 ^ 32) :
    Keeps B 0 s (s.change n f) := by
  unfold change
  cases o : look s.pieces n with
  | none => exact .refl g
  | some x =>
    refine ⟨⟨⟨g.maps.1.put .., g.maps.2⟩, fun y hy => ?_, g.voted, g.streams⟩, le_rfl, rfl⟩
    rcases mem_put.1 hy with rfl | ⟨hy, -⟩
    · have := g.short _ (mem_of_look o)
      exact ⟨by simpa [hb] using this.1, hf x this.2⟩
    · exact g.short y hy
theorem renew_keeps (g : s.Good B) (n since) : Keeps B 0 s (s.renew n since) := change_keeps g n _ (fun _ => rfl) fun _ => id
theorem fragment_keeps (g : s.Good B) (n) {b : Bytes} (hb : b.length < 2 ^ 32) : Keeps B 0 s (s.fragment n b) :=
  change_keeps g n _ (fun _ => rfl) fun _ _ c hc => by cases hc; exact hb
theorem short_put (g : s.Good B) (n : Name) {b : Bytes} (hb : b.length < 2 ^ 32) (since : ℕ) :
    ∀ x ∈ ChainStreams.Spec.put s.pieces n ⟨b, since, none⟩,
      x.2.bytes.length < 2 ^ 32 ∧ ∀ c ∈ x.2.fragment, c.length < 2 ^ 32 := by
  intro y hy
  rcases mem_put.1 hy with rfl | ⟨hy, -⟩
  exacts [⟨hb, by simp⟩, g.short y hy]
theorem put_keeps (g : s.Good B) (n) {b : Bytes} (hb : b.length < 2 ^ 32) (since) : Keeps B 0 s (s.put n b since) := by
  unfold put
  split_ifs
  · exact renew_keeps g ..
  · exact ⟨⟨⟨g.maps.1.put .., g.maps.2⟩, short_put g n hb since, g.voted, g.streams⟩, le_rfl, rfl⟩
theorem vote_keeps (g : s.Good B) {v : List P} (hv : v.length ≤ 128) (h d) {b : Bytes} (hb : b.length < 2 ^ 32) :
    Keeps B 0 s (s.vote v h d b) := by
  have sh := short_put g (toLex (5, d)) hb h
  have r := g.maps.1.put (toLex (5, d)) (⟨b, h, none⟩ : Piece)
  have all : (if s.Holds (toLex (5, d)) then s.voted else s.voted ++ [(d, v)]).length ≤ 65 ∧
      ∀ x ∈ (if s.Holds (toLex (5, d)) then s.voted else s.voted ++ [(d, v)]), x.2.length ≤ 128 := by
    have := g.voted
    split_ifs
    · exact ⟨by omega, this.2⟩
    · refine ⟨by simp; omega, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      exacts [this.2 x hx, by cases List.mem_singleton.1 hx; exact hv]
  unfold vote
  dsimp only
  split
  · rename_i old later e
    rw [e] at all
    split_ifs with c
    · have a := g.stream (.renew (toLex (13, old.1))) trivial rfl
      exact ⟨⟨⟨r.erase _, g.maps.2⟩, fun x hx => sh x (mem_erase.1 hx).1,
        ⟨by have := all.1; simp at this ⊢; omega, fun x hx => all.2 x (List.mem_cons_of_mem _ hx)⟩, a.good.streams⟩,
        a.entries, a.ticks⟩
    · exact ⟨⟨⟨r, g.maps.2⟩, sh, ⟨by simp; omega, all.2⟩, g.streams⟩, le_rfl, rfl⟩
  · exact ⟨⟨⟨r, g.maps.2⟩, sh, g.voted, g.streams⟩, le_rfl, rfl⟩

variable (st : setup.Setup) (void : Dig)
theorem count_keeps (g : s.Good B) (me r x) : Keeps B 0 s (s.count st me r x) := by
  unfold count
  dsimp only
  cases (s.head st x.2.post).bind fun b => partOf (nums b) me with
  | none => exact renew_keeps g ..
  | some d => exact (renew_keeps g ..).trans (renew_keeps (renew_keeps g ..).good ..)
theorem grantHead_keeps (g : s.Good B) (S r x) : Keeps B 0 s (s.grantHead S r x) := grant_keeps g ..
theorem grantCounted_keeps (g : s.Good B) (S r x) : Keeps B 0 s (s.grantCounted st S r x) :=
  (grantHead_keeps g S r x).trans (Keeps.fold _ _ (grantHead_keeps g S r x).good fun _ ht _ _ => grant_keeps ht ..)
theorem clear_keeps (g : s.Good B) (t : ℕ := s.turn) : Keeps B 0 s { s with bundles := [], turn := t } :=
  ⟨⟨⟨g.maps.1, g.maps.2.1, List.Pairwise.nil⟩, g.short, g.voted, g.streams⟩, le_rfl, rfl⟩
theorem close_keeps (g : s.Good B) (e) : Keeps B 0 s (s.close e) :=
  (forget_keeps g none e).trans (clear_keeps (forget_keeps g none e).good (s.turn + 1))
theorem finalized_keeps (g : s.Good B) (c h me w) : Keeps B 0 s (s.finalized st c h me w) := by
  unfold finalized
  dsimp only
  have a := Keeps.fold (fun s => s.count st me (c.round - 1)) ((c.closed.map placed).getD []) g
    fun _ ht _ _ => count_keeps st ht ..
  generalize List.foldl _ s _ = s1 at a ⊢
  have b : Keeps B 0 s (if c.since = h ∧ c.stage = .posts then
      { s1.forget (some (min (c.round - 2) (w.getD c.round))) 0 with bundles := [], turn := s1.turn + 1 } else s1) := by
    split_ifs
    exacts [a.trans ((forget_keeps a.good ..).trans (clear_keeps (forget_keeps a.good ..).good _)), a]
  generalize (if c.since = h ∧ c.stage = .posts then _ else s1) = s2 at b ⊢
  have d : Keeps B 0 s (if 2 ≤ ChainBoard.Spec.rank c.stage then
      (placed c.posts).foldl (fun s => s.grantHead c.participants c.round) s2 else s2) := by
    split_ifs
    exacts [b.trans (Keeps.fold _ _ b.good fun _ ht _ _ => grantHead_keeps ht ..), b]
  exact d.trans (Keeps.fold _ _ d.good fun _ ht _ _ => grantCounted_keeps st ht ..)
theorem mark_keeps (g : s.Good B) (key v) : Keeps B 0 s { s with bundles := ChainStreams.Spec.put s.bundles key v } :=
  ⟨⟨⟨g.maps.1, g.maps.2.1, g.maps.2.2.put ..⟩, g.short, g.voted, g.streams⟩, le_rfl, rfl⟩
theorem unbundled_keeps (g : s.Good B) (key turn) (parts : Option (List (Bytes × Bytes)))
    (hp : ∀ l ∈ parts, ∀ x ∈ l, x.2.length < 2 ^ 32) : Keeps B 0 s (s.unbundled key turn parts).1 := by
  unfold unbundled
  split_ifs
  · refine (mark_keeps g ..).trans (Keeps.fold _ _ (mark_keeps g ..).good fun _ ht x hx => put_keeps ht _ ?_ _)
    cases parts with
    | none => simp at hx
    | some l => exact hp l rfl x hx
  · exact .refl g
/-- A reply changes only the marks of bundles, and only while bundles runs. -/
theorem reply_shelf (s : Shelf P) (c : Session) (me : ℕ) :
    ((s.reply st void c me).1 = s ∧ (s.reply st void c me).2.2 = []) ∨
    (c.stage = .bundles ∧ (s.reply st void c me).2.2 = (placed c.posts).filterMap (s.test st c.round) ∧
      (s.reply st void c me).1 = { s with bundles :=
        ((placed c.posts).filterMap (s.test st c.round)).foldl (fun m t => ChainStreams.Spec.put m t.key none) s.bundles }) := by
  unfold reply
  split_ifs
  · exact .inl ⟨rfl, rfl⟩
  · split
    · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · split <;> exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨‹_›, rfl, rfl⟩
theorem reply_keeps (g : s.Good B) (c me) : Keeps B 0 s (s.reply st void c me).1 := by
  rcases s.reply_shelf st void c me with e | e
  · rw [e.1]; exact .refl g
  · rw [e.2.2]
    exact ⟨⟨⟨g.maps.1, g.maps.2.1, foldl_ind Rises _ _ _ g.maps.2.2 fun _ h _ _ => h.put ..⟩, g.short, g.voted, g.streams⟩,
      le_rfl, rfl⟩
theorem ready_short (g : s.Good B) {n : Name} {b : Bytes} (h : s.ready n = some b) : b.length < 2 ^ 32 := by
  obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 h
  have := g.short _ (mem_of_look hx)
  split_ifs at e
  exacts [this.2 b e, Option.some.inj e ▸ this.1]
end Shelf

namespace Room
variable {r : Room P}
theorem fresh_good (me : P) : ({ me } : Room P).Good := ⟨by simp [Rises], by simp, by simp⟩
theorem leave_good (g : r.Good) (p n) : (r.leave p n).Good := by
  unfold leave
  cases o : look r.parked p with
  | none => exact g
  | some m =>
    refine ⟨⟨g.maps.1.put .., g.maps.2⟩, fun x hx => ?_, g.once⟩
    rcases mem_put.1 hx with rfl | ⟨hx, -⟩
    · have := g.rooms _ (mem_of_look o)
      exact ⟨this.1.erase _, le_trans (List.length_filter_le ..) this.2⟩
    · exact g.rooms x hx
theorem park_good (g : r.Good) (p n a since) (fresh : Prop) : (r.park p n a since fresh).Good := by
  have old : Rises ((look r.parked p).getD []) ∧ ((look r.parked p).getD []).length ≤ 260 := by
    cases o : look r.parked p with
    | none => simp [Rises]
    | some m => exact g.rooms _ (mem_of_look o)
  refine ⟨⟨g.maps.1.put .., g.maps.2⟩, fun x hx => ?_, g.once⟩
  rcases mem_put.1 hx with rfl | ⟨hx, -⟩
  · dsimp only
    split_ifs with c
    · refine ⟨old.1.put .., ?_⟩
      rcases c.1 with c | c
      · have := length_put_le old.1 n (a, since); omega
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 c
        have := congrArg List.length (keys_put old.1 hv (a, since))
        simp only [List.length_map] at this
        omega
    · exact old
  · exact g.rooms x hx
theorem close_good (g : r.Good) : r.close.Good := by
  refine ⟨⟨g.maps.1.map _, g.maps.2.filter _⟩, fun x hx => ?_, g.once.sublist (List.filter_sublist.map _)⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact ⟨(g.rooms y hy).1.filter _, le_trans (List.length_filter_le ..) (g.rooms y hy).2⟩
theorem emptied_good (g : r.Good) : ({ r with parked := [] } : Room P).Good := ⟨⟨List.Pairwise.nil, g.maps.2⟩, by simp, g.once⟩
theorem done_good (g : r.Good) (k) : ({ r with coding := erase r.coding k } : Room P).Good :=
  ⟨⟨g.maps.1, g.maps.2.erase _⟩, g.rooms, g.once.sublist (List.filter_sublist.map _)⟩
theorem begun_good (g : r.Good) (k) {piece : Name} (h : ¬ r.Codes piece) :
    ({ r with coding := put r.coding k piece } : Room P).Good := by
  refine ⟨⟨g.maps.1, g.maps.2.put ..⟩, g.rooms, ?_⟩
  have p : (put r.coding k piece).Perm ((k, piece) :: erase r.coding k) := by
    rw [erase_eq g.maps.2]; exact List.perm_middle
  refine (p.map _).nodup_iff.2 (List.nodup_cons.2 ⟨fun c => ?_, g.once.sublist (List.filter_sublist.map _)⟩)
  obtain ⟨x, hx, e⟩ := List.mem_map.1 c
  exact h ⟨x, (mem_erase.1 hx).1, e⟩
end Room

/-- From d to d' room and shelf stay good, after at most k requests. -/
structure Desk.Keeps (B k : ℕ) (d d' : Desk P) : Prop where
  room : d'.room.Good
  shelf : Shelf.Keeps B (2 * k) d.shelf d'.shelf
  sends : d'.sends.length ≤ d.sends.length + 16 * k
  jobs : d'.jobs.length ≤ d.jobs.length + k

namespace Desk
variable {d : Desk P} (c : Chain P)
theorem Keeps.trans {a b e : Desk P} {j k : ℕ} (h : Keeps B j a b) (h' : Keeps B k b e) : Keeps B (j + k) a e :=
  ⟨h'.room, Nat.mul_add 2 j k ▸ h.shelf.trans h'.shelf, by have := h.sends; have := h'.sends; omega,
    by have := h.jobs; have := h'.jobs; omega⟩
theorem Keeps.mono {a b : Desk P} {j k : ℕ} (h : Keeps B j a b) (hk : j ≤ k) : Keeps B k a b :=
  ⟨h.room, ⟨h.shelf.good, by have := h.shelf.entries; omega, h.shelf.ticks⟩, by have := h.sends; omega,
    by have := h.jobs; omega⟩
theorem Keeps.of_room (g : d.shelf.Good B) {r : Room P} (h : r.Good) : Keeps B 0 d { d with room := r } :=
  ⟨h, .refl g, le_rfl, le_rfl⟩

theorem code_cases (d : Desk P) (p piece b) : d.code c p piece b = d ∨ ∃ x ∈ d.shelf.committee c piece, ∃ k,
    place x.2 d.room.me = some k ∧ ¬ d.room.Codes piece ∧ d.code c p piece b = { d with
      room.coding := put d.room.coding (toLex (p, piece.lane)) piece
      jobs := d.jobs ++ [⟨p, piece, x.2.length, k, b, d.room.turn⟩] } := by
  unfold code
  split
  · rename_i n k e
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    split_ifs with h
    exacts [.inr ⟨x, hx, _, hj, h.2, rfl⟩, .inl rfl]
  · exact .inl rfl
theorem wait_cases (d : Desk P) (p n a since now) (codes : Prop) : d.wait c p n a since now codes = d ∨
    ∃ fresh : Prop, d.wait c p n a since now codes = { d with room := d.room.park p n a since fresh } := by
  unfold wait
  split_ifs
  all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩
theorem wait_keeps (gr : d.room.Good) (gs : d.shelf.Good B) (p n a since now) (codes : Prop) :
    Keeps B 0 d (d.wait c p n a since now codes) := by
  rcases wait_cases c d p n a since now codes with e | ⟨f, e⟩ <;> rw [e]
  exacts [.of_room gs gr, .of_room gs (Room.park_good gr ..)]

/-- The ways of a request. -/
theorem want_cases (d : Desk P) (p : P) (n : Name) (new : Asked) (since now : ℕ) :
    let r := d.want c p n new since now
    r = d ∨ r = { d with sends := d.sends ++ [(p, .chunk n (2 ^ 32 - 1) new.place [])] } ∨
    r = { d with room := d.room.leave p n, sends := d.sends ++ [(p, .chunk n 0 0 [])] } ∨
    (∃ a, r = d.wait c p n a since now False) ∨
    (d.shelf.Allowed c p n ∧ ∃ b a, d.shelf.ready n = some b ∧
      let d' : Desk P := { d with shelf.streams := (d.shelf.streams.serve p n b a).1
                                  sends := d.sends ++ (d.shelf.streams.serve p n b a).2.map (p, ·) }
      (r = d' ∨ r = { d' with room := d.room.leave p n } ∨ ∃ a', r = d'.wait c p n a' since now False)) ∨
    (d.shelf.Allowed c p n ∧ d.shelf.ready n = none ∧ ∃ b a, d.shelf.bytes n.piece = some b ∧
      r = (d.code c p n.piece b).wait c p n a since now True) := by
  unfold want
  dsimp only
  by_cases h1 : 5 < n.piece.kind
  · rw [if_pos h1]; exact .inl rfl
  rw [if_neg h1]
  by_cases h2 : n.piece.kind = 5 ∧ 0 < new.count ∧ ¬ d.shelf.Holds n.piece
  · rw [if_pos h2]; exact .inr (.inl rfl)
  rw [if_neg h2]
  by_cases h3 : new.count = 0
  · rw [if_pos h3]; exact .inr (.inr (.inl rfl))
  rw [if_neg h3]
  by_cases h4 : ¬ d.shelf.Allowed c p n
  · rw [if_pos h4]; exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
  rw [if_neg h4]
  have h4 := not_not.1 h4
  generalize d.shelf.streams.due p n _ new = a
  cases e : d.shelf.ready n with
  | some b =>
    refine .inr (.inr (.inr (.inr (.inl ⟨h4, b, a, rfl, ?_⟩))))
    dsimp only
    split_ifs
    exacts [.inr (.inr ⟨_, rfl⟩), .inr (.inl rfl), .inl rfl]
  | none =>
    cases e' : d.shelf.bytes n.piece with
    | some b => exact .inr (.inr (.inr (.inr (.inr ⟨h4, rfl, b, _, rfl, rfl⟩))))
    | none => exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))

theorem want_keeps (gr : d.room.Good) (gs : d.shelf.Good B) (p n new since now) :
    Keeps B 1 d (d.want c p n new since now) := by
  have k0 : Shelf.Keeps B (2 * 1) d.shelf d.shelf := ⟨gs, by omega, rfl⟩
  rcases want_cases c d p n new since now with e | e | e | ⟨a, e⟩ | ⟨-, b, a, hb, e⟩ | ⟨-, -, b, a, -, e⟩
  · rw [e]; exact ⟨gr, k0, by omega, by omega⟩
  · rw [e]; exact ⟨gr, k0, by simp, by simp⟩
  · rw [e]; exact ⟨Room.leave_good gr .., k0, by simp, by simp⟩
  · rw [e]; exact (wait_keeps c gr gs ..).mono (by omega)
  · have s1 := gs.stream (.serve p n b a) (Shelf.ready_short gs hb) rfl
    have len : (d.shelf.streams.serve p n b a).2.length ≤ 16 :=
      le_trans (Streams.draw_true ..).1 (min_le_left ..)
    have k1 : Keeps B 1 d { d with
        shelf.streams := (d.shelf.streams.serve p n b a).1
        sends := d.sends ++ (d.shelf.streams.serve p n b a).2.map (p, ·) } := ⟨gr, s1, by simp; omega, by simp⟩
    rcases e with e | e | ⟨a', e⟩ <;> rw [e]
    · exact k1
    · exact ⟨Room.leave_good gr .., k1.shelf, k1.sends, k1.jobs⟩
    · exact k1.trans (wait_keeps c k1.room k1.shelf.good ..)
  · rw [e]
    have k1 : Keeps B 1 d (d.code c p n.piece b) := by
      rcases code_cases c d p n.piece b with e | ⟨x, -, k, -, h, e⟩ <;> rw [e]
      exacts [⟨gr, k0, by omega, by omega⟩, ⟨Room.begun_good gr _ h, k0, by simp, by simp⟩]
    exact k1.trans (wait_keeps c k1.room k1.shelf.good ..)

theorem again_keeps (gr : d.room.Good) (gs : d.shelf.Good B) (p n now) : Keeps B 1 d (d.again c p n now) := by
  unfold again
  split
  · exact (Keeps.of_room gs (Room.leave_good gr p n)).trans (want_keeps (d := { d with room := d.room.leave p n }) c (Room.leave_good gr p n) gs ..)
  · exact (Keeps.of_room gs gr).mono (by omega)
theorem Keeps.fold {α : Type} (k : ℕ) (f : Desk P → α → Desk P) (l : List α) (gr : d.room.Good) (gs : d.shelf.Good B)
    (hs : ∀ t : Desk P, t.room.Good → t.shelf.Good B → ∀ a, Keeps B k t (f t a)) : Keeps B (k * l.length) d (l.foldl f d) := by
  induction l generalizing d with
  | nil => exact .of_room gs gr
  | cons a l ih =>
    have h := hs d gr gs a
    exact (h.trans (ih h.room h.shelf.good)).mono (by simp [Nat.mul_add]; omega)
theorem goOn_keeps (gr : d.room.Good) (gs : d.shelf.Good B) (q : P) (piece : Name) (now : ℕ) :
    Keeps B 2 d ((d.next c q piece).elim id (fun n d => d.again c q n now) (d.again c q piece.shard now)) := by
  have a := again_keeps c gr gs q piece.shard now
  cases d.next c q piece with
  | none => exact a.mono (by omega)
  | some n => exact a.trans (again_keeps c a.room a.shelf.good ..)
theorem coded_keeps (gr : d.room.Good) (gs : d.shelf.Good B) (p piece) {b : Bytes} (hb : b.length < 2 ^ 32) (now) :
    Keeps B (2 * d.room.parked.length) d (d.coded c p piece b now) := by
  have f := Shelf.fragment_keeps gs piece hb
  have k0 : Keeps B 0 d { d with
      room.coding := erase d.room.coding (toLex (p, piece.lane)), shelf := d.shelf.fragment piece b } :=
    ⟨Room.done_good gr _, f, le_rfl, le_rfl⟩
  refine (k0.trans (Keeps.fold 2 _ _ k0.room k0.shelf.good fun t a b q => goOn_keeps c a b q piece now)).mono ?_
  simp only [List.length_map, Nat.zero_add]
  exact Nat.mul_le_mul_left _ (List.length_filter_le ..)
theorem retry_keeps (gr : d.room.Good) (gs : d.shelf.Good B) (now) :
    Keeps B ((d.room.parked.map (·.2.length)).sum) d (d.retry c now) := by
  have k0 : Keeps B 0 d { d with room.parked := [] } := .of_room gs (Room.emptied_good gr)
  refine (k0.trans (Keeps.fold 1 _ _ k0.room k0.shelf.good fun t a b y => want_keeps c a b ..)).mono ?_
  simp [List.length_flatMap]
end Desk
end Refine.ChainDesk.Spec
