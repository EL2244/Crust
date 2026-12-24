import Refine.ChainDesk.Proof.EnsuredGood
/-! # Requests are served only to those allowed -/
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open Common (Bytes)
set_option linter.unusedSectionVars false

variable {P : Type} [LinearOrder P]

theorem bits : ∀ k < 256, k &&& 8 ≠ 0 → (k &&& 247) ||| 8 = k := by decide +kernel
theorem bits_or : ∀ k < 256, k ||| 8 < 256 := by decide +kernel
theorem shard_piece {n : Name} (h : n.kind < 256) (s : n.IsShard) : n.piece.shard = n := by
  show toLex ((n.kind &&& 247) ||| 8, (ofLex n).2) = n
  rw [bits _ h s]; rfl

/-- The names of waiting requests have kinds of one byte. -/
def Room.Narrow (r : Room P) : Prop := ∀ x ∈ r.parked, ∀ y ∈ x.2, y.1.kind < 256
theorem Room.Narrow.leave {r : Room P} (h : r.Narrow) (p n) : (r.leave p n).Narrow := by
  unfold Room.leave
  cases o : look r.parked p with
  | none => exact h
  | some m =>
    intro x hx y hy
    rcases mem_put.1 hx with rfl | ⟨hx, -⟩
    exacts [h _ (mem_of_look o) y (mem_erase.1 hy).1, h x hx y hy]
theorem Room.Narrow.park {r : Room P} (h : r.Narrow) (p) {n : Name} (hn : n.kind < 256) (a since) (fresh : Prop) :
    (r.park p n a since fresh).Narrow := by
  have old : ∀ y ∈ (look r.parked p).getD [], y.1.kind < 256 := by
    cases o : look r.parked p with
    | none => simp
    | some m => exact h _ (mem_of_look o)
  intro x hx y hy
  rcases mem_put.1 hx with rfl | ⟨hx, -⟩
  · dsimp only at hy
    split_ifs at hy
    · rcases mem_put.1 hy with rfl | ⟨hy, -⟩
      exacts [hn, old y hy]
    · exact old y hy
  · exact h x hx y hy
theorem Room.leave_me (r : Room P) (p n) : (r.leave p n).me = r.me := rfl

namespace Desk
variable (c : Chain P)
theorem Serves.of_room {d : Desk P} {r : Room P} (g : r.Good) (e : r.me = d.room.me) (e' : r.turn = d.room.turn := by rfl) :
    d.Serves c { d with room := r } :=
  ⟨g, ⟨e, e'⟩, rfl, fun _ h => .inl h, fun _ h => .inl h⟩
theorem Serves.trans {a b e : Desk P} (h : Serves c a b) (h' : Serves c b e) : Serves c a e := by
  obtain ⟨-, m1, s1, p1, j1⟩ := h
  obtain ⟨g2, m2, s2, p2, j2⟩ := h'
  rw [s1] at s2 p2 j2
  refine ⟨g2, ⟨m2.1.trans m1.1, m2.2.trans m1.2⟩, s2, fun m hm => ?_, fun j hj => ?_⟩
  · rcases p2 m hm with h | h | h
    exacts [p1 m h, .inr (.inl h), .inr (.inr h)]
  · rcases j2 j hj with h | h
    exacts [j1 j h, .inr (m1.1 ▸ m1.2 ▸ h)]

theorem wait_serves {d : Desk P} (g : d.room.Good) (p) {n : Name} (hn : n.kind < 256) (a since now) (codes : Prop) :
    d.Serves c (d.wait c p n a since now codes) ∧ (d.room.Narrow → (d.wait c p n a since now codes).room.Narrow) := by
  rcases wait_cases c d p n a since now codes with e | ⟨f, e⟩ <;> rw [e]
  exacts [⟨.of_room c g rfl, id⟩, ⟨.of_room c (Room.park_good g ..) rfl, fun h => h.park p hn a since f⟩]

theorem want_serves {d : Desk P} (g : d.room.Good) (p) {n : Name} (hn : n.kind < 256) (new since now) :
    d.Serves c (d.want c p n new since now) ∧ (d.room.Narrow → (d.want c p n new since now).room.Narrow) := by
  rcases want_cases c d p n new since now with e | e | e | ⟨a, e⟩ | ⟨al, b, a, hb, e⟩ | ⟨al, hr, b, a, hb, e⟩
  · rw [e]; exact ⟨.of_room c g rfl, id⟩
  · rw [e]
    refine ⟨⟨g, ⟨rfl, rfl⟩, rfl, fun m hm => ?_, fun _ h => .inl h⟩, id⟩
    rcases List.mem_append.1 hm with hm | hm
    exacts [.inl hm, by cases List.mem_singleton.1 hm; exact .inr (.inl ⟨n, _, .inr rfl⟩)]
  · rw [e]
    refine ⟨⟨Room.leave_good g .., ⟨rfl, rfl⟩, rfl, fun m hm => ?_, fun _ h => .inl h⟩, fun h => h.leave p n⟩
    rcases List.mem_append.1 hm with hm | hm
    exacts [.inl hm, by cases List.mem_singleton.1 hm; exact .inr (.inl ⟨n, 0, .inl rfl⟩)]
  · rw [e]; exact wait_serves c g p hn ..
  · have k1 : d.Serves c { d with
        shelf.streams := (d.shelf.streams.serve p n b a).1
        sends := d.sends ++ (d.shelf.streams.serve p n b a).2.map (p, ·) } := by
      refine ⟨g, ⟨rfl, rfl⟩, rfl, fun m hm => ?_, fun _ h => .inl h⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact .inl hm
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
        obtain ⟨k, -, hk, e⟩ := (Streams.draw_true ..).2 z hz
        refine .inr (.inr ⟨n, b, k, al, hb, hk, ?_⟩)
        rcases e with e | e
        exacts [⟨_, by simp, e⟩, ⟨_, by simp, e⟩]
    rcases e with e | e | ⟨a', e⟩ <;> rw [e]
    · exact ⟨k1, id⟩
    · exact ⟨k1.trans c (.of_room c (Room.leave_good g ..) rfl), fun h => h.leave p n⟩
    · have := wait_serves c k1.1 p hn a' since now False
      exact ⟨k1.trans c this.1, this.2⟩
  · rw [e]
    obtain ⟨x, hx, eb⟩ := Option.map_eq_some_iff.1 hb
    have sh : n.IsShard ∧ x.fragment = none := by
      unfold Shelf.ready at hr
      rw [hx, Option.bind_some] at hr
      split_ifs at hr with s
      exact ⟨s, hr⟩
    have k1 : d.Serves c (d.code c p n.piece b) ∧ (d.room.Narrow → (d.code c p n.piece b).room.Narrow) := by
      rcases code_cases c d p n.piece b with e | ⟨y, hy, k, hk, h, e⟩ <;> rw [e]
      · exact ⟨.of_room c g rfl, id⟩
      · refine ⟨⟨Room.begun_good g _ h, ⟨rfl, rfl⟩, rfl, fun _ h => .inl h, fun j hj => ?_⟩, id⟩
        rcases List.mem_append.1 hj with hj | hj
        · exact .inl hj
        · cases List.mem_singleton.1 hj
          exact .inr ⟨(shard_piece hn sh.1).symm ▸ al, hb, ⟨x, hx, sh.2⟩, rfl, y, hy, hk, rfl⟩
    have := wait_serves c k1.1.1 p hn a since now True
    exact ⟨k1.1.trans c this.1, fun h => this.2 (k1.2 h)⟩

theorem again_serves {d : Desk P} (g : d.room.Good) (p) {n : Name} (hn : n.kind < 256) (now) :
    d.Serves c (d.again c p n now) ∧ (d.room.Narrow → (d.again c p n now).room.Narrow) := by
  unfold again
  split
  · rename_i a since _
    have := want_serves c (d := { d with room := d.room.leave p n }) (Room.leave_good g p n) p hn a since now
    exact ⟨(Serves.of_room c (Room.leave_good g p n) rfl).trans c this.1, fun h => this.2 (h.leave p n)⟩
  · exact ⟨.of_room c g rfl, id⟩

theorem fold_serves {α : Type} (f : Desk P → α → Desk P) (l : List α) {d0 d : Desk P} (h : d0.Serves c d) (hs : d.room.Narrow)
    (step : ∀ t : Desk P, t.room.Good → t.room.Narrow → ∀ a ∈ l, t.Serves c (f t a) ∧ (f t a).room.Narrow) :
    d0.Serves c (l.foldl f d) :=
  (foldl_ind (fun t => d0.Serves c t ∧ t.room.Narrow) f l d ⟨h, hs⟩ fun t ht a ha =>
    ⟨ht.1.trans c (step t ht.1.1 ht.2 a ha).1, (step t ht.1.1 ht.2 a ha).2⟩).1
end Desk

theorem requests : Requests := by
  intro P _ c d g
  refine ⟨fun p n a since now hn => (Desk.want_serves c g p hn ..).1, fun hs => ⟨fun now => ?_, fun p piece b now hp => ?_⟩,
    Room.close_good g, ⟨fun x hx => by simpa using (List.mem_filter.1 hx).2, fun x hx y hy => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
      simpa using (List.mem_filter.1 hy).2⟩,
    fun p piece b turn now hp ht => if_pos ⟨hp, Nat.ne_of_lt (Nat.lt_succ_of_le ht)⟩⟩
  · refine Desk.fold_serves c _ _ (.of_room c (Room.emptied_good g) rfl) (by simp [Room.Narrow]) fun t gt st y hy => ?_
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have := Desk.want_serves c gt x.1 (hs x hx z hz) z.2.1 z.2.2 now
    exact ⟨this.1, this.2 st⟩
  · refine Desk.fold_serves c _ _ (.of_room c (d := { d with shelf := d.shelf.fragment piece b }) (Room.done_good g _) rfl)
      hs fun t gt st q _ => ?_
    have a := Desk.again_serves c gt q (n := piece.shard) (bits_or _ hp) now
    cases e : t.next c q piece with
    | none => exact ⟨a.1, a.2 st⟩
    | some n =>
      have hn : n.kind < 256 := by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
        cases o : look t.room.parked q with
        | none => simp [o] at hy
        | some m => rw [o] at hy; exact st _ (mem_of_look o) y hy
      have b := Desk.again_serves c a.1.1 q hn now
      exact ⟨a.1.trans c b.1, b.2 (a.2 st)⟩

theorem answers : Answers := by
  intro P _ c d p n a since now b h5 h0 al hb
  have held : d.shelf.Holds n.piece := by
    obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 hb
    exact Option.isSome_iff_exists.2 ⟨x, hx⟩
  unfold Desk.want
  rw [if_neg (by omega), if_neg fun z => z.2.2 held, if_neg (by omega)]
  dsimp only
  rw [if_neg (not_not.2 al), hb]
  dsimp only
  split_ifs
  · unfold Desk.wait
    split_ifs <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

end Refine.ChainDesk.Spec
