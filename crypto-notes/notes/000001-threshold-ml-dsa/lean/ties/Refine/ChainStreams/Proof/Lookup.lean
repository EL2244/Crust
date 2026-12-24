import Refine.ChainStreams.Proof.Keeps
/-! # What each step does to the stream of one peer and name -/
namespace Refine.ChainStreams.Spec
open Common (Bytes)
variable {B : ℕ} {P : Type} [LinearOrder P]

theorem Streams.each_stream (s : Streams P) (f : P → Lane → Lane × List Message) (p : P) (n : Name) :
    (s.each f).1.stream p n = (look s.lanes (toLex (p, n.lane))).bind fun l => look (f p l).1.streams n := by
  have := look_map s.lanes (fun k l => (f (ofLex k).1 l).1) (toLex (p, n.lane))
  simp only [Streams.stream, Streams.each, this]
  cases look s.lanes (toLex (p, n.lane)) <;> rfl

theorem Streams.each_view (s : Streams P) (f : P → Lane → Lane × List Message) (p : P) (n : Name)
    (hf : ∀ l, (look (f p l).1.streams n).map Stream.view = (look l.streams n).map Stream.view) :
    ((s.each f).1.stream p n).map Stream.view = (s.stream p n).map Stream.view := by
  rw [Streams.each_stream, Streams.stream]
  cases look s.lanes (toLex (p, n.lane)) with
  | none => rfl
  | some l => exact hf l

theorem Streams.pruned_stream (s : Streams P) (w : Wanted P) (p : P) (n : Name) :
    (s.pruned w).stream p n = if (look w (toLex (p, n))).isSome then s.stream p n else none := by
  rw [Streams.pruned, Streams.each_stream, Streams.stream]
  cases look s.lanes (toLex (p, n.lane)) with
  | none => simp
  | some l => exact look_filter (fun n => (look w (toLex (p, n))).isSome) l.streams n

theorem Streams.look_getD (s : Streams P) (p : P) (n : Name) :
    look ((look s.lanes (toLex (p, n.lane))).getD {}).streams n = s.stream p n := by
  rw [Streams.stream]; cases look s.lanes (toLex (p, n.lane)) <;> rfl

theorem Streams.want_stream (s : Streams P) (x : (P ×ₗ Name) × ℕ × ℕ) (p : P) (n : Name) : (s.want x).stream p n =
    if x.1 = toLex (p, n) then some { (s.stream p n).getD {} with order := x.2.1, most := x.2.2 } else s.stream p n := by
  obtain ⟨⟨q, m⟩, order, most⟩ := x
  show (look (put s.lanes (toLex (q, m.lane)) (((look s.lanes (toLex (q, m.lane))).getD {}).want m order most))
    (toLex (p, n.lane))).bind (look ·.streams n) = if toLex (q, m) = toLex (p, n) then _ else _
  rw [look_put]
  by_cases c : toLex (p, n.lane) = toLex (q, m.lane)
  · rw [if_pos c, ← c, Option.bind_some, Lane.want, look_put]
    have hp : p = q := (Prod.mk.inj (toLex.injective c)).1
    subst hp
    by_cases d : n = m
    · subst d; rw [if_pos rfl, if_pos rfl, Streams.look_getD]
    · rw [if_neg d, if_neg (fun e => d (Prod.mk.inj (toLex.injective e)).2.symm), Streams.look_getD]
  · rw [if_neg c, if_neg]
    · rfl
    · intro e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (toLex.injective e)
      exact c rfl

theorem Streams.wants_stream (w : Wanted P) (hw : Rises w) (s : Streams P) (p : P) (n : Name) :
    (w.foldl Streams.want s).stream p n = match look w (toLex (p, n)) with
      | none => s.stream p n
      | some y => some { (s.stream p n).getD {} with order := y.1, most := y.2 } := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    rw [List.foldl_cons, ih hw.tail, Streams.want_stream, look_cons]
    by_cases c : x.1 = toLex (p, n)
    · have : look w (toLex (p, n)) = none := look_eq_none.2 fun y hy => c ▸ ne_of_gt (hw.head y hy)
      simp [c, this]
    · simp [c]

theorem Streams.keep_view (s : Streams P) (w : Wanted P) (hw : Rises w) (p : P) (n : Name) :
    ((s.keep w).1.stream p n).map Stream.view = (look w (toLex (p, n))).map fun y =>
      ({ (s.stream p n).getD {} with order := y.1, most := y.2 } : Stream).view := by
  rw [Streams.keep_eq, Streams.each_view _ _ _ _ fun l => l.fill_view _ _ _ n, Streams.wants_stream w hw,
    Streams.pruned_stream]
  cases look w (toLex (p, n)) <;> simp

theorem Streams.tick_view (s : Streams P) (p : P) (n : Name) :
    (s.tick.1.stream p n).map Stream.view = (s.stream p n).map Stream.view :=
  Streams.each_view { s with ticks := s.ticks + 1 } _ p n fun l => l.tick_view _ _ _ n

theorem Streams.close_stream {s : Streams P} (h : Rises s.lanes) (p : P) (n : Name) : s.close.stream p n = s.stream p n := by
  simp only [Streams.stream, Streams.close]
  cases e : look s.lanes (toLex (p, n.lane)) with
  | none =>
    rw [look_eq_none.2 fun y hy => look_eq_none.1 e y (List.mem_filter.1 hy).1]
  | some l =>
    by_cases c : l.streams = []
    · have : look (s.lanes.filter (·.2.streams ≠ [])) (toLex (p, n.lane)) = none := look_eq_none.2 fun y hy d => by
        have a := List.mem_filter.1 hy
        have b := look_of_mem h (k := y.1) (v := y.2) a.1
        rw [d, e] at b
        have := a.2
        rw [← Option.some.inj b] at this
        simp [c] at this
      rw [this]; simp [c]
    · rw [look_of_mem (h.filter _) (List.mem_filter.2 ⟨mem_of_look e, by simpa using c⟩)]

theorem Lane.take_view (l : Lane) (now window : ℕ) (m : Name) (marked : Bool) (total place : ℕ) (bytes : Bytes) (n : Name) :
    let r := l.take now window m marked total place bytes
    ((look r.1.streams n).map Stream.view = (look l.streams n).map Stream.view ∧ (m = n → r.2.2 = none)) ∨
      ∃ s how, m = n ∧ total ≠ 0 ∧ look l.streams n = some s ∧ s.done = false ∧ place < s.asked ∧
        (look r.1.streams n).map Stream.view = some (s.take how total place bytes).1.view ∧
        r.2.2 = (s.take how total place bytes).2.2 := by
  intro r
  have hs := (l.note_streams now m total bytes.length).view n
  rcases l.take_cases now window m marked total place bytes with ⟨e, -⟩ | e | ⟨s, how, t, h0, h1, h2, h3, -, e⟩
  · left; simp only [r, e, hs]; simp
  · left; simp only [r, e, Lane.fill_view, hs]; simp
  · by_cases c : m = n
    · subst c
      exact .inr ⟨s, how, rfl, h0, h1, h2, h3, by simp only [r, e, Lane.fill_view, Lane.took, look_put]; simp [Stream.view, Stream.at], by simp only [r, e]⟩
    · left
      simp only [r, e, Lane.fill_view, Lane.took, look_put, if_neg (Ne.symm c), (Lane.renew_streams ..).view n, hs]
      simp [c]

/-- A chunk leaves the stream as it is and gives nothing for it, or the stream takes it. -/
theorem Streams.take_view (s : Streams P) (q : P) (m : Name) (total place : ℕ) (bytes : Bytes) (p : P) (n : Name) :
    let r := s.take q m total place bytes
    ((r.1.stream p n).map Stream.view = (s.stream p n).map Stream.view ∧
      ((Call.take q m total place bytes).Feeds p n → r.2.2 = none)) ∨
    ∃ z how, (Call.take q m total place bytes).Feeds p n ∧ total ≠ 0 ∧ s.stream p n = some z ∧ z.done = false ∧ place < z.asked ∧
      (r.1.stream p n).map Stream.view = some (z.take how total place bytes).1.view ∧
      r.2.2 = (z.take how total place bytes).2.2 := by
  intro r
  simp only [r, Streams.take, Call.Feeds]
  generalize m.as (m.kind % 128) = m'
  split
  · exact .inl ⟨rfl, fun _ => rfl⟩
  rename_i l e
  simp only [Streams.stream, look_put]
  by_cases c : toLex (p, n.lane) = toLex (q, m'.lane)
  · have hp : p = q := (Prod.mk.inj (toLex.injective c)).1
    subst hp
    rw [if_pos c, c, e]
    rcases l.take_view s.ticks s.window m' (128 ≤ m.kind) total place bytes n with h | ⟨z, how, h0, h⟩
    · exact .inl ⟨h.1, fun d => h.2 d.2⟩
    · exact .inr ⟨z, how, ⟨rfl, h0⟩, h⟩
  · rw [if_neg c]
    refine .inl ⟨rfl, fun d => absurd ?_ c⟩
    rw [d.1, d.2]

theorem Stream.take_same (s : Stream) (marked : Bool × Bool) (total place : ℕ) (bytes : Bytes) :
    (s.take marked total place bytes).1.most = s.most ∧
      ((s.take marked total place bytes).2.2.isSome → (s.take marked total place bytes).1.done) := by
  have a : (s.placed total place bytes).1.most = s.most ∧
      ((s.placed total place bytes).2.isSome → (s.placed total place bytes).1.done) := by
    unfold Stream.placed
    split_ifs
    · exact ⟨(Stream.append_same ..).2.1, (Stream.append_same ..).2.2.2.2.2.2⟩
    · simp
    · simp
  have b := Stream.judge_same (s.placed total place bytes).1 marked total place
  rw [Stream.take_eq]
  exact ⟨b.2.1.trans a.1, fun c => b.2.2.2.1 ▸ a.2 c⟩

theorem Stream.view_eq {a b : Stream} (h : a.view = b.view) :
    a.most = b.most ∧ a.held = b.held ∧ a.ahead = b.ahead ∧ a.done = b.done := by
  simp only [Stream.view, Prod.mk.injEq] at h; exact h.2
theorem of_view {a b : Option Stream} (h : a.map Stream.view = b.map Stream.view) : ∀ z ∈ a, ∃ y ∈ b, z.view = y.view := by
  intro z hz
  cases b with
  | none => simp [Option.mem_def.1 hz] at h
  | some y => exact ⟨y, rfl, by simpa [Option.mem_def.1 hz] using h⟩

/-- A step leaves the stream as it is, or keep sets its bound, or it takes a chunk. -/
theorem step_view {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) (p : P) (n : Name) :
    (((step s x).1.stream p n).map Stream.view = (s.stream p n).map Stream.view ∧ (x.Feeds p n → (step s x).2.2 = none)) ∨
    (∃ w, x = .keep w ∧ ((step s x).1.stream p n).map Stream.view = (look w (toLex (p, n))).map fun y =>
      ({ (s.stream p n).getD {} with order := y.1, most := y.2 } : Stream).view) ∨
    ∃ q m total place bytes z marked, x = .take q m total place bytes ∧ x.Feeds p n ∧ total ≠ 0 ∧ s.stream p n = some z ∧
      z.done = false ∧ ((step s x).1.stream p n).map Stream.view = some (z.take marked total place bytes).1.view ∧
      (step s x).2.2 = (z.take marked total place bytes).2.2 := by
  cases x with
  | keep w => exact .inr (.inl ⟨w, rfl, Streams.keep_view s w hx.1 p n⟩)
  | tick => exact .inl ⟨s.tick_view p n, fun _ => rfl⟩
  | take q m total place b =>
    rcases s.take_view q m total place b p n with a | ⟨z, _, a1, a2, a3, a4, -, a5⟩
    · exact .inl a
    · exact .inr (.inr ⟨q, m, total, place, b, z, _, rfl, a1, a2, a3, a4, a5⟩)
  | serve q m d a => exact .inl ⟨rfl, fun _ => rfl⟩
  | forget held => exact .inl ⟨rfl, fun _ => rfl⟩
  | renew m => exact .inl ⟨rfl, fun _ => rfl⟩
  | close => exact .inl ⟨congrArg _ (Streams.close_stream h.lanes.1 p n), fun _ => rfl⟩

theorem run_last {s : Streams P} {xs : List (Call P)} {x : Call P} {out : Out P}
    (h : (run s xs).2.getLast? = some (x, out)) : ∃ ys, xs = ys ++ [x] ∧ (run s xs).1 = (step (run s ys).1 x).1 := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
  · simp [run] at h
  · rw [List.concat_eq_append, run_append] at h ⊢
    simp only [run, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨ys, by rw [h.1], by rw [← h.1]; rfl⟩

end Refine.ChainStreams.Spec
