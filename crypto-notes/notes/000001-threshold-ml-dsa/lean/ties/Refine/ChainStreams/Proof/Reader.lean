import Refine.ChainStreams.Proof.Lookup
/-! # Memory, window, wanted streams and waits -/
namespace Refine.ChainStreams.Spec
open Common (Bytes)
variable {B : ℕ} {P : Type} [LinearOrder P]

/-! ## Memory -/
/-- Chunks at distinct multiples of a chunk do not overlap. -/
theorem spread (U : ℕ) (l : List (ℕ × ℕ × Bytes)) (lo : ℕ) (hl : Rises l) (h0 : lo ≤ U)
    (h : ∀ x ∈ l, chunk ∣ x.1 ∧ lo ≤ x.1 ∧ x.2.2.length ≤ chunk ∧ x.1 + x.2.2.length ≤ U) :
    lo + (l.map (·.2.2.length)).sum ≤ U := by
  induction l generalizing lo with
  | nil => simpa using h0
  | cons x l ih =>
    have a := h x (by simp)
    have := ih (x.1 + x.2.2.length) hl.tail a.2.2.2 fun y hy => by
      have b := h y (List.mem_cons_of_mem _ hy)
      have c := hl.head y hy
      refine ⟨b.1, ?_, b.2.2⟩
      simp only [chunk] at a b; omega
    simp only [List.map_cons, List.sum_cons]; omega

theorem Stream.Good.memory {s : Stream} (h : s.Good B) :
    s.stored ≤ min B s.asked := by
  have := h.held
  refine spread _ _ _ h.ahead.1 (by omega) fun x hx => ?_
  have a := h.ahead.2 x hx
  have b := h.asked.1
  refine ⟨a.1, by omega, a.2.2.2.1, ?_⟩
  simp only [chunk] at a b; omega

theorem Stream.append_most (total : ℕ) (bytes : Bytes) (ahead : List (ℕ × ℕ × Bytes)) (s : Stream) :
    (s.append total bytes ahead).1.held.length ≤ s.most ∧ ∀ w ∈ (s.append total bytes ahead).2, w.length ≤ s.most := by
  induction ahead generalizing s total bytes with
  | nil => unfold Stream.append; dsimp only; split_ifs <;> simp at * <;> omega
  | cons x later ih =>
    obtain ⟨place, total', bytes'⟩ := x
    unfold Stream.append; dsimp only
    split_ifs
    · simp
    · simp at *; omega
    · exact ih total' bytes' { s with held := s.held ++ bytes, misses := 0 }
    · simp at *; omega

/-- The stream's bound and all that it holds lie within b. -/
def Stream.Under (b : ℕ) (z : Stream) : Prop := z.most ≤ b ∧ z.held.length ≤ b ∧ ∀ x ∈ z.ahead, x.1 + x.2.2.length ≤ b

theorem Stream.take_under (z : Stream) (marked : Bool × Bool) (total place : ℕ) (bytes : Bytes) :
    (∀ w ∈ (z.take marked total place bytes).2.2, w.length ≤ z.most) ∧
      ∀ b, z.Under b → (z.take marked total place bytes).1.Under b := by
  have a : (∀ w ∈ (z.placed total place bytes).2, w.length ≤ z.most) ∧ ∀ b, z.Under b → (z.placed total place bytes).1.Under b := by
    unfold Stream.placed
    split_ifs with c1 c2
    · have u := Stream.append_most total bytes z.ahead z
      have v := Stream.append_same total bytes z.ahead z
      exact ⟨u.2, fun b h => ⟨v.2.1 ▸ h.1, le_trans u.1 h.1, fun x hx => h.2.2 x (v.2.2.2.2.2.1 x hx)⟩⟩
    · refine ⟨by simp, fun b h => ⟨h.1, h.2.1, fun x hx => ?_⟩⟩
      rcases mem_put.1 hx with rfl | ⟨hx, -⟩
      exacts [le_trans c2.2.2 h.1, h.2.2 x hx]
    · exact ⟨by simp, fun _ h => h⟩
  have j := Stream.judge_same (z.placed total place bytes).1 marked total place
  rw [Stream.take_eq]
  exact ⟨a.1, fun b h => ⟨j.2.1 ▸ (a.2 b h).1, j.2.2.1 ▸ (a.2 b h).2.1, fun x hx => (a.2 b h).2.2 x (j.2.2.2.2 x hx)⟩⟩

theorem Stream.Under.view {b : ℕ} {y z : Stream} (h : z.Under b) (e : y.view = z.view) : y.Under b := by
  obtain ⟨e0, e1, e2, -⟩ := Stream.view_eq e
  unfold Stream.Under; rw [e0, e1, e2]; exact h

theorem step_under {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) {p : P} {n : Name} {b : ℕ}
    (hw : ∀ w, x = .keep w → ∀ y ∈ look w (toLex (p, n)), y.2 ≤ b) (hs : ∀ z ∈ s.stream p n, z.Under b) :
    ∀ z ∈ (step s x).1.stream p n, z.Under b := by
  intro z hz
  rcases step_view h hx p n with ⟨a, -⟩ | ⟨w, rfl, a⟩ | ⟨q, m, total, place, bytes, y, marked, rfl, -, -, a3, -, a5, -⟩
  · obtain ⟨y, hy, e⟩ := of_view a z hz; exact (hs y hy).view e
  · rw [Option.mem_def.1 hz] at a
    cases e : look w (toLex (p, n)) with
    | none => simp [e] at a
    | some y =>
      refine Stream.Under.view (z := { (s.stream p n).getD {} with order := y.1, most := y.2 }) ?_ (by simpa [e] using a)
      cases e' : s.stream p n with
      | none => exact ⟨hw w rfl y e, by simp, by simp⟩
      | some t => exact ⟨hw w rfl y e, (hs t e').2⟩
  · exact ((y.take_under marked total place bytes).2 b (hs y a3)).view (by simpa [Option.mem_def.1 hz] using a5)

theorem run_under {s : Streams P} (h : s.Good B) {xs : List (Call P)} (hx : ∀ x ∈ xs, x.Fits B) {p : P} {n : Name} {b : ℕ}
    (hw : ∀ x ∈ (run s xs).2, ∀ w, x.1 = .keep w → ∀ y ∈ look w (toLex (p, n)), y.2 ≤ b)
    (hs : ∀ z ∈ s.stream p n, z.Under b) : ∀ z ∈ (run s xs).1.stream p n, z.Under b := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    exact ih (step_good h (hx x (by simp))).1 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (step_under h (hx x (by simp)) (hw _ List.mem_cons_self) hs)

theorem Streams.Good.stream {s : Streams P} (h : s.Good B) {p : P} {n : Name} {z : Stream} (hz : z ∈ s.stream p n) :
    z.Good B := by
  obtain ⟨l, hl, hz⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 hz)
  exact (h.lanes.2 _ (mem_of_look hl)).streams.2 _ (mem_of_look hz)

theorem bounded : Holds Bounded := by
  intro P _ B s xs h _ hx
  have g := (run_good h hx).1
  refine ⟨fun x hm => have g := g.lanes.2 x hm; ⟨g.times.2.1, g.times.2.2, fun y hy => (g.streams.2 y hy).memory⟩,
    fun p n b h0 hw z hz => ?_, fun x hm p n hf w hw => ?_⟩
  · have u := run_under h hx hw (by simp [h0]) z hz
    have a := (g.stream hz).ahead
    exact spread b _ _ a.1 u.2.1 fun x hx => ⟨(a.2 x hx).1, le_of_lt (a.2 x hx).2.1, (a.2 x hx).2.2.2.1, u.2.2 x hx⟩
  · cases xs with
    | nil => simp [run] at hm
    | cons y xs =>
      obtain rfl : (y, (step s y).2) = x := by simpa [run] using hm
      rcases step_view h (hx y (by simp)) p n with ⟨-, a⟩ | ⟨v, rfl, -⟩ |
        ⟨q, m, total, place, bytes, z, marked, rfl, -, -, a3, -, -, a6⟩
      · simp [a hf] at hw
      · exact hf.elim
      · exact ⟨z, a3, (z.take_under marked total place bytes).1 w (a6 ▸ hw)⟩

/-! ## The window -/
/-- The lane k of the peer p asks for at most W bytes. -/
def Streams.Within (W : ℕ) (p : P) (k : ℕ) (s : Streams P) : Prop := ∀ l ∈ look s.lanes (toLex (p, k)), l.flying ≤ W

theorem Streams.each_within {W : ℕ} {p : P} {k : ℕ} (s : Streams P) (f : P → Lane → Lane × List Message)
    (hf : ∀ l ∈ look s.lanes (toLex (p, k)), (f p l).1.flying ≤ W) : (s.each f).1.Within W p k := by
  intro y hy
  have := look_map s.lanes (fun k l => (f (ofLex k).1 l).1) (toLex (p, k))
  rw [Streams.each, this] at hy
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hy)
  exact hf l hl

theorem Streams.wants_within {W : ℕ} {p : P} {k : ℕ} (w : Wanted P) (hw : Rises w) (hB : ∀ x ∈ w, x.2.2 ≤ B) {s : Streams P}
    (h : s.Good B) (hs : s.Within W p k)
    (hr : ∀ n : Name, n.lane = k → ∀ y ∈ w, y.1 = toLex (p, n) → ∀ z ∈ s.stream p n, y.2.2 ≤ z.most) :
    (w.foldl Streams.want s).Within W p k := by
  induction w generalizing s with
  | nil => exact hs
  | cons x w ih =>
    refine ih hw.tail (fun y hy => hB y (List.mem_cons_of_mem _ hy)) (Streams.want_good h x (hB x (by simp))).1 ?_ ?_
    · obtain ⟨⟨q, m⟩, order, most⟩ := x
      intro y hy
      change y ∈ look (put s.lanes (toLex (q, m.lane)) (((look s.lanes (toLex (q, m.lane))).getD {}).want m order most))
        (toLex (p, k)) at hy
      rw [look_put] at hy
      split_ifs at hy with c
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (toLex.injective c)
        have a := hr m rfl _ List.mem_cons_self rfl
        rw [← Streams.look_getD] at a
        obtain rfl := Option.some.inj (Option.mem_def.1 hy)
        cases e : look s.lanes (toLex (p, m.lane)) with
        | none =>
          rw [e] at a
          exact le_trans (Lane.want_flying (by simp [Rises]) _ _ _ a) (by simp [Lane.flying])
        | some l =>
          rw [e] at a
          exact le_trans (Lane.want_flying (h.lanes.2 _ (mem_of_look e)).streams.1 _ _ _ a) (hs _ e)
      · exact hs y hy
    · intro n hn y hy e
      rw [Streams.want_stream, if_neg (e ▸ ne_of_lt (hw.head y hy))]
      exact hr n hn y (List.mem_cons_of_mem _ hy) e

theorem step_within {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) {p : P} {k : ℕ} (hs : s.Within s.window p k)
    (hr : ∀ w, x = .keep w → ∀ n : Name, n.lane = k → ∀ y ∈ look w (toLex (p, n)), ∀ z ∈ s.stream p n, y.2 ≤ z.most) :
    (step s x).1.Within s.window p k := by
  cases x with
  | keep w =>
    have a := Streams.pruned_good h w
    have b := Streams.wants_good w a.1 hx.2.2
    have c : (w.foldl Streams.want (s.pruned w)).Within s.window p k := by
      refine Streams.wants_within w hx.1 hx.2.2 a.1 (Streams.each_within _ _ fun y hy => ?_) fun n hn y hy e z hz => ?_
      · exact le_trans (Lane.prune_good (h.lanes.2 _ (mem_of_look hy)) _).2.2.2 (hs y hy)
      · rw [Streams.pruned_stream] at hz
        split_ifs at hz
        · exact hr w rfl n hn y.2 (look_of_mem hx.1 (e ▸ hy)) z hz
        · simp at hz
    refine Streams.each_within (w.foldl Streams.want (s.pruned w)) (fun _ l => l.fill s.ticks s.window chunk) fun y hy => ?_
    have t := b.2.2.1.trans a.2.2.1
    exact le_trans (Lane.fill_good (t ▸ b.1.lanes.2 _ (mem_of_look hy)) h.window.2 chunk).2.2.2.2.2 (max_le le_rfl (c y hy))
  | tick =>
    refine Streams.each_within { s with ticks := s.ticks + 1 }
      (fun p l => l.tick (s.ticks + 1) s.window ((look s.busy p).getD 0)) fun y hy => ?_
    exact le_trans (Lane.tick_good (h.ticked.lanes.2 _ (mem_of_look hy)) h.window.2 _).2.2.2 (max_le le_rfl (hs y hy))
  | take q n total place b =>
    simp only [step, Streams.take]
    split
    · exact hs
    · rename_i l e
      intro y hy
      dsimp only at hy
      rw [look_put] at hy
      split_ifs at hy with c
      · obtain rfl := Option.some.inj (Option.mem_def.1 hy)
        exact le_trans (Lane.take_good (h.lanes.2 _ (mem_of_look e)) h.window.2 _ _ total place b hx.2).2.2.1
          (max_le le_rfl (hs _ (c ▸ e)))
      · exact hs y hy
  | serve p n d a => exact hs
  | forget held => exact hs
  | renew n => exact hs
  | close => exact fun y hy => hs y (look_of_mem h.lanes.1 (List.mem_filter.1 (mem_of_look hy)).1)

theorem run_within {s : Streams P} (h : s.Good B) {xs : List (Call P)} (hx : ∀ x ∈ xs, x.Fits B) {p : P} {k : ℕ}
    (hs : s.Within s.window p k) (hr : NoRaise p k s xs) : (run s xs).1.Within s.window p k := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    have a := step_good h (hx x (by simp))
    have b := step_within h (hx x (by simp)) hs hr.1
    have := ih a.1 (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (a.2.2.2 ▸ b) hr.2
    exact a.2.2.2 ▸ this

theorem windowed : Holds Windowed := fun _ _ _ s xs h hw hx =>
  ⟨(run_good h hx).2.2.2.trans hw, fun _ _ hs hr => hw ▸ run_within h hx (hw ▸ hs) (run_log s xs ▸ hr)⟩

/-! ## The wanted streams -/
/-- Each stream is wanted. -/
def Streams.Only (w : Wanted P) (s : Streams P) : Prop :=
  ∀ x ∈ s.lanes, ∀ y ∈ x.2.streams, (look w (toLex ((ofLex x.1).1, y.1))).isSome

theorem Streams.wants_only (w v : Wanted P) (hv : ∀ x ∈ v, (look w x.1).isSome) {s : Streams P} (hs : s.Only w) :
    (v.foldl Streams.want s).Only w := by
  induction v generalizing s with
  | nil => exact hs
  | cons x v ih =>
    refine ih (fun y hy => hv y (List.mem_cons_of_mem _ hy)) fun y hy z hz => ?_
    rcases mem_put.1 hy with rfl | ⟨hy, -⟩
    · rcases mem_put.1 hz with rfl | ⟨hz, -⟩
      · exact hv x (by simp)
      · cases e : look s.lanes (toLex ((ofLex x.1).1, (ofLex x.1).2.lane)) with
        | none => simp [e] at hz
        | some l => rw [e] at hz; exact hs _ (mem_of_look e) z hz
    · exact hs y hy z hz

theorem exact : Holds Exact := by
  intro P _ B s xs h _ hx w out hl
  obtain ⟨ys, rfl, e⟩ := run_last hl
  have g := (run_good h fun x hm => hx x (List.mem_append_left _ hm)).1
  have hw : (Call.keep w).Fits B := hx _ (by simp)
  rw [e]
  generalize (run s ys).1 = t at g
  refine ⟨fun p n => ?_, ?_⟩
  · have a := congrArg (Option.map fun v => (v.1, v.2.1)) (Streams.keep_view t w hw.1 p n)
    simp only [Option.map_map, Function.comp_def, Stream.view] at a
    simpa [step] using a
  · have a := Streams.pruned_good g w
    have b := Streams.wants_good w a.1 hw.2.2
    have c : (w.foldl Streams.want (t.pruned w)).Only w := by
      refine Streams.wants_only w w (fun x hm => by rw [look_of_mem hw.1 (k := x.1) (v := x.2) hm]; rfl) fun y hy z hz => ?_
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      exact (List.mem_filter.1 hz).2
    intro y hy z hz
    obtain ⟨x, hm, rfl⟩ := List.mem_map.1 hy
    have k := (Lane.fill_good ((b.2.2.1.trans a.2.2.1) ▸ b.1.lanes.2 x hm) g.window.2 chunk).2.1
    have : z.1 ∈ x.2.streams.map (·.1) := k ▸ List.mem_map_of_mem hz
    obtain ⟨z', hz', e'⟩ := List.mem_map.1 this
    exact e' ▸ c x hm z' hz'

/-! ## Waits -/
theorem Lane.askAll_heard (now : ℕ) (n : Name) (names : List Name) (l : Lane) {room : ℕ} (again : ℕ) {s : Stream}
    (hs : look l.streams n = some s) (hr : chunk ≤ room) : (Lane.askAll now (n :: names) l room again).1.heard = now := by
  obtain ⟨⟨s', a, room', again'⟩, e⟩ := Option.isSome_iff_exists.1 (s.ask_isSome (now := now) hr again)
  simp only [Lane.askAll, hs, Option.bind_some, e]
  rcases (Lane.askAll_same now names { l with streams := put l.streams n s', heard := now } room' again').2.2.2.2.2 with h | h
  · rw [h]
  · exact h

theorem Lane.not_missed {l : Lane} {now : ℕ} (c : l.missed now = []) {y} (hy : y ∈ l.streams) (ho : y.2.upTo.isSome) :
    now < y.2.since + l.wait := by
  by_contra d
  have : y.1 ∈ l.missed now := List.mem_map_of_mem (List.mem_filter.2 ⟨hy, by simp [Lane.due, ho]; omega⟩)
  simp [c] at this

theorem Lane.tick_awake {l : Lane} {now window : ℕ} (h : l.Good B now) (hw : chunk ≤ window) (busy : ℕ)
    (ho : (l.tick now window busy).1.stale ≠ [] ∨ ∃ y ∈ (l.tick now window busy).1.streams, y.2.upTo.isSome) :
    now < max (l.tick now window busy).1.heard (l.tick now window busy).1.came + 272 := by
  rw [Lane.tick_eq] at ho ⊢
  split_ifs at ho ⊢ with c
  · rcases c with c | c
    · have := h.times
      have := l.oldest_le.1
      simp only [Lane.ends, refill] at c ⊢; omega
    · rcases ho with ho | ⟨y, hy, ho⟩
      · have := h.times
        have : ¬ l.came + l.wait ≤ now := fun d => ho (List.length_eq_zero_iff.1 (by rw [← c.2, Lane.kept, if_pos d]; rfl))
        dsimp only; omega
      · have := h.times
        have := h.since y hy
        have := Lane.not_missed c.1 hy ho
        dsimp only; omega
  have came : ((l.closed now).fill now window chunk).1.came = l.came := Lane.askAll_came ..
  by_cases silent : l.heard + l.wait ≤ now ∧ l.came + l.wait ≤ now
  swap
  · have := h.times
    have : ((l.closed now).fill now window chunk).1 = l.closed now ∨ ((l.closed now).fill now window chunk).1.heard = now :=
      (Lane.askAll_same ..).2.2.2.2.2
    have : ((l.closed now).fill now window chunk).1.heard = l.heard ∨ ((l.closed now).fill now window chunk).1.heard = now :=
      this.imp_left fun e => by rw [e]; rfl
    dsimp only; omega
  · have g := Lane.closed_good h now
    have q := Lane.closed_silent h silent.1 silent.2
    have w := Lane.waiting_spec g.streams.1
    cases e : (l.closed now).waiting with
    | nil =>
      exfalso
      have f : (l.closed now).fill now window chunk = (l.closed now, []) := by rw [Lane.fill, e]; rfl
      rcases ho with ho | ⟨y, hy, ho⟩
      · have : l.gaveWay now window ≠ [] := fun z => ho (by simp only [z, f, q.2.1, List.foldl_nil])
        obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ this
        obtain ⟨x, hx, -⟩ := List.mem_map.1 (Lane.mem_gaveWay.1 hn).1
        have a := List.mem_filter.1 hx
        have d : x.2.done = false := by
          by_contra d
          have := ((h.streams.2 x a.1).done (by simpa using d)).2.2
          simp [this, Lane.due] at a
        have : x.1 ∈ (l.closed now).waiting := (w.2.2 x.1).2
          ⟨_, look_of_mem g.streams.1 (List.mem_map.2 ⟨x, a.1, rfl⟩), by simp [Lane.shut, a.2, Stream.waiting, d]⟩
        simp [e] at this
      · rw [f] at hy
        simp [q.1 y hy] at ho
    | cons n names =>
      obtain ⟨s, hs, -⟩ := (w.2.2 n).1 (by simp [e])
      have : ((l.closed now).fill now window chunk).1.heard = now := by
        rw [Lane.fill, e]; exact Lane.askAll_heard _ _ _ _ _ hs (by rw [q.2.2]; exact hw)
      dsimp only; omega

/-- The lane has an open request. -/
def Lane.Opened (l : Lane) : Prop := ∃ y ∈ l.streams, y.2.upTo.isSome

theorem Lane.askAll_opened (now : ℕ) (names : List Name) (l : Lane) (room again : ℕ) (h : l.Opened) :
    (Lane.askAll now names l room again).1.Opened := by
  induction names generalizing l room again with
  | nil => exact h
  | cons n names ih =>
    unfold Lane.askAll
    split
    · exact h
    · rename_i s a room' again' e
      obtain ⟨s0, -, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨place, count, twice, g, -, -, -, -, -, hs, -⟩ := Stream.ask_some e
      exact ih _ _ _ ⟨(n, s), mem_put.2 (.inl rfl), by rw [hs]; rfl⟩

theorem Lane.fill_awaits {l : Lane} (h : Rises l.streams) (now : ℕ) {window : ℕ} (hw : chunk ≤ window) (again : ℕ)
    (hd : ∃ y ∈ (l.fill now window again).1.streams, y.2.done = false) (hr : Rises (l.fill now window again).1.streams) :
    l.stale ≠ [] ∨ (l.fill now window again).1.Opened := by
  by_cases c1 : l.stale = []
  swap
  · exact .inl c1
  right
  by_cases c2 : l.Opened
  · exact Lane.askAll_opened _ _ _ _ _ c2
  have none : ∀ y ∈ l.streams, y.2.upTo = none := fun y hy => by
    by_contra c; exact c2 ⟨y, hy, Option.isSome_iff_ne_none.2 c⟩
  have f : l.flying = 0 := by
    have : (l.streams.map (·.2.flying)).sum = 0 := List.sum_eq_zero fun v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      simp [Stream.flying, none x hx]
    simp [Lane.flying, this, c1]
  obtain ⟨y, hy, hd⟩ := hd
  obtain ⟨z, hz, e⟩ := of_view (l.fill_view now window again y.1) y.2 (look_of_mem hr hy)
  have w := Lane.waiting_spec h
  have m : y.1 ∈ l.waiting := (w.2.2 _).2
    ⟨z, hz, by simp [Stream.waiting, show z.upTo = Option.none from none _ (mem_of_look hz), ← (Stream.view_eq e).2.2.2, hd]⟩
  cases e' : l.waiting with
  | nil => simp [e'] at m
  | cons n names =>
    obtain ⟨s, hs, -⟩ := (w.2.2 n).1 (by simp [e'])
    obtain ⟨⟨s', a, room', again'⟩, ea⟩ := Option.isSome_iff_exists.1 (s.ask_isSome (now := now) (room := window - l.flying) (by omega) again)
    obtain ⟨place, count, twice, g, -, -, -, -, -, hs', -⟩ := Stream.ask_some ea
    simp only [Lane.fill, e', Lane.askAll, hs, Option.bind_some, ea]
    exact Lane.askAll_opened _ _ _ _ _ ⟨(n, s'), mem_put.2 (.inl rfl), by rw [hs']; rfl⟩

/-- If the lane has a stream that lacks bytes, it has an open request or a mark. -/
def Lane.Alive (l : Lane) : Prop := (∃ y ∈ l.streams, y.2.done = false) → l.Awaits

theorem Lane.fill_alive {l : Lane} {now window : ℕ} (h : l.Good B now) (hw : chunk ≤ window ∧ window ≤ 255 * chunk)
    (again : ℕ) : (l.fill now window again).1.Alive := fun hd =>
  have g := Lane.fill_good h hw.2 again
  (Lane.fill_awaits h.streams.1 now hw.1 again hd g.1.streams.1).imp (fun c => g.2.2.1 ▸ c) id

theorem Lane.tick_alive {l : Lane} {now window : ℕ} (h : l.Good B now) (hw : chunk ≤ window ∧ window ≤ 255 * chunk)
    (busy : ℕ) (ha : l.Alive) : (l.tick now window busy).1.Alive := by
  rw [Lane.tick_eq]
  split_ifs
  · exact ha
  · intro hd
    refine (Lane.fill_alive (Lane.closed_good h now) hw chunk hd).imp_left ?_
    generalize ((l.closed now).fill now window chunk).1.stale = stale
    induction l.gaveWay now window generalizing stale with
    | nil => exact id
    | cons x xs ih =>
      refine fun c => ih _ ?_
      unfold Lane.addMark
      dsimp only
      split_ifs
      exacts [List.ne_nil_of_mem (mem_put.2 (.inl rfl)), c]

theorem Lane.note_alive {l : Lane} (now : ℕ) (n : Name) (total len : ℕ) (ha : l.Alive)
    (hk : (l.note now n total len).2 = false) : (l.note now n total len).1.Alive := by
  unfold Lane.note at hk ⊢
  split
  · exact ha
  · rename_i bytes words first e
    simp only [e] at hk
    intro _
    left
    simp only [hk, Bool.false_eq_true, if_false]
    exact List.ne_nil_of_mem (mem_put.2 (.inl rfl))

theorem Lane.take_alive {l : Lane} {now window : ℕ} (h : l.Good B now) (hw : chunk ≤ window ∧ window ≤ 255 * chunk)
    (n : Name) (marked : Bool) (total place : ℕ) (bytes : Bytes) (hb : bytes.length ≤ chunk) (ha : l.Alive) :
    (l.take now window n marked total place bytes).1.Alive := by
  have a := Lane.note_good h n total bytes.length
  rcases l.take_cases now window n marked total place bytes with ⟨e, k⟩ | e | ⟨s, how, t, -, hs, hd, hp, ht, e⟩ <;> rw [e]
  · exact Lane.note_alive _ _ _ _ ha k
  · exact Lane.fill_alive a.1 hw _
  · exact Lane.fill_alive (Lane.took_good (l := l) a.1 (Lane.note_at now n total bytes.length hs)
      (h.streams.2 _ (mem_of_look hs)) hd how total hp hb (h.soon hs ht.2)).1 hw _

theorem step_alive {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) (ha : ∀ y ∈ s.lanes, y.2.Alive) :
    ∀ y ∈ (step s x).1.lanes, y.2.Alive := by
  cases x with
  | keep w =>
    have a := Streams.pruned_good h w
    have b := Streams.wants_good w a.1 hx.2.2
    intro y hy
    obtain ⟨x, hm, rfl⟩ := List.mem_map.1 hy
    exact Lane.fill_alive ((b.2.2.1.trans a.2.2.1) ▸ b.1.lanes.2 x hm) h.window chunk
  | tick =>
    intro y hy
    obtain ⟨x, hm, rfl⟩ := List.mem_map.1 hy
    exact Lane.tick_alive (h.ticked.lanes.2 x hm) h.window _ (ha x hm)
  | take q n total place b =>
    simp only [step, Streams.take]
    split
    · exact ha
    · rename_i l e
      intro y hy
      rcases mem_put.1 hy with rfl | ⟨hy, -⟩
      · exact Lane.take_alive (h.lanes.2 _ (mem_of_look e)) h.window _ _ total place b hx.2 (ha _ (mem_of_look e))
      · exact ha y hy
  | serve p n d a => exact ha
  | forget held => exact ha
  | renew n => exact ha
  | close => exact fun y hy => ha y (List.mem_filter.1 hy).1

theorem run_alive {s : Streams P} (h : s.Good B) {xs : List (Call P)} (hx : ∀ x ∈ xs, x.Fits B)
    (ha : ∀ y ∈ s.lanes, y.2.Alive) : ∀ y ∈ (run s xs).1.lanes, y.2.Alive := by
  induction xs generalizing s with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (step_good h (hx x (by simp))).1 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (step_alive h (hx x (by simp)) ha)

theorem Lane.askAll_since (now : ℕ) (names : List Name) (l : Lane) (room again : ℕ) (n : Name) :
    look (Lane.askAll now names l room again).1.streams n = look l.streams n ∨
      ∃ z, look (Lane.askAll now names l room again).1.streams n = some z ∧ z.since = now := by
  induction names generalizing l room again with
  | nil => exact .inl rfl
  | cons m names ih =>
    unfold Lane.askAll
    split
    · exact .inl rfl
    · rename_i s a room' again' e
      obtain ⟨s0, -, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨place, count, twice, g, -, -, -, -, -, hs, -⟩ := Stream.ask_some e
      rcases ih { l with streams := put l.streams m s, heard := now } room' again' with c | c
      · dsimp only at c ⊢
        rw [c, look_put]
        split_ifs
        · exact .inr ⟨s, rfl, by rw [hs]⟩
        · exact .inl rfl
      · exact .inr c

theorem Lane.tick_since {l : Lane} {now window : ℕ} (h : l.Good B now) (hw : window ≤ 255 * chunk) (busy : ℕ) :
    ∀ y ∈ (l.tick now window busy).1.streams, y.2.upTo.isSome → now < y.2.since + 272 := by
  have g := (Lane.tick_good h hw busy).1.streams.1
  revert g
  rw [Lane.tick_eq]
  split_ifs with c
  · intro _ y hy ho
    rcases c with c | c
    · have := h.times
      have := l.oldest_le.2 y hy ho
      simp only [Lane.ends, refill] at c; omega
    · have := h.times
      have := Lane.not_missed c.1 hy ho
      omega
  · intro g y hy ho
    have e : look ((l.closed now).fill now window chunk).1.streams y.1 = some y.2 := look_of_mem g hy
    rcases Lane.askAll_since now (l.closed now).waiting (l.closed now) (window - (l.closed now).flying) chunk y.1 with d | ⟨z, d, hz⟩
    · have e' : look (l.closed now).streams y.1 = some y.2 := d.symm.trans e
      rw [Lane.closed_look] at e'
      obtain ⟨u, -, hu⟩ := Option.map_eq_some_iff.1 e'
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ho
      have a := l.shut_same now u
      rw [hu] at a
      have := (a.2.2.2 k hk).2
      have := a.2.1
      have := h.times
      omega
    · obtain rfl : z = y.2 := Option.some.inj (d.symm.trans e)
      omega

end Refine.ChainStreams.Spec
