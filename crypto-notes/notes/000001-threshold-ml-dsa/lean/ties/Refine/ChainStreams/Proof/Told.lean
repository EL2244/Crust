import Refine.ChainStreams.Proof.Reader
import Refine.ChainStreams.Proof.Drawn
/-! # Messages follow the state -/
namespace Refine.ChainStreams.Spec
open Common (Bytes)
variable {B : ℕ} {P : Type} [LinearOrder P]

/-- The messages hold a request for chunks of n up to e. -/
def Wants (o : List Message) (n : Name) (e : ℕ) : Prop :=
  ∃ a : Asked, Message.want n a ∈ o ∧ 0 < a.count ∧ a.place + a.count * chunk = e

/-- The first k names get one request each, and the others stay as they are. -/
theorem Lane.askAll_told (now : ℕ) (names : List Name) (hn : names.Nodup) (l : Lane) (room again : ℕ) : ∃ k,
    (∀ n, n ∉ names.take k → look (Lane.askAll now names l room again).1.streams n = look l.streams n ∧
      ∀ a, Message.want n a ∉ (Lane.askAll now names l room again).2) ∧
    ∀ n ∈ names.take k, ∃ z, ∃ a : Asked, look (Lane.askAll now names l room again).1.streams n = some z ∧
      z.upTo = some (a.place + a.count * chunk) ∧ 0 < a.count ∧
      ∀ a', Message.want n a' ∈ (Lane.askAll now names l room again).2 ↔ a' = a := by
  induction names generalizing l room again with
  | nil => exact ⟨0, by simp [Lane.askAll], by simp⟩
  | cons m names ih =>
    unfold Lane.askAll
    split
    · exact ⟨0, by simp, by simp⟩
    · rename_i s a room' again' e
      obtain ⟨s0, -, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨place, count, twice, g, -, -, c0, -, -, hs, ha, -⟩ := Stream.ask_some e
      have hm := List.nodup_cons.1 hn
      obtain ⟨k, h1, h2⟩ := ih hm.2 { l with streams := put l.streams m s, heard := now } room' again'
      refine ⟨k + 1, fun n hk => ?_, fun n hk => ?_⟩
      · rw [List.take_succ_cons, List.mem_cons, not_or] at hk
        obtain ⟨a1, a2⟩ := h1 n hk.2
        refine ⟨by rw [a1]; dsimp only; rw [look_put, if_neg hk.1], fun a' c => ?_⟩
        rcases List.mem_cons.1 c with c | c
        · exact hk.1 (Message.want.inj c).1
        · exact a2 a' c
      · rw [List.take_succ_cons, List.mem_cons] at hk
        rcases hk with rfl | hk
        · obtain ⟨a1, a2⟩ := h1 n fun c => hm.1 (List.mem_of_mem_take c)
          refine ⟨s, a, by rw [a1]; dsimp only; rw [look_put, if_pos rfl], by rw [hs, ha], by rw [ha]; exact Nat.pos_of_ne_zero c0,
            fun a' => ⟨fun c => ?_, fun c => c ▸ List.mem_cons_self⟩⟩
          rcases List.mem_cons.1 c with c | c
          · exact (Message.want.inj c).2
          · exact absurd c (a2 a')
        · obtain ⟨z, b, b1, b2, b3, b4⟩ := h2 n hk
          refine ⟨z, b, b1, b2, b3, fun a' => ?_⟩
          rw [List.mem_cons, b4]
          refine ⟨fun c => c.resolve_left fun c => hm.1 ?_, .inr⟩
          rw [← (Message.want.inj c).1]; exact List.mem_of_mem_take hk

theorem Lane.waiting_sorted {l : Lane} (h : Rises l.streams) :
    l.waiting.Pairwise fun a b => ∀ x ∈ look l.streams a, ∀ y ∈ look l.streams b, x.order ≤ y.order := by
  unfold Lane.waiting
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_insertionSort (· ≤ ·) _)
  intro u v hu hv le x hx y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ((List.perm_insertionSort _ _).subset hu)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ((List.perm_insertionSort _ _).subset hv)
  have ea := look_of_mem h (k := a.1) (v := a.2) (List.mem_filter.1 ha).1
  have eb := look_of_mem h (k := b.1) (v := b.2) (List.mem_filter.1 hb).1
  obtain rfl : a.2 = x := Option.some.inj (ea.symm.trans hx)
  obtain rfl : b.2 = y := Option.some.inj (eb.symm.trans hy)
  rcases Prod.Lex.toLex_le_toLex.1 le with c | c
  · rcases Prod.Lex.toLex_lt_toLex.1 c with c | c
    exacts [c.le, c.1.le]
  · exact (Prod.mk.inj (toLex.injective c.1)).1.le

/-- What the messages o say of the step from the lane l to the lane l'. -/
structure Lane.Tells (l l' : Lane) (o : List Message) : Prop where
  opened : ∀ n, ∀ z ∈ look l'.streams n, ∀ e ∈ z.upTo, (∃ y ∈ look l.streams n, y.upTo = some e) ∨ Wants o n e
  asked : ∀ n e, Wants o n e → ∃ z ∈ look l'.streams n, z.upTo = some e
  first : ∀ n, ∀ z ∈ look l'.streams n, z.waiting → ∀ m, ∀ y ∈ look l'.streams m, z.order < y.order →
    (∃ e, Wants o m e) → ∃ e, Wants o n e

theorem Lane.Tells.rest (l : Lane) : l.Tells l [] :=
  ⟨fun _ z hz _ he => .inl ⟨z, hz, he⟩, by simp [Wants], by simp [Wants]⟩

theorem Lane.fill_tells {l : Lane} (h : Rises l.streams) (now window again : ℕ) :
    l.Tells (l.fill now window again).1 (l.fill now window again).2 ∧
      ∀ n, ∀ y ∈ look l.streams n, y.upTo.isSome → ((look (l.fill now window again).1.streams n).bind (·.upTo)).isSome := by
  have w := Lane.waiting_spec h
  have view := l.fill_view now window again
  obtain ⟨k, h1, h2⟩ := Lane.askAll_told now l.waiting w.1 l (window - l.flying) again
  change ∀ n, _ → look (l.fill now window again).1.streams n = _ ∧ ∀ a, _ ∉ (l.fill now window again).2 at h1
  change ∀ n ∈ _, ∃ z, ∃ a : Asked, look (l.fill now window again).1.streams n = _ ∧ _ ∧ _ ∧
    ∀ a', _ ∈ (l.fill now window again).2 ↔ _ at h2
  have among : ∀ n e, Wants (l.fill now window again).2 n e → n ∈ l.waiting.take k := fun n e ⟨a, ha, _⟩ =>
    by_contra fun c => (h1 n c).2 a ha
  have wants : ∀ n ∈ l.waiting.take k, ∃ z ∈ look (l.fill now window again).1.streams n, ∃ e, z.upTo = some e ∧
      Wants (l.fill now window again).2 n e := fun n hn => by
    obtain ⟨z, a, b1, b2, b3, b4⟩ := h2 n hn
    exact ⟨z, b1, _, b2, a, (b4 a).2 rfl, b3, rfl⟩
  refine ⟨⟨fun n z hz e he => ?_, fun n e hw => ?_, fun n z hz hw m y hy lt ⟨e, he⟩ => ?_⟩, fun n y hy ho => ?_⟩
  · by_cases c : n ∈ l.waiting.take k
    · obtain ⟨z', hz', e', he', hw⟩ := wants n c
      obtain rfl : z' = z := Option.some.inj (hz'.symm.trans hz)
      obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
      exact .inr hw
    · exact .inl ⟨z, (h1 n c).1 ▸ hz, he⟩
  · obtain ⟨z, a, b1, b2, -, b4⟩ := h2 n (among n e hw)
    obtain ⟨a', ha', -, rfl⟩ := hw
    exact ⟨z, b1, by rw [b2, (b4 a').1 ha']⟩
  · by_cases c : n ∈ l.waiting.take k
    · obtain ⟨_, -, e', -, hw⟩ := wants n c
      exact ⟨e', hw⟩
    exfalso
    have hz' : look l.streams n = some z := (h1 n c).1 ▸ hz
    have later : n ∈ l.waiting.drop k := by
      have := (w.2.2 n).2 ⟨z, hz', hw⟩
      rw [← List.take_append_drop k l.waiting, List.mem_append] at this
      exact this.resolve_left c
    obtain ⟨y', hy', ev⟩ := of_view (view m) y hy
    have sorted := Lane.waiting_sorted h
    rw [← List.take_append_drop k l.waiting, List.pairwise_append] at sorted
    have := sorted.2.2 m (among m e he) n later y' hy' z hz'
    have : y.order = y'.order := congrArg (·.1) ev
    omega
  · by_cases c : n ∈ l.waiting.take k
    · obtain ⟨z, hz, e, he, -⟩ := wants n c
      rw [Option.mem_def.1 hz]; simp [he]
    · rw [(h1 n c).1, Option.mem_def.1 hy]; exact ho

/-- The lane before the step may be any one whose open requests hold those of the first, and withdrawals may come first. -/
theorem Lane.Tells.from {l l0 l' l'' : Lane} {o : List Message} (h : l.Tells l' o) (names : List Name)
    (hl : ∀ n, ∀ y ∈ look l.streams n, ∀ e ∈ y.upTo, ∃ y' ∈ look l0.streams n, y'.upTo = some e) (hs : l''.streams = l'.streams) :
    l0.Tells l'' (names.map withdrawal ++ o) := by
  have e : ∀ n e, Wants (names.map withdrawal ++ o) n e ↔ Wants o n e := fun n e => by
    refine ⟨fun ⟨a, ha, c⟩ => ⟨a, ?_, c⟩, fun ⟨a, ha, c⟩ => ⟨a, List.mem_append_right _ ha, c⟩⟩
    refine (List.mem_append.1 ha).resolve_left fun d => ?_
    obtain ⟨m, -, d⟩ := List.mem_map.1 d
    have := (Message.want.inj d).2
    subst this
    exact absurd c.1 (lt_irrefl 0)
  refine ⟨fun n z hz k hk => ?_, ?_, ?_⟩
  · rw [e]
    exact (h.opened n z (hs ▸ hz) k hk).imp_left fun ⟨y, hy, c⟩ => hl n y hy k c
  · simp only [e, hs]; exact h.asked
  · simp only [e, hs]; exact h.first

theorem Lane.tick_tells {l : Lane} {now : ℕ} (h : l.Good B now) (window busy : ℕ) :
    l.Tells (l.tick now window busy).1 (l.tick now window busy).2 ∧ ∀ n, ∀ y ∈ look l.streams n, y.upTo.isSome →
      (look (l.tick now window busy).1.streams n).bind (·.upTo) = none → withdrawal n ∈ (l.tick now window busy).2 := by
  rw [Lane.tick_eq]
  split_ifs
  · refine ⟨.rest l, fun n y hy ho c => ?_⟩
    rw [Option.mem_def.1 hy, Option.bind_some] at c
    simp [c] at ho
  · have e : (l.gaveWay now window).map (withdrawal ·.1) = ((l.gaveWay now window).map (·.1)).map withdrawal := by simp
    have f := Lane.fill_tells (Lane.closed_good h now).streams.1 now window chunk
    refine ⟨e ▸ f.1.from _ (fun n y hy e he => ?_) rfl, fun n y hy ho c => List.mem_append_left _ ?_⟩
    · rw [Lane.closed_look] at hy
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hy)
      exact ⟨u, hu, ((l.shut_same now u).2.2.2 e he).1⟩
    · have v := ((l.closed now).fill_view now window chunk n).trans (l.closed_view now n)
      have due : l.due now y := by
        by_contra d
        have := f.2 n (l.shut now y) (by rw [Lane.closed_look, Option.mem_def.1 hy]; rfl) (by rw [Lane.shut, if_neg d]; exact ho)
        change (look ((l.closed now).fill now window chunk).1.streams n).bind _ = none at c
        simp [c] at this
      cases d : look ((l.closed now).fill now window chunk).1.streams n with
      | none => simp [d, Option.mem_def.1 hy] at v
      | some z =>
        have c : z.upTo = none := by simpa [d] using c
        exact List.mem_map.2 ⟨(n, z), Lane.mem_gaveWay.2
          ⟨List.mem_map.2 ⟨(n, y), List.mem_filter.2 ⟨mem_of_look hy, due⟩, rfl⟩, d, c⟩, rfl⟩

theorem Stream.take_upTo (s : Stream) (marked : Bool × Bool) (total place : ℕ) (bytes : Bytes) :
    ∀ e ∈ (s.take marked total place bytes).1.upTo, s.upTo = some e := by
  have a : (s.placed total place bytes).1.upTo = s.upTo := by
    unfold Stream.placed
    split_ifs
    exacts [(Stream.append_same ..).2.2.1, rfl, rfl]
  rw [Stream.take_eq, ← a]
  intro e he
  unfold Stream.judge at he
  split_ifs at he
  · simp at he
  · simp at he
  · exact (Option.mem_filter_iff.1 he).1

theorem Lane.take_tells {l : Lane} (h : Rises l.streams) (now window : ℕ) (n : Name) (marked : Bool) (total place : ℕ)
    (bytes : Bytes) : l.Tells (l.take now window n marked total place bytes).1 (l.take now window n marked total place bytes).2.1 := by
  have hs := l.note_streams now n total bytes.length
  have back : ∀ {b}, Retimed l.streams b → ∀ m, ∀ y ∈ look b m, ∀ e ∈ y.upTo, ∃ y' ∈ look l.streams m, y'.upTo = some e := by
    intro b r m y hy e he
    obtain ⟨t, d⟩ := r.look m
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (d ▸ Option.mem_def.1 hy)
    exact ⟨x, hx, he⟩
  rcases l.take_cases now window n marked total place bytes with ⟨e, -⟩ | e | ⟨s, how, t, -, h1, -, -, -, e⟩ <;> rw [e]
  · exact (Lane.Tells.rest _).from [] (back hs) rfl
  · exact (Lane.fill_tells (hs.rises h) now window chunk).1.from [] (back hs) rfl
  · have hr := hs.trans (Lane.renew_streams _ s.sent.1 now)
    refine (Lane.fill_tells (l := l.took _ now n s how total place bytes t) (Rises.put (hr.rises h) _ _) now window _).1.from []
      (fun m y hy k hk => ?_) rfl
    simp only [Lane.took, look_put] at hy
    split_ifs at hy with c
    · obtain rfl := Option.some.inj (Option.mem_def.1 hy)
      exact ⟨s, c ▸ h1, s.take_upTo _ _ _ _ k hk⟩
    · exact back hr m y hy k hk

/-- Each lane of t came from a lane whose open requests are those of s, by messages among out, and each request of out
is among these messages. -/
structure Spread (s t : Streams P) (out : Out P) : Prop where
  each : ∀ x ∈ t.lanes, ∃ l o, Lane.Tells l x.2 o ∧ (∀ m ∈ o, ((ofLex x.1).1, m) ∈ out.1) ∧
    ∀ p (n : Name), x.1 = toLex (p, n.lane) → ∀ y ∈ look l.streams n, ∀ e ∈ y.upTo, ∃ y' ∈ s.stream p n, y'.upTo = some e
  all : ∀ p n e, Asks out p n e → ∃ x ∈ t.lanes, (ofLex x.1).1 = p ∧ ∃ l o, Lane.Tells l x.2 o ∧
    (∀ m ∈ o, (p, m) ∈ out.1) ∧ Wants o n e

theorem Streams.stream_of_mem {s : Streams P} (h : Rises s.lanes) {x} (hx : x ∈ s.lanes) {p : P} {n : Name}
    (e : x.1 = toLex (p, n.lane)) : s.stream p n = look x.2.streams n := by
  rw [Streams.stream, ← e, look_of_mem h (k := x.1) (v := x.2) hx]; rfl

theorem Spread.still {s t : Streams P} {out : Out P} (h : Rises s.lanes) (ht : ∀ x ∈ t.lanes, x ∈ s.lanes)
    (ho : ∀ p n a, (p, Message.want n a) ∉ out.1) : Spread s t out :=
  ⟨fun x hx => ⟨x.2, [], .rest _, by simp, fun _ _ e y hy _ he => ⟨y, Streams.stream_of_mem h (ht x hx) e ▸ hy, he⟩⟩,
    fun p n _ ⟨a, ha, _⟩ => absurd ha (ho p n a)⟩

theorem Spread.ofEach {s T : Streams P} (h : Rises T.lanes) (f : P → Lane → Lane × List Message)
    (hf : ∀ x ∈ T.lanes, x.2.Tells (f (ofLex x.1).1 x.2).1 (f (ofLex x.1).1 x.2).2) (first : List (P × Message))
    (h0 : ∀ p n a, (p, Message.want n a) ∈ first → a.count = 0)
    (hs : ∀ p n, ∀ y ∈ T.stream p n, ∀ e ∈ y.upTo, ∃ y' ∈ s.stream p n, y'.upTo = some e) :
    Spread s (T.each f).1 (first ++ (T.each f).2, none) := by
  have sent : ∀ x ∈ T.lanes, ∀ m ∈ (f (ofLex x.1).1 x.2).2, ((ofLex x.1).1, m) ∈ first ++ (T.each f).2 := fun x hx m hm =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hm⟩)
  refine ⟨fun y hy => ?_, fun p n e ⟨a, ha, c⟩ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨x.2, _, hf x hx, sent x hx, fun p n e z hz => hs p n z (Streams.stream_of_mem h hx e ▸ hz)⟩
  · rcases List.mem_append.1 ha with ha | ha
    · have := h0 p n a ha; omega
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 ha
    obtain ⟨m, hm, d⟩ := List.mem_map.1 hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj d
    exact ⟨_, List.mem_map_of_mem hx, rfl, x.2, _, hf x hx, sent x hx, a, hm, c⟩

theorem step_spread {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) : Spread s (step s x).1 (step s x).2 := by
  cases x with
  | keep w =>
    have a := Streams.pruned_good h w
    have b := Streams.wants_good w a.1 hx.2.2
    refine Spread.ofEach b.1.lanes.1 (fun _ l => l.fill s.ticks s.window chunk)
      (fun y hy => (Lane.fill_tells (b.1.lanes.2 y hy).streams.1 _ _ _).1) _ (fun p n c hc => ?_) fun p n y hy e he => ?_
    · obtain ⟨y, -, hm⟩ := List.mem_flatMap.1 hc
      obtain ⟨m, hm, d⟩ := List.mem_map.1 hm
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hm
      rw [← (Message.want.inj (Prod.mk.inj d).2).2]
    · rw [Streams.wants_stream w hx.1, Streams.pruned_stream] at hy
      cases c : look w (toLex (p, n)) with
      | none => simp [c] at hy
      | some v =>
        simp only [c, Option.isSome_some, if_true] at hy
        obtain rfl := Option.some.inj (Option.mem_def.1 hy)
        cases d : s.stream p n with
        | none => simp [d] at he
        | some z => exact ⟨z, rfl, by simpa [d] using he⟩
  | tick =>
    exact Spread.ofEach (T := { s with ticks := s.ticks + 1 }) h.lanes.1
      (fun p l => l.tick (s.ticks + 1) s.window ((look s.busy p).getD 0))
      (fun y hy => (Lane.tick_tells (h.ticked.lanes.2 y hy) _ _).1) [] (by simp) fun _ _ y hy _ he => ⟨y, hy, he⟩
  | take q m total place b =>
    simp only [step, Streams.take]
    generalize m.as (m.kind % 128) = m'
    split
    · exact .still h.lanes.1 (fun _ c => c) (by simp)
    rename_i l e
    have mem := mem_of_look e
    have t := Lane.take_tells (h.lanes.2 _ mem).streams.1 s.ticks s.window m' (128 ≤ m.kind) total place b
    refine ⟨fun y hy => ?_, fun p n k ⟨a, ha, c⟩ => ?_⟩
    · rcases mem_put.1 hy with rfl | ⟨hy, -⟩
      · exact ⟨l, _, t, fun _ hm => List.mem_map_of_mem hm,
          fun p n d z hz k hk => ⟨z, Streams.stream_of_mem h.lanes.1 mem d ▸ hz, hk⟩⟩
      · exact ⟨y.2, [], .rest _, by simp, fun p n d z hz k hk => ⟨z, Streams.stream_of_mem h.lanes.1 hy d ▸ hz, hk⟩⟩
    · obtain ⟨v, hv, d⟩ := List.mem_map.1 ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj d
      exact ⟨_, mem_put.2 (.inl rfl), rfl, l, _, t, fun _ hm => List.mem_map_of_mem hm, a, hv, c⟩
  | serve q m d a =>
    refine .still h.lanes.1 (fun _ c => c) fun p n a' c => ?_
    obtain ⟨v, hv, e⟩ := List.mem_map.1 c
    obtain ⟨k, -, -, z | z⟩ := (Streams.draw_true ..).2 v hv <;> simp [z] at e
  | forget held => exact .still h.lanes.1 (fun _ c => c) (by simp [step])
  | renew m => exact .still h.lanes.1 (fun _ c => c) (by simp [step])
  | close => exact .still h.lanes.1 (fun _ c => (List.mem_filter.1 c).1) (by simp [step])

theorem step_withdraws {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) (hk : x.isTick ∨ ∃ w, x = .keep w)
    (p : P) (n : Name) : ∀ y ∈ s.stream p n, y.upTo.isSome → ((step s x).1.stream p n).bind (·.upTo) = none →
      (p, withdrawal n) ∈ (step s x).2.1 := by
  intro y hy ho c
  obtain ⟨l, hl, hy'⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 hy)
  have mem := mem_of_look hl
  rcases hk with hk | ⟨w, rfl⟩
  · obtain rfl : x = .tick := by cases x <;> simp [Call.isTick] at hk ⊢
    have e := Streams.each_stream { s with ticks := s.ticks + 1 }
      (fun p l => l.tick (s.ticks + 1) s.window ((look s.busy p).getD 0)) p n
    simp only [hl, Option.bind_some] at e
    exact List.mem_flatMap.2 ⟨_, mem, List.mem_map_of_mem ((Lane.tick_tells (h.ticked.lanes.2 _ mem) _ _).2 n y hy' ho (e ▸ c))⟩
  · cases d : look w (toLex (p, n)) with
    | none =>
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, mem, List.mem_map_of_mem
        (List.mem_map.2 ⟨(n, y), List.mem_filter.2 ⟨mem_of_look hy', by simp [d, ho]⟩, rfl⟩)⟩)
    | some v =>
      exfalso
      have b := Streams.wants_good w (Streams.pruned_good h w).1 hx.2.2
      have e := Streams.wants_stream w hx.1 (s.pruned w) p n
      rw [Streams.pruned_stream, d, Option.mem_def.1 hy] at e
      obtain ⟨l', hl', hz⟩ := Option.bind_eq_some_iff.1 e
      have k := (Lane.fill_tells (b.1.lanes.2 _ (mem_of_look hl')).streams.1 s.ticks s.window chunk).2 n _ hz ho
      change ((s.keep w).1.stream p n).bind _ = none at c
      rw [Streams.keep_eq, Streams.each_stream, hl', Option.bind_some] at c
      rw [c] at k
      simp at k

/-- What a request for n says of the step from the lane l to the lane l'. -/
def Lane.Sent (l l' : Lane) (now : ℕ) (n : Name) (a : Asked) : Prop :=
  a.again ≤ a.count ∧ l'.heard = now ∧ ∃ z ∈ look l'.streams n, z.upTo = some (a.place + a.count * chunk) ∧ z.since = now ∧
    z.sent.2 = now ∧ (a.place = z.held.length ∨ ∃ y ∈ look l.streams n, y.upTo = some a.place)

theorem Lane.Sent.from {l l0 l' l'' : Lane} {now : ℕ} {n : Name} {a : Asked} (h : l.Sent l' now n a)
    (hl : ∀ y ∈ look l.streams n, ∀ e ∈ y.upTo, ∃ y' ∈ look l0.streams n, y'.upTo = some e) (hs : l''.streams = l'.streams)
    (hh : l''.heard = l'.heard) : l0.Sent l'' now n a := by
  obtain ⟨h1, h2, z, hz, h3, h4, h5, h6⟩ := h
  exact ⟨h1, hh ▸ h2, z, hs ▸ hz, h3, h4, h5, h6.imp_right fun ⟨y, hy, c⟩ => hl y hy _ c⟩

theorem Lane.askAll_sent (now : ℕ) (names : List Name) (hn : names.Nodup) (l : Lane) (room again : ℕ) (n : Name) (a : Asked)
    (h : Message.want n a ∈ (Lane.askAll now names l room again).2) : l.Sent (Lane.askAll now names l room again).1 now n a := by
  induction names generalizing l room again with
  | nil => simp [Lane.askAll] at h
  | cons m names ih =>
    have hm := List.nodup_cons.1 hn
    unfold Lane.askAll at h ⊢
    split at h
    · simp at h
    rename_i s b room' again' e
    simp only [e]
    obtain ⟨s0, h0, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨place, count, twice, g, hp, -, -, ht, -, hs, hb, -⟩ := Stream.ask_some e
    obtain ⟨k, h1, -⟩ := Lane.askAll_told now names hm.2 { l with streams := put l.streams m s, heard := now } room' again'
    rcases List.mem_cons.1 h with c | c
    · obtain ⟨rfl, rfl⟩ := Message.want.inj c
      have same := (h1 n fun c => hm.1 (List.mem_of_mem_take c)).1
      refine ⟨by rw [hb]; exact ht, ?_, s, by rw [Option.mem_def, same]; dsimp only; rw [look_put, if_pos rfl],
        by rw [hs, hb], by rw [hs], by rw [hs], ?_⟩
      · rcases (Lane.askAll_same now names { l with streams := put l.streams n s, heard := now } room' again').2.2.2.2.2 with d | d
        · rw [d]
        · exact d
      · rw [hb, hs]
        cases d : s0.upTo with
        | none => exact .inl (by simpa [d] using hp)
        | some u => exact .inr ⟨s0, h0, by simpa [d] using hp.symm⟩
    · have ne : n ≠ m := fun d => hm.1 (d ▸ List.mem_of_mem_take (by_contra fun z => (h1 n z).2 a c))
      refine (ih hm.2 _ _ _ c).from (fun y hy u hu => ⟨y, ?_, hu⟩) rfl rfl
      simpa only [look_put, if_neg ne] using hy

theorem Lane.fill_sent {l : Lane} (h : Rises l.streams) (now window again : ℕ) (n : Name) (a : Asked)
    (ha : Message.want n a ∈ (l.fill now window again).2) : l.Sent (l.fill now window again).1 now n a :=
  Lane.askAll_sent now _ (Lane.waiting_spec h).1 l _ again n a ha

theorem Lane.tick_sent {l : Lane} {now : ℕ} (h : l.Good B now) (window busy : ℕ) (n : Name) (a : Asked) (hc : 0 < a.count)
    (ha : Message.want n a ∈ (l.tick now window busy).2) : l.Sent (l.tick now window busy).1 now n a := by
  rw [Lane.tick_eq] at ha ⊢
  split_ifs at ha ⊢
  · simp at ha
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨x, -, d⟩ := List.mem_map.1 ha
    obtain rfl := (Message.want.inj d).2
    exact absurd hc (lt_irrefl 0)
  refine (Lane.fill_sent (Lane.closed_good h now).streams.1 now window chunk n a ha).from (fun y hy e he => ?_) rfl rfl
  rw [Lane.closed_look] at hy
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hy)
  exact ⟨u, hu, ((l.shut_same now u).2.2.2 e he).1⟩

theorem Lane.take_sent {l : Lane} (h : Rises l.streams) (now window : ℕ) (n : Name) (marked : Bool) (total place : ℕ)
    (bytes : Bytes) (m : Name) (a : Asked) (ha : Message.want m a ∈ (l.take now window n marked total place bytes).2.1) :
    l.Sent (l.take now window n marked total place bytes).1 now m a := by
  have hs := l.note_streams now n total bytes.length
  have back : ∀ {b}, Retimed l.streams b → ∀ y ∈ look b m, ∀ e ∈ y.upTo, ∃ y' ∈ look l.streams m, y'.upTo = some e := by
    intro b r y hy e he
    obtain ⟨t, d⟩ := r.look m
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (d ▸ Option.mem_def.1 hy)
    exact ⟨x, hx, he⟩
  rcases l.take_cases now window n marked total place bytes with ⟨e, -⟩ | e | ⟨s, how, t, -, h1, -, -, -, e⟩ <;> rw [e] at ha ⊢
  · simp at ha
  · exact (Lane.fill_sent (hs.rises h) now window chunk m a ha).from (back hs) rfl rfl
  · have hr := hs.trans (Lane.renew_streams _ s.sent.1 now)
    refine (Lane.fill_sent (l := l.took _ now n s how total place bytes t) (Rises.put (hr.rises h) _ _) now window _ m a ha).from
      (fun y hy k hk => ?_) rfl rfl
    simp only [Lane.took, look_put] at hy
    split_ifs at hy with c
    · obtain rfl := Option.some.inj (Option.mem_def.1 hy)
      exact ⟨s, c ▸ h1, s.take_upTo _ _ _ _ k hk⟩
    · exact back hr y hy k hk

/-- The open requests of each lane of t were open in the lane of s with the same key. -/
def Back (s t : Streams P) : Prop := ∀ key, ∀ l ∈ look t.lanes key, ∀ n, ∀ y ∈ look l.streams n, ∀ e ∈ y.upTo,
  ∃ k ∈ look s.lanes key, ∃ y' ∈ look k.streams n, y'.upTo = some e

theorem Back.want {s t : Streams P} (h : Back s t) (x : (P ×ₗ Name) × ℕ × ℕ) : Back s (t.want x) := by
  intro key l hl n y hy e he
  simp only [Streams.want, look_put] at hl
  split_ifs at hl with c
  · obtain rfl := Option.some.inj (Option.mem_def.1 hl)
    subst c
    simp only [Lane.want, look_put] at hy
    cases d : look t.lanes (toLex ((ofLex x.1).1, (ofLex x.1).2.lane)) with
    | none =>
      simp only [d, Option.getD_none] at hy
      split_ifs at hy
      · obtain rfl := Option.some.inj (Option.mem_def.1 hy)
        simp at he
      · simp at hy
    | some k =>
      simp only [d, Option.getD_some] at hy
      split_ifs at hy with c
      · obtain rfl := Option.some.inj (Option.mem_def.1 hy)
        subst c
        cases d' : look k.streams (ofLex x.1).2 with
        | none => simp [d'] at he
        | some z => exact h _ k d _ z d' e (by simpa [d'] using he)
      · exact h _ k d n y hy e he
  · exact h key l hl n y hy e he

theorem Back.wants {s : Streams P} (w : Wanted P) {t : Streams P} (h : Back s t) : Back s (w.foldl Streams.want t) := by
  induction w generalizing t with
  | nil => exact h
  | cons x w ih => exact ih (h.want x)

theorem Back.pruned (s : Streams P) (w : Wanted P) : Back s (s.pruned w) := by
  intro key l hl n y hy e he
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 ((look_map s.lanes (fun k (l : Lane) =>
    (l.prune s.ticks fun n => (look w (toLex ((ofLex k).1, n))).isSome).1) key).symm.trans hl)
  have hy := (look_filter (fun n => (look w (toLex ((ofLex key).1, n))).isSome) k.streams n).symm.trans hy
  split_ifs at hy
  exact ⟨k, hk, y, hy, he⟩

theorem sent_ofEach {s T : Streams P} (h : Rises T.lanes) (hb : Back s T) (f : P → Lane → Lane × List Message) (now : ℕ)
    {p : P} {n : Name} {a : Asked} (hf : ∀ x ∈ T.lanes, Message.want n a ∈ (f (ofLex x.1).1 x.2).2 →
      x.2.Sent (f (ofLex x.1).1 x.2).1 now n a) (ha : (p, Message.want n a) ∈ (T.each f).2) :
    a.again ≤ a.count ∧ ∃ l ∈ (T.each f).1.lanes, (ofLex l.1).1 = p ∧ l.2.heard = now ∧ ∃ z ∈ look l.2.streams n,
      z.upTo = some (a.place + a.count * chunk) ∧ z.since = now ∧ z.sent.2 = now ∧
      (a.place = z.held.length ∨ ∃ k ∈ look s.lanes l.1, ∃ y ∈ look k.streams n, y.upTo = some a.place) := by
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 ha
  obtain ⟨m, hm, d⟩ := List.mem_map.1 hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj d
  obtain ⟨h1, h2, z, hz, h3, h4, h5, h6⟩ := hf x hx hm
  exact ⟨h1, _, List.mem_map_of_mem hx, rfl, h2, z, hz, h3, h4, h5,
    h6.imp_right fun ⟨y, hy, c⟩ => hb x.1 x.2 (look_of_mem h hx) n y hy _ c⟩

theorem step_sent {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) (p : P) (n : Name) (a : Asked)
    (ha : (p, Message.want n a) ∈ (step s x).2.1) (hc : 0 < a.count) :
    a.again ≤ a.count ∧ ∃ l ∈ (step s x).1.lanes, (ofLex l.1).1 = p ∧ l.2.heard = (step s x).1.ticks ∧
      ∃ z ∈ look l.2.streams n, z.upTo = some (a.place + a.count * chunk) ∧ z.since = (step s x).1.ticks ∧
      z.sent.2 = (step s x).1.ticks ∧
      (a.place = z.held.length ∨ ∃ k ∈ look s.lanes l.1, ∃ y ∈ look k.streams n, y.upTo = some a.place) := by
  rw [(step_good h hx).2.2.1]
  cases x with
  | keep w =>
    have b := Streams.wants_good w (Streams.pruned_good h w).1 hx.2.2
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨y, -, hm⟩ := List.mem_flatMap.1 ha
      obtain ⟨m, hm, d⟩ := List.mem_map.1 hm
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hm
      obtain rfl := (Message.want.inj (Prod.mk.inj d).2).2
      exact absurd hc (lt_irrefl 0)
    exact sent_ofEach b.1.lanes.1 ((Back.pruned s w).wants w) (fun _ l => l.fill s.ticks s.window chunk) s.ticks
      (fun y hy => Lane.fill_sent (b.1.lanes.2 y hy).streams.1 _ _ _ n a) ha
  | tick =>
    exact sent_ofEach (T := { s with ticks := s.ticks + 1 }) h.lanes.1 (fun _ l hl _ y hy _ he => ⟨l, hl, y, hy, he⟩)
      (fun p l => l.tick (s.ticks + 1) s.window ((look s.busy p).getD 0)) (s.ticks + 1)
      (fun y hy => Lane.tick_sent (h.ticked.lanes.2 y hy) _ _ n a hc) ha
  | take q m total place b =>
    simp only [step, Streams.take] at ha ⊢
    generalize m.as (m.kind % 128) = m' at ha ⊢
    split at ha
    · simp at ha
    rename_i l e
    simp only [e]
    obtain ⟨v, hv, d⟩ := List.mem_map.1 ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj d
    obtain ⟨h1, h2, z, hz, h3, h4, h5, h6⟩ :=
      Lane.take_sent (h.lanes.2 _ (mem_of_look e)).streams.1 s.ticks s.window m' (128 ≤ m.kind) total place b n a hv
    exact ⟨h1, _, mem_put.2 (.inl rfl), rfl, h2, z, hz, h3, h4, h5, h6.imp_right fun c => ⟨l, e, c⟩⟩
  | serve q m d a' =>
    obtain ⟨v, hv, e⟩ := List.mem_map.1 ha
    obtain ⟨k, -, -, z | z⟩ := (Streams.draw_true ..).2 v hv <;> simp [z] at e
  | forget held => simp [step] at ha
  | renew m => simp [step] at ha
  | close => simp [step] at ha

theorem told : Holds Told := by
  intro P _ B s xs h _ hx x hl p n
  obtain ⟨y, rfl⟩ : ∃ y, xs = [y] := List.length_eq_one_iff.1 (by simpa [hl] using (congrArg List.length (run_log s xs)).symm)
  obtain rfl : (y, (step s y).2) = x := by simpa [run] using hl
  have fit := hx y (by simp)
  have a := step_spread h fit
  change Spread s (run s [y]).1 _ at a
  refine ⟨fun z hz e he => ?_, step_sent h fit p n, fun hk => step_withdraws h fit hk p n, fun l hl hp z hz hw m v hv lt one ⟨e, he⟩ => ?_⟩
  · obtain ⟨l, hl, hz⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 hz)
    obtain ⟨l0, o, t, sent, pre⟩ := a.each _ (mem_of_look hl)
    rcases t.opened n z hz e he with ⟨v, hv, c⟩ | ⟨b, hb, c⟩
    · exact .inl (pre p n rfl v hv e c)
    · exact .inr ⟨b, sent _ hb, c⟩
  · obtain ⟨l', hl', hp', _, o, t, sent, hm⟩ := a.all p m e he
    obtain ⟨u, hu, -⟩ := t.asked m e hm
    obtain rfl := one l' hl' hp' (by rw [Option.mem_def.1 hu]; rfl)
    obtain ⟨k, b, hb, c⟩ := t.first n z hz hw m v hv lt ⟨e, hm⟩
    exact ⟨k, b, sent _ hb, c⟩

/-! ## The clock of a request -/
theorem Lane.fill_since {l : Lane} (h : Rises l.streams) (now window again : ℕ) (n : Name) :
    ∀ z ∈ look (l.fill now window again).1.streams n, z ∈ look l.streams n ∨ ∃ e, Wants (l.fill now window again).2 n e := by
  intro z hz
  obtain ⟨k, h1, h2⟩ := Lane.askAll_told now l.waiting (Lane.waiting_spec h).1 l (window - l.flying) again
  by_cases c : n ∈ l.waiting.take k
  · obtain ⟨_, a, -, -, b3, b4⟩ := h2 n c
    exact .inr ⟨_, a, (b4 a).2 rfl, b3, rfl⟩
  · exact .inl ((h1 n c).1 ▸ hz)

theorem Lane.tick_clock {l : Lane} {now : ℕ} (h : l.Good B now) (window busy : ℕ) (n : Name) : ∀ y ∈ look l.streams n,
    ∀ z ∈ look (l.tick now window busy).1.streams n, z.since ≠ y.since → ∃ e, Wants (l.tick now window busy).2 n e := by
  intro y hy z
  rw [Lane.tick_eq]
  split_ifs
  · intro hz c
    obtain rfl : z = y := Option.some.inj (hz.symm.trans hy)
    exact absurd rfl c
  · intro hz c
    rcases Lane.fill_since (Lane.closed_good h now).streams.1 now window chunk n z hz with d | ⟨e, a, ha, d⟩
    · rw [Lane.closed_look, Option.mem_def.1 hy] at d
      obtain rfl := Option.some.inj (Option.mem_def.1 d)
      exact absurd (l.shut_same now y).2.1 c
    · exact ⟨e, a, List.mem_append_right _ ha, d⟩

theorem Lane.take_clock {l : Lane} (h : Rises l.streams) (now window : ℕ) (m : Name) (marked : Bool) (total place : ℕ)
    (bytes : Bytes) (n : Name) : ∀ y ∈ look l.streams n, ∀ z ∈ look (l.take now window m marked total place bytes).1.streams n,
      z.since ≠ y.since → (∃ e, Wants (l.take now window m marked total place bytes).2.1 n e) ∨
        (∃ w ∈ look l.streams m, w.sent.1 ≤ y.sent.2) ∨ ∃ k ∈ look l.stale m, k.2.2 ≤ y.sent.2 := by
  intro y hy z
  have hs := l.note_streams now m total bytes.length
  have noted : ∀ u ∈ look (l.note now m total bytes.length).1.streams n,
      u.sent = y.sent ∧ (u.since = y.since ∨ ∃ k ∈ look l.stale m, k.2.2 ≤ y.sent.2) := by
    intro u hu
    rw [l.note_look, Option.mem_def.1 hy] at hu
    obtain rfl := Option.some.inj (Option.mem_def.1 hu)
    cases look l.stale m with
    | none => exact ⟨rfl, .inl rfl⟩
    | some k =>
      dsimp only
      unfold Stream.renew
      split_ifs with c
      exacts [⟨rfl, .inr ⟨k, rfl, c⟩⟩, ⟨rfl, .inl rfl⟩]
  rcases l.take_cases now window m marked total place bytes with ⟨e, -⟩ | e | ⟨s, how, t, -, h1, -, -, ⟨ht, -⟩, e⟩ <;> rw [e]
  · exact fun hz c => .inr (.inr ((noted z hz).2.resolve_left c))
  · intro hz c
    exact (Lane.fill_since (hs.rises h) now window chunk n z hz).symm.imp id fun d => .inr ((noted z d).2.resolve_left c)
  · intro hz c
    have hr := hs.trans (Lane.renew_streams _ s.sent.1 now)
    refine (Lane.fill_since (l := l.took _ now m s how total place bytes t) (Rises.put (hr.rises h) _ _) now window _ n z hz).symm.imp
      id fun d => ?_
    simp only [Lane.took, look_put] at d
    split_ifs at d with q
    · obtain rfl := Option.some.inj (Option.mem_def.1 d)
      subst q
      obtain rfl : s = y := Option.some.inj (h1.symm.trans hy)
      exact (ht.resolve_left c).imp (fun v => ⟨s, h1, v⟩) id
    · rw [Lane.renew_look] at d
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 d)
      obtain ⟨u1, u2⟩ := noted u hu
      by_cases v : s.sent.1 ≤ u.sent.2
      · exact .inl ⟨s, h1, u1 ▸ v⟩
      · rw [Stream.renew, if_neg v] at c
        exact .inr (u2.resolve_left c)

theorem step_clock {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) (p : P) (n : Name) :
    ∀ y ∈ s.stream p n, ∀ z ∈ (step s x).1.stream p n, z.since ≠ y.since → (∃ e, Asks (step s x).2 p n e) ∨
      ∃ m, x.Feeds p m ∧ ((∃ w ∈ s.stream p m, w.sent.1 ≤ y.sent.2) ∨
        ∃ l ∈ look s.lanes (toLex (p, m.lane)), ∃ k ∈ look l.stale m, k.2.2 ≤ y.sent.2) := by
  intro y hy z hz c
  have same : s.stream p n = some z → False := fun e => c (by rw [Option.some.inj (e.symm.trans hy)])
  cases x with
  | keep w =>
    left
    have b := Streams.wants_good w (Streams.pruned_good h w).1 hx.2.2
    have e := Streams.wants_stream w hx.1 (s.pruned w) p n
    change z ∈ (s.keep w).1.stream p n at hz
    rw [Streams.keep_eq, Streams.each_stream] at hz
    obtain ⟨l, hl, hz⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 hz)
    rcases Lane.fill_since (b.1.lanes.2 _ (mem_of_look hl)).streams.1 s.ticks s.window chunk n z hz with d | ⟨k, a, ha, d⟩
    · exfalso
      rw [Streams.stream, hl, Option.bind_some, Option.mem_def.1 d, Streams.pruned_stream] at e
      cases v : look w (toLex (p, n)) with
      | none => simp [v] at e
      | some v' =>
        simp only [v, Option.isSome_some, if_true, Option.mem_def.1 hy, Option.getD_some] at e
        exact c (by rw [Option.some.inj e])
    · exact ⟨k, a, List.mem_append_right _ (List.mem_flatMap.2 ⟨_, mem_of_look hl, List.mem_map_of_mem ha⟩), d⟩
  | tick =>
    left
    obtain ⟨l, hl, hy'⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 hy)
    have e := Streams.each_stream { s with ticks := s.ticks + 1 }
      (fun p l => l.tick (s.ticks + 1) s.window ((look s.busy p).getD 0)) p n
    simp only [hl, Option.bind_some] at e
    obtain ⟨k, a, ha, d⟩ := Lane.tick_clock (h.ticked.lanes.2 _ (mem_of_look hl)) _ _ n y hy' z (e ▸ hz) c
    exact ⟨k, a, List.mem_flatMap.2 ⟨_, mem_of_look hl, List.mem_map_of_mem ha⟩, d⟩
  | take q m total place b =>
    simp only [step, Streams.take, Call.Feeds] at hz ⊢
    generalize m.as (m.kind % 128) = m' at hz ⊢
    cases e : look s.lanes (toLex (q, m'.lane)) with
    | none => rw [e] at hz; exact (same hz).elim
    | some l =>
      simp only [e, Streams.stream, look_put] at hz ⊢
      split_ifs at hz with d
      swap
      · exact (same hz).elim
      obtain rfl : p = q := (Prod.mk.inj (toLex.injective d)).1
      have hy' : y ∈ look l.streams n := by rw [Streams.stream, d, e] at hy; exact hy
      rcases Lane.take_clock (h.lanes.2 _ (mem_of_look e)).streams.1 _ _ m' _ total place b n y hy' z hz c with
        ⟨k, a, ha, v⟩ | v | v
      · exact .inl ⟨k, a, List.mem_map_of_mem ha, v⟩
      · exact .inr ⟨m', ⟨rfl, rfl⟩, .inl (by rw [e]; exact v)⟩
      · exact .inr ⟨m', ⟨rfl, rfl⟩, .inr ⟨l, e, v⟩⟩
  | serve q m d a => exact (same hz).elim
  | forget held => exact (same hz).elim
  | renew m => exact (same hz).elim
  | close => exact (same (Streams.close_stream h.lanes.1 p n ▸ hz)).elim

theorem awake : Holds Awake := by
  intro P _ B s xs h _ hx
  refine ⟨run_alive h hx, fun out hl => ?_, fun x hl p n => ?_⟩
  · obtain ⟨ys, rfl, e⟩ := run_last hl
    have g := (run_good h fun x hm => hx x (List.mem_append_left _ hm)).1
    rw [e]
    generalize (run s ys).1 = t at g
    intro y hy
    obtain ⟨x, hm, rfl⟩ := List.mem_map.1 hy
    exact ⟨Lane.tick_awake (g.ticked.lanes.2 x hm) g.window.1 _, Lane.tick_since (g.ticked.lanes.2 x hm) g.window.2 _⟩
  · obtain ⟨y, rfl⟩ : ∃ y, xs = [y] := List.length_eq_one_iff.1 (by simpa [hl] using (congrArg List.length (run_log s xs)).symm)
    obtain rfl : (y, (step s y).2) = x := by simpa [run] using hl
    exact step_clock h (hx y (by simp)) p n

end Refine.ChainStreams.Spec
