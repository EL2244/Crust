import Refine.ChainStreams.Proof.Marks
import Refine.ChainStreams.Proof.Told
/-! # What a tick and a drop leave -/
namespace Refine.ChainStreams.Spec
variable {B : ℕ} {P : Type} [LinearOrder P]

theorem Stream.ask_parts {s s' : Stream} {now room again room' again' : ℕ} {a : Asked}
    (c : s.ask now room again = some (s', a, room', again')) : s'.misses = s.misses ∧
      (∃ f, s'.upTo = some f ∧ s.upTo.getD s.held.length ≤ f) ∧ again' ≤ again ∧ (a.place < s.asked → a.again ≤ chunks again) := by
  unfold Stream.ask at c
  dsimp only at c
  generalize (if s.most - s.upTo.getD s.held.length ≤ room then max (chunks (s.most - s.upTo.getD s.held.length)) 1
    else room / chunk) = count at c
  by_cases z : count = 0
  · rw [if_pos z] at c; simp at c
  rw [if_neg z] at c
  simp only [Option.some.injEq, Prod.mk.injEq] at c
  obtain ⟨rfl, rfl, -, rfl⟩ := c
  refine ⟨rfl, ⟨_, rfl, Nat.le_add_right ..⟩, by split <;> omega, fun q => ?_⟩
  dsimp only at q ⊢
  rw [if_pos q]
  split_ifs
  exacts [Nat.zero_le _, min_le_right .., Nat.zero_le _]

theorem Stream.ask_extends {s s' : Stream} {now room again room' again' e : ℕ} {a : Asked}
    (c : s.ask now room again = some (s', a, room', again')) (he : s.upTo = some e) : s'.misses = s.misses ∧
      s'.repeated = s.repeated ∧ s'.again = s.again ∧ a.place = e ∧ s'.upTo = some (e + a.count * chunk) := by
  unfold Stream.ask at c
  dsimp only at c
  generalize (if s.most - s.upTo.getD s.held.length ≤ room then max (chunks (s.most - s.upTo.getD s.held.length)) 1
    else room / chunk) = count at c
  by_cases z : count = 0
  · rw [if_pos z] at c; simp at c
  rw [if_neg z] at c
  simp only [Option.some.injEq, Prod.mk.injEq] at c
  obtain ⟨rfl, rfl, -, -⟩ := c
  simp [he]

theorem Lane.askAll_other (now : ℕ) (names : List Name) (l : Lane) (room again : ℕ) (n : Name) (hn : n ∉ names) :
    look (Lane.askAll now names l room again).1.streams n = look l.streams n := by
  induction names generalizing l room again with
  | nil => rfl
  | cons m names ih =>
    unfold Lane.askAll
    split
    · rfl
    · exact (ih _ _ _ fun c => hn (List.mem_cons_of_mem _ c)).trans
        (by rw [look_put, if_neg fun (c : n = m) => hn (c ▸ List.mem_cons_self)])

/-- The stream z is y, or y with one request more, which starts at the end e of its open requests. -/
def Extends (out : List Message) (n : Name) (y : Stream) (e : ℕ) (z : Stream) : Prop :=
  z.misses = y.misses ∧ z.repeated = y.repeated ∧ z.again = y.again ∧
    (z = y ∨ ∃ a : Asked, .want n a ∈ out ∧ a.place = e ∧ z.upTo = some (e + a.count * chunk))

theorem Lane.askAll_grow (now : ℕ) (names : List Name) (l : Lane) (room again : ℕ) (hn : names.Nodup) (n : Name) (y : Stream)
    (e : ℕ) (hy : look l.streams n = some y) (he : y.upTo = some e) :
    ∃ z ∈ look (Lane.askAll now names l room again).1.streams n, Extends (Lane.askAll now names l room again).2 n y e z := by
  induction names generalizing l room again with
  | nil => exact ⟨y, hy, rfl, rfl, rfl, .inl rfl⟩
  | cons m names ih =>
    unfold Lane.askAll
    split
    · exact ⟨y, hy, rfl, rfl, rfl, .inl rfl⟩
    rename_i s a room' again' c
    obtain ⟨s0, h0, c'⟩ := Option.bind_eq_some_iff.1 c
    by_cases d : n = m
    · subst d
      obtain rfl : s0 = y := Option.some.inj (h0.symm.trans hy)
      obtain ⟨k1, k2, k3, k4, k5⟩ := Stream.ask_extends c' he
      exact ⟨s, (Lane.askAll_other _ _ _ _ _ _ (List.nodup_cons.1 hn).1).trans (by simp [look_put]), k1, k2, k3,
        .inr ⟨a, List.mem_cons_self, k4, k5⟩⟩
    · obtain ⟨z, hz, z1, z2, z3, z4⟩ := ih { l with streams := put l.streams m s, heard := now } room' again'
        (List.nodup_cons.1 hn).2 (by simp [look_put, d, hy])
      exact ⟨z, hz, z1, z2, z3, z4.imp_right fun ⟨a, h1, h2⟩ => ⟨a, List.mem_cons_of_mem _ h1, h2⟩⟩

/-- With one chunk of repeats, a request below the end of earlier ones lets one chunk come again at most. -/
theorem Lane.askAll_again (now : ℕ) (names : List Name) (l : Lane) (room again : ℕ) (hn : names.Nodup) (ha : again ≤ chunk)
    (n : Name) (a : Asked) (h : Message.want n a ∈ (Lane.askAll now names l room again).2) :
    n ∈ names ∧ ∃ y ∈ look l.streams n, a.place < y.asked → a.again ≤ 1 := by
  induction names generalizing l room again with
  | nil => simp [Lane.askAll] at h
  | cons m names ih =>
    unfold Lane.askAll at h
    split at h
    · simp at h
    rename_i s b room' again' c
    obtain ⟨s0, h0, c'⟩ := Option.bind_eq_some_iff.1 c
    have one : chunks again ≤ 1 := by unfold chunks chunk at *; omega
    have k : again' ≤ again ∧ (b.place < s0.asked → b.again ≤ 1) :=
      ⟨(Stream.ask_parts c').2.2.1, fun q => le_trans ((Stream.ask_parts c').2.2.2 q) one⟩
    rcases List.mem_cons.1 h with e | h
    · obtain ⟨rfl, rfl⟩ := Message.want.inj e
      exact ⟨List.mem_cons_self, s0, h0, k.2⟩
    · obtain ⟨h1, y, hy, h2⟩ := ih _ room' again' (List.nodup_cons.1 hn).2 (le_trans k.1 ha) h
      have ne : n ≠ m := fun e => (List.nodup_cons.1 hn).1 (e ▸ h1)
      exact ⟨List.mem_cons_of_mem _ h1, y, by simpa [look_put, ne] using hy, h2⟩

/-- The name has a mark of at least v bytes. -/
def HasMark (stale : List (Name × ℕ × ℕ × ℕ)) (n : Name) (v : ℕ) : Prop := ∃ m ∈ look stale n, min v (2 ^ 64 - 1) ≤ m.1

theorem HasMark.add {stale n v} (h : HasMark stale n v) (x : Name × Stream) : HasMark (Lane.addMark stale x) n v := by
  obtain ⟨m, hm, k⟩ := h
  unfold Lane.addMark
  dsimp only
  split
  · by_cases d : n = x.1
    · subst d
      refine ⟨_, by rw [look_put, if_pos rfl]; rfl, ?_⟩
      rw [Option.mem_def.1 hm]
      dsimp only [Option.getD_some]; omega
    · exact ⟨m, by rw [look_put, if_neg d]; exact hm, k⟩
  · exact ⟨m, hm, k⟩
theorem HasMark.adds {stale n v} (h : HasMark stale n v) (xs : List (Name × Stream)) : HasMark (xs.foldl Lane.addMark stale) n v := by
  induction xs generalizing stale with
  | nil => exact h
  | cons x xs ih => exact ih (h.add x)

theorem Lane.marks_grow (xs : List (Name × Stream)) {stale : List (Name × ℕ × ℕ × ℕ)} (h : Rises stale) :
    stale.length ≤ (xs.foldl Lane.addMark stale).length := by
  induction xs generalizing stale with
  | nil => exact le_rfl
  | cons x xs ih =>
    refine le_trans ?_ (ih (Lane.mark_length h x).1)
    unfold Lane.addMark
    dsimp only
    split
    · generalize ((_, _, _) : ℕ × ℕ × ℕ) = v
      have := sum_put h x.1 v fun _ => 1
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
      cases e : look stale x.1 <;> simp [e] at this <;> omega
    · exact le_rfl

theorem Lane.marks_each (xs : List (Name × Stream)) {stale : List (Name × ℕ × ℕ × ℕ)} (h : Rises stale) (y) (hy : y ∈ xs) :
    1024 ≤ (xs.foldl Lane.addMark stale).length ∨ HasMark (xs.foldl Lane.addMark stale) y.1 y.2.flying := by
  induction xs generalizing stale with
  | nil => simp at hy
  | cons x xs ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · by_cases c : stale.length < 1024 ∨ (look stale y.1).isSome
      · refine .inr (HasMark.adds ?_ xs)
        unfold Lane.addMark
        dsimp only
        rw [if_pos c]
        exact ⟨_, by rw [look_put, if_pos rfl]; rfl, by dsimp only; omega⟩
      · exact .inl (le_trans (not_lt.1 (not_or.1 c).1) (Lane.marks_grow (y :: xs) h))
    · exact ih (Lane.mark_length h x).1 hy

theorem Lane.tick_together {l : Lane} {now : ℕ} (h : l.Good B now) (window busy : ℕ)
    (c : (l.tick now window busy).1 ≠ l ∨ l.ended + l.wait ≤ now ∧ l.oldest + 16 + l.wait ≤ now) :
    ∀ y ∈ l.streams, y.2.upTo.isSome → y.2.since + l.wait ≤ now → (l.tick now window busy).1.ended = now ∧
      ∃ a, Message.want y.1 a ∈ (l.tick now window busy).2 ∧ (a.count = 0 ∧
        (look (l.tick now window busy).1.streams y.1).bind (·.upTo) = none ∨ 0 < a.count ∧ a.place = y.2.held.length) := by
  intro y hy ho hd
  have due : l.due now y.2 := by simp [Lane.due, ho, hd]
  have mem : y.1 ∈ l.missed now := List.mem_map_of_mem (List.mem_filter.2 ⟨hy, due⟩)
  have told := (Lane.tick_tells h window busy).2 y.1 y.2 (look_of_mem h.streams.1 hy) ho
  rw [Lane.tick_eq] at c told ⊢
  split_ifs at c told ⊢ with d
  · exfalso
    rcases c with c | c
    · exact c rfl
    · rcases d with d | d
      · simp only [Lane.ends, refill] at d; omega
      · simp [d.1] at mem
  · refine ⟨Lane.askAll_ended .., ?_⟩
    have shut : ∀ u ∈ look (l.closed now).streams y.1, u.upTo = none := fun u hu => by
      rw [Lane.closed_look, look_of_mem h.streams.1 hy, Option.map_some, Lane.shut, if_pos due] at hu
      obtain rfl := Option.some.inj (Option.mem_def.1 hu)
      rfl
    cases e : (look ((l.closed now).fill now window chunk).1.streams y.1).bind (·.upTo) with
    | none => exact ⟨_, told e, .inl ⟨rfl, rfl⟩⟩
    | some k =>
      obtain ⟨z, hz, hk⟩ := Option.bind_eq_some_iff.1 e
      rcases (Lane.fill_tells (Lane.closed_good h now).streams.1 now window chunk).1.opened y.1 z hz k hk with
        ⟨u, hu, q⟩ | ⟨a, ha, pos, -⟩
      · simp [shut u hu] at q
      · refine ⟨a, List.mem_append_right _ ha, .inr ⟨pos, ?_⟩⟩
        obtain ⟨-, -, z', hz', -, -, -, q | ⟨u, hu, q⟩⟩ :=
          Lane.fill_sent (Lane.closed_good h now).streams.1 now window chunk y.1 a ha
        · have v := ((l.closed now).fill_view now window chunk y.1).trans (l.closed_view now y.1)
          rw [Option.mem_def.1 hz', look_of_mem h.streams.1 hy] at v
          rw [q]
          exact congrArg (·.2.2.1.length) (Option.some.inj v)
        · simp [shut u hu] at q

theorem Lane.tick_spares {l : Lane} {now : ℕ} (h : l.Good B now) (window busy : ℕ) :
    let r := l.tick now window busy
    (r.1 = l ∨ r.1.wait = min 256 (2 * l.wait) ∧ r.1.ended = now ∧ (l.ended + l.wait ≤ now ∨ l.oldest + 256 ≤ now)) ∧
    (∀ y ∈ l.streams, ∀ e ∈ y.2.upTo, now < y.2.since + l.wait →
      ∃ z ∈ look r.1.streams y.1, Extends r.2 y.1 y.2 e z) ∧
    (now < l.came + l.wait → ∀ m ∈ l.stale, HasMark r.1.stale m.1 m.2.1) ∧
    ∀ n a, Message.want n a ∈ r.2 → a.again = 0 ∨ ∃ y ∈ look l.streams n, a.place < y.asked → a.again ≤ 1 := by
  have own : ∀ m ∈ l.stale, HasMark l.stale m.1 m.2.1 := fun m hm => ⟨m.2, look_of_mem h.stale.1 hm, min_le_left ..⟩
  rw [Lane.tick_eq]
  split_ifs with acts
  · exact ⟨.inl rfl, fun y hy e he _ => ⟨y.2, look_of_mem h.streams.1 hy, rfl, rfl, rfl, .inl rfl⟩, fun _ => own, by simp⟩
  refine ⟨.inr ⟨(Lane.askAll_same ..).2.1, Lane.askAll_ended ..,
    by have := (not_or.1 acts).1; simp only [Lane.ends] at this; omega⟩, fun y hy e he c => ?_, fun c m hm => ?_, fun n a ha => ?_⟩
  · obtain ⟨z, hz, z1, z2, z3, z4⟩ := Lane.askAll_grow now _ (l.closed now) (window - (l.closed now).flying) chunk
      (Lane.waiting_spec (Lane.closed_good h now).streams.1).1 y.1 y.2 e (by
        rw [Lane.closed_look, look_of_mem h.streams.1 hy, Option.map_some, Lane.shut, if_neg (by simp [Lane.due]; omega)]) he
    exact ⟨z, hz, z1, z2, z3, z4.imp_right fun ⟨a, h1, h2⟩ => ⟨a, List.mem_append_right _ h1, h2⟩⟩
  · refine HasMark.adds ?_ _
    rw [Lane.fill_stale]
    show HasMark (l.kept now) _ _
    rw [Lane.kept, if_neg (by omega)]
    exact own m hm
  · rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨x, -, e⟩ := List.mem_map.1 ha
      obtain ⟨-, rfl⟩ := Message.want.inj e
      exact .inl rfl
    · obtain ⟨-, z, hz, k⟩ := Lane.askAll_again now _ (l.closed now) _ chunk
        (Lane.waiting_spec (Lane.closed_good h now).streams.1).1 le_rfl n a ha
      rw [Lane.closed_look] at hz
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hz)
      refine .inr ⟨y, hy, fun q => k ?_⟩
      unfold Lane.shut
      split <;> exact q

theorem Streams.wants_stale (key : P ×ₗ ℕ) (w : Wanted P) {s : Streams P} {l : Lane} (hl : look s.lanes key = some l) :
    ∃ l' ∈ look (w.foldl Streams.want s).lanes key, l'.stale = l.stale ∧ l'.came = l.came ∧ l'.ended = l.ended := by
  induction w generalizing s l with
  | nil => exact ⟨l, hl, rfl, rfl, rfl⟩
  | cons x w ih =>
    by_cases c : key = toLex ((ofLex x.1).1, (ofLex x.1).2.lane)
    · obtain ⟨l', h1, h2⟩ := ih (s := s.want x) (l := l.want (ofLex x.1).2 x.2.1 x.2.2)
        (by simp only [Streams.want, look_put, ← c, hl, if_true, Option.getD_some])
      exact ⟨l', h1, h2⟩
    · exact ih (s := s.want x) (by simp only [Streams.want, look_put, if_neg c, hl])

theorem Lane.take_came (l : Lane) (now window : ℕ) (n : Name) (marked : Bool) (total place : ℕ) (bytes : Common.Bytes) :
    (l.take now window n marked total place bytes).1.came = now := by
  have a : (l.note now n total bytes.length).1.came = now := by unfold Lane.note; split <;> rfl
  rcases l.take_cases now window n marked total place bytes with ⟨e, -⟩ | e | ⟨s, _, _, -, -, -, -, -, e⟩ <;> rw [e]
  · exact a
  · exact (Lane.askAll_came ..).trans a
  · exact (Lane.askAll_came ..).trans a

theorem Lane.take_ended (l : Lane) (now window : ℕ) (n : Name) (marked : Bool) (total place : ℕ) (bytes : Common.Bytes) :
    (l.take now window n marked total place bytes).1.ended = l.ended := by
  have a : (l.note now n total bytes.length).1.ended = l.ended := by unfold Lane.note; split <;> rfl
  rcases l.take_cases now window n marked total place bytes with ⟨e, -⟩ | e | ⟨s, _, _, -, -, -, -, -, e⟩ <;> rw [e]
  · exact a
  · exact (Lane.askAll_ended ..).trans a
  · exact (Lane.askAll_ended ..).trans a

theorem step_keeps_ended {s : Streams P} (h : s.Good B) (x : Call P) (hx : ¬ x.isTick) (key : P ×ₗ ℕ) {l : Lane}
    (hl : look s.lanes key = some l) : ∀ l' ∈ look (step s x).1.lanes key, l'.ended = l.ended := by
  have same : ∀ l' ∈ look s.lanes key, l'.ended = l.ended := fun l' e => by
    rw [hl] at e; exact congrArg _ (Option.some.inj e).symm
  cases x with
  | keep w =>
    intro l' hl'
    have e : (step s (.keep w)).1 = _ := s.keep_eq w
    have a : look (s.pruned w).lanes key = some (l.prune s.ticks fun n => (look w (toLex ((ofLex key).1, n))).isSome).1 := by
      rw [Streams.pruned, Streams.look_each, hl]; rfl
    obtain ⟨l₂, b, -, -, c⟩ := Streams.wants_stale _ w a
    rw [e, Streams.look_each, Option.mem_def.1 b] at hl'
    obtain rfl := Option.some.inj (Option.mem_def.1 hl')
    exact (Lane.askAll_ended ..).trans c
  | tick => exact absurd rfl hx
  | take q n total place b =>
    simp only [step, Streams.take]
    split
    · exact same
    · rename_i z e
      intro y hy
      dsimp only at hy
      rw [look_put] at hy
      split_ifs at hy with c
      · obtain rfl := Option.some.inj (Option.mem_def.1 hy)
        exact (Lane.take_ended ..).trans (same z (c ▸ e))
      · exact same y hy
  | serve p n d a => exact same
  | forget held => exact same
  | renew n => exact same
  | close => exact fun y hy => same y (look_of_mem h.lanes.1 (List.mem_filter.1 (mem_of_look hy)).1)

theorem step_came {s : Streams P} (h : s.Good B) (x : Call P) (key : P ×ₗ ℕ) {l : Lane}
    (hl : look s.lanes key = some l) : ∀ l' ∈ look (step s x).1.lanes key, l.came ≤ l'.came := by
  have same : ∀ l' ∈ look s.lanes key, l.came ≤ l'.came := fun l' e => by
    rw [hl] at e; exact (congrArg Lane.came (Option.some.inj e)).le
  have now : l.came ≤ s.ticks := (h.lanes.2 _ (mem_of_look hl)).came
  cases x with
  | keep w =>
    intro l' hl'
    have e : (step s (.keep w)).1 = _ := s.keep_eq w
    have a : look (s.pruned w).lanes key = some (l.prune s.ticks fun n => (look w (toLex ((ofLex key).1, n))).isSome).1 := by
      rw [Streams.pruned, Streams.look_each, hl]; rfl
    obtain ⟨l₂, b, -, c, -⟩ := Streams.wants_stale _ w a
    rw [e, Streams.look_each, Option.mem_def.1 b] at hl'
    obtain rfl := Option.some.inj (Option.mem_def.1 hl')
    refine le_trans ?_ ((Lane.askAll_came ..).trans c).ge
    rw [Lane.prune_eq]
    dsimp only
    split_ifs
    exacts [le_rfl, now]
  | tick =>
    intro l' hl'
    have e : (step s .tick).1 = ({ s with ticks := s.ticks + 1 }.each
      fun p l => l.tick (s.ticks + 1) s.window ((look s.busy p).getD 0)).1 := rfl
    rw [e, Streams.look_each, hl] at hl'
    obtain rfl := Option.some.inj (Option.mem_def.1 hl')
    dsimp only
    rw [Lane.tick_eq]
    split_ifs
    · exact le_rfl
    · have came : ((l.closed (s.ticks + 1)).fill (s.ticks + 1) s.window chunk).1.came = l.came := Lane.askAll_came ..
      exact came.ge
  | take q n total place b =>
    simp only [step, Streams.take]
    split
    · exact same
    · rename_i z e
      intro y hy
      dsimp only at hy
      rw [look_put] at hy
      split_ifs at hy with c
      · obtain rfl := Option.some.inj (Option.mem_def.1 hy)
        exact now.trans (Lane.take_came ..).ge
      · exact same y hy
  | serve p n d a => exact same
  | forget held => exact same
  | renew n => exact same
  | close => exact fun y hy => same y (look_of_mem h.lanes.1 (List.mem_filter.1 (mem_of_look hy)).1)

theorem spared : Holds Spared := by
  intro P _ B s xs h _ hx x e p k l hl
  have ex : xs = [x.1] := by rw [← run_log s xs, e]; rfl
  obtain ⟨c, out⟩ := x
  subst ex
  obtain rfl : (step s c).2 = out := by simpa [run] using e
  have hl : look s.lanes (toLex (p, k)) = some l := hl
  have g := h.lanes.2 _ (mem_of_look hl)
  refine ⟨fun ht => ?_, fun ht => step_keeps_ended h c ht _ hl, step_came h c _ hl, fun n hn hk => ?_, ?_⟩
  · obtain rfl : c = .tick := by cases c <;> simp [Call.isTick] at ht ⊢
    have a := Lane.tick_spares (g.later (Nat.le_succ _)) s.window ((look s.busy p).getD 0)
    refine ⟨(l.tick (s.ticks + 1) s.window ((look s.busy p).getD 0)).1, ?_, a.1, fun c y hy ho hd => ?_, fun y hy e he c => ?_, a.2.2.1,
      fun y hy _ b hb one q => ?_⟩
    · show look ({ s with ticks := s.ticks + 1 }.each
        fun p l => l.tick (s.ticks + 1) s.window ((look s.busy p).getD 0)).1.lanes _ = _
      rw [Streams.look_each, hl]; rfl
    · obtain ⟨e, b, hb, q⟩ := Lane.tick_together (g.later (Nat.le_succ _)) s.window _ c y hy ho hd
      exact ⟨e, b, List.mem_flatMap.2 ⟨_, mem_of_look hl, List.mem_map.2 ⟨_, hb, rfl⟩⟩, q⟩
    · obtain ⟨z, hz, z1, z2, z3, z4⟩ := a.2.1 y hy e he c
      exact ⟨z, hz, z1, z2, z3, z4.imp_right fun ⟨b, h1, h2⟩ =>
        ⟨b, List.mem_flatMap.2 ⟨_, mem_of_look hl, List.mem_map.2 ⟨_, h1, rfl⟩⟩, h2⟩⟩
    · obtain ⟨l₁, h1, h2⟩ := List.mem_flatMap.1 hb
      obtain ⟨m, hm, e'⟩ := List.mem_map.1 h2
      obtain ⟨e1, rfl⟩ := Prod.mk.inj e'
      rcases (Lane.tick_spares ((h.lanes.2 l₁ h1).later (Nat.le_succ _)) _ _).2.2.2 _ _ hm with z | ⟨z, hz, k'⟩
      · omega
      · have key := one l₁ h1 e1 (by rw [Option.mem_def.1 hz]; rfl)
        have same : l₁.2 = l := Option.some.inj ((look_of_mem h.lanes.1 (k := l₁.1) (v := l₁.2) h1).symm.trans (key ▸ hl))
        rw [same, look_of_mem g.streams.1 (k := y.1) (v := y.2) hy] at hz
        obtain rfl := Option.some.inj (Option.mem_def.1 hz)
        exact k' q
  · obtain ⟨m, total, place, b, rfl, rfl⟩ : ∃ m total place b, c = .take p m total place b ∧ m.as (m.kind % 128) = n := by
      cases c <;> simp only [Call.Feeds] at hn
      obtain ⟨rfl, e⟩ := hn
      exact ⟨_, _, _, _, rfl, e⟩
    subst hk
    simp only [run, step, Streams.take, hl, look_put, if_true, Option.mem_def, Option.some.injEq, exists_eq_left']
    exact Lane.take_came ..
  · rintro w rfl y hy hw ho
    have a : look (s.pruned w).lanes (toLex (p, k)) = some (l.prune s.ticks fun n => (look w (toLex (p, n))).isSome).1 := by
      rw [Streams.pruned, Streams.look_each, hl]; rfl
    obtain ⟨l₂, b, c, c', -⟩ := Streams.wants_stale _ w a
    have mem : y ∈ l.streams.filter fun x => !(look w (toLex (p, x.1))).isSome && x.2.upTo.isSome :=
      List.mem_filter.2 ⟨hy, by simp [hw, ho]⟩
    refine ⟨(l₂.fill s.ticks s.window chunk).1, ?_, ?_, ?_⟩
    · show look (s.keep w).1.lanes _ = _
      rw [Streams.keep_eq, Streams.look_each, Option.mem_def.1 b]; rfl
    · have tk : (run s [Call.keep w]).1.ticks = s.ticks := by simpa [Call.isTick] using (run_good h hx).2.2.1
      refine ((Lane.askAll_came ..).trans c').trans (Eq.trans ?_ tk.symm)
      rw [Lane.prune_eq]
      exact if_neg (List.ne_nil_of_mem mem)
    · rw [Lane.fill_stale, c, Lane.prune_eq]
      exact Lane.marks_each _ g.stale.1 y mem

end Refine.ChainStreams.Spec
