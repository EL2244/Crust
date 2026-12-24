import Refine.ChainStreams.Proof.KeepsStream
/-! # The steps of a lane keep it good -/
namespace Refine.ChainStreams.Spec
open Common (Bytes)
variable {B : ℕ}

section
variable {K V : Type} [LinearOrder K]
theorem sum_put {m : List (K × V)} (hm : Rises m) (k : K) (w : V) (g : V → ℕ) :
    ((put m k w).map (g ·.2)).sum + ((look m k).map g).getD 0 = (m.map (g ·.2)).sum + g w := by
  cases h : look m k with
  | none =>
    have e := erase_eq hm k
    rw [erase_of_none h] at e
    have := congrArg (fun l : List (K × V) => (l.map (g ·.2)).sum) e
    simp only [List.map_append, List.sum_append] at this
    simp only [put, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Option.map_none, Option.getD_none]
    omega
  | some v =>
    obtain ⟨a, b, rfl⟩ := exists_mid h
    rw [put_mid hm]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, Option.map_some, Option.getD_some]
    omega
theorem Rises.nodup {m : List (K × V)} (h : Rises m) : (m.map (·.1)).Nodup := by
  rw [List.Nodup, List.pairwise_map]; exact List.Pairwise.imp (fun c => ne_of_lt c) h
omit [LinearOrder K] in
theorem length_of_keys {W : Type} {a : List (K × V)} {b : List (K × W)} (h : a.map (·.1) = b.map (·.1)) :
    a.length = b.length := by simpa using congrArg List.length h
end
theorem sum_filter_le {α : Type} (l : List α) (q : α → Bool) (g : α → ℕ) : ((l.filter q).map g).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases c : q x <;> simp [c] <;> omega
theorem sum_filter_two {α : Type} (l : List α) (p q : α → Bool) (g : α → ℕ) (h : ∀ x, p x → q x → False) :
    ((l.filter p).map g).sum + ((l.filter q).map g).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases c : p x <;> by_cases d : q x
    · exact (h x c d).elim
    all_goals simp [c, d]; omega

/-- The waiting names are distinct names of waiting streams, and each waiting stream is among them. -/
theorem Lane.waiting_spec {l : Lane} (h : Rises l.streams) :
    l.waiting.Nodup ∧ l.waiting.length ≤ l.streams.length ∧
      ∀ n, n ∈ l.waiting ↔ ∃ s, look l.streams n = some s ∧ s.waiting := by
  have p : l.waiting.Perm ((l.streams.filter (·.2.waiting)).map (·.1)) := by
    unfold Lane.waiting
    refine ((List.perm_insertionSort _ _).map _).trans ?_
    simp [List.map_map, Function.comp_def]
  refine ⟨p.nodup_iff.2 (h.filter _).nodup, ?_, fun n => ?_⟩
  · rw [p.length_eq, List.length_map]; exact List.length_filter_le ..
  · rw [p.mem_iff]
    simp only [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hw⟩, rfl⟩; exact ⟨x.2, look_of_mem h hx, hw⟩
    · rintro ⟨s, hs, hw⟩; exact ⟨(n, s), ⟨mem_of_look hs, hw⟩, rfl⟩

/-- What a request leaves as it is. -/
def Stream.view (s : Stream) : ℕ × ℕ × Bytes × List (ℕ × ℕ × Bytes) × Bool := (s.order, s.most, s.held, s.ahead, s.done)

theorem Lane.askAll_same (now : ℕ) (names : List Name) (l : Lane) (room again : ℕ) :
    (Lane.askAll now names l room again).1.stale = l.stale ∧ (Lane.askAll now names l room again).1.wait = l.wait ∧
      (∀ n, (look (Lane.askAll now names l room again).1.streams n).map Stream.view = (look l.streams n).map Stream.view) ∧
      (Lane.askAll now names l room again).2.length ≤ names.length ∧
      (∀ m ∈ (Lane.askAll now names l room again).2, ∃ n a, m = .want n a) ∧
      ((Lane.askAll now names l room again).1 = l ∨ (Lane.askAll now names l room again).1.heard = now) := by
  induction names generalizing l room again with
  | nil => simp [Lane.askAll]
  | cons n names ih =>
    unfold Lane.askAll
    split
    · simp
    · rename_i s a room' again' e
      obtain ⟨s0, h0, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨place, count, twice, g, -, -, -, -, -, hs, -⟩ := Stream.ask_some e
      have := ih { l with streams := put l.streams n s, heard := now } room' again'
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := this
      refine ⟨h1, h2, fun j => ?_, by simpa using h4, ?_, .inr ?_⟩
      · rw [h3, look_put]
        split_ifs with c
        · rw [c, h0, hs]; rfl
        · rfl
      · intro m hm
        rcases List.mem_cons.1 hm with rfl | hm
        exacts [⟨_, _, rfl⟩, h5 m hm]
      · rcases h6 with h6 | h6
        · rw [h6]
        · exact h6

theorem Lane.askAll_good (now : ℕ) (names : List Name) (l : Lane) (room again : ℕ) (h : l.Good B now)
    (hr : room ≤ 255 * chunk) (hn : names.Nodup) (hw : ∀ n ∈ names, ∀ s, look l.streams n = some s → s.waiting) :
    (Lane.askAll now names l room again).1.Good B now ∧
      (Lane.askAll now names l room again).1.streams.map (·.1) = l.streams.map (·.1) ∧
      (Lane.askAll now names l room again).1.flying ≤ l.flying + room := by
  induction names generalizing l room again with
  | nil => simpa [Lane.askAll] using h
  | cons n names ih =>
    unfold Lane.askAll
    split
    · exact ⟨h, rfl, by simp⟩
    · rename_i s a room' again' e
      obtain ⟨s0, h0, e⟩ := Option.bind_eq_some_iff.1 e
      have g := Stream.ask_good (s := s0) (h.streams.2 _ (mem_of_look h0)) (hw n (by simp) s0 h0) hr e
      have hn' := List.nodup_cons.1 hn
      have := ih { l with streams := put l.streams n s, heard := now } room' again'
        ⟨⟨h.streams.1.put _ _, fun x hx => ?_⟩, h.stale, ⟨le_rfl, h.times.2⟩, fun x hx => ?_, h.came, h.ended⟩ (by omega) hn'.2 fun j hj t ht => ?_
      · refine ⟨this.1, this.2.1.trans (keys_put h.streams.1 h0 _), le_trans this.2.2 ?_⟩
        have a := sum_put h.streams.1 n s Stream.flying
        simp only [h0, Option.map_some, Option.getD_some] at a
        simp only [Lane.flying]
        omega
      · rcases mem_put.1 hx with rfl | ⟨hx, -⟩
        exacts [g.1, h.streams.2 x hx]
      · rcases mem_put.1 hx with rfl | ⟨hx, -⟩
        · obtain ⟨place, count, twice, g, -, -, -, -, -, hs, -⟩ := Stream.ask_some e
          rw [hs]
        · exact le_trans (h.since x hx) h.times.1
      · dsimp only at ht
        rw [look_put, if_neg (fun c : j = n => hn'.1 (c ▸ hj))] at ht
        exact hw j (List.mem_cons_of_mem _ hj) t ht

theorem Lane.fill_good {l : Lane} {now window : ℕ} (h : l.Good B now) (hw : window ≤ 255 * chunk) (again : ℕ) :
    (l.fill now window again).1.Good B now ∧ (l.fill now window again).1.streams.map (·.1) = l.streams.map (·.1) ∧
      (l.fill now window again).1.stale = l.stale ∧ (l.fill now window again).1.wait = l.wait ∧
      (l.fill now window again).2.length ≤ l.streams.length ∧
      (l.fill now window again).1.flying ≤ max window l.flying := by
  have w := Lane.waiting_spec h.streams.1
  have a := Lane.askAll_good now l.waiting l (window - l.flying) again h (by omega) w.1 fun n hn s hs => by
    obtain ⟨t, ht, hw⟩ := (w.2.2 n).1 hn
    rw [hs] at ht; exact Option.some.inj ht ▸ hw
  have b := Lane.askAll_same now l.waiting l (window - l.flying) again
  exact ⟨a.1, a.2.1, b.1, b.2.1, le_trans b.2.2.2.1 w.2.1, le_trans a.2.2 (by omega)⟩

theorem Lane.askAll_came (now : ℕ) (names : List Name) (l : Lane) (room again : ℕ) :
    (Lane.askAll now names l room again).1.came = l.came := by
  induction names generalizing l room again with
  | nil => rfl
  | cons n names ih =>
    unfold Lane.askAll
    split
    · rfl
    · exact ih ..

theorem Lane.askAll_ended (now : ℕ) (names : List Name) (l : Lane) (room again : ℕ) :
    (Lane.askAll now names l room again).1.ended = l.ended := by
  induction names generalizing l room again with
  | nil => rfl
  | cons n names ih =>
    unfold Lane.askAll
    split
    · rfl
    · exact ih ..

theorem Lane.fill_view (l : Lane) (now window again : ℕ) (n : Name) :
    (look (l.fill now window again).1.streams n).map Stream.view = (look l.streams n).map Stream.view :=
  (Lane.askAll_same ..).2.2.1 n
theorem Lane.fill_wants (l : Lane) (now window again : ℕ) : ∀ m ∈ (l.fill now window again).2, ∃ n a, m = .want n a :=
  (Lane.askAll_same ..).2.2.2.2.1

theorem Lane.prune_eq (l : Lane) (now : ℕ) (wanted : Name → Bool) : l.prune now wanted =
    ({ l with streams := l.streams.filter (wanted ·.1)
              stale := (l.streams.filter fun x => !wanted x.1 && x.2.upTo.isSome).foldl Lane.addMark l.stale
              came := if (l.streams.filter fun x => !wanted x.1 && x.2.upTo.isSome) = [] then l.came else now },
      (l.streams.filter fun x => !wanted x.1 && x.2.upTo.isSome).map (withdrawal ·.1)) := rfl

theorem Lane.marks (dropped : List (Name × Stream)) (stale : List (Name × ℕ × ℕ × ℕ))
    (h : Rises stale ∧ ∀ x ∈ stale, 1 ≤ x.2.2.1) :
    (Rises (dropped.foldl Lane.addMark stale) ∧ ∀ x ∈ dropped.foldl Lane.addMark stale, 1 ≤ x.2.2.1) ∧
      ((dropped.foldl Lane.addMark stale).map (·.2.1)).sum ≤ (stale.map (·.2.1)).sum + (dropped.map (·.2.flying)).sum := by
  induction dropped generalizing stale with
  | nil => simpa using h
  | cons y dropped ih =>
    rw [List.foldl_cons]
    by_cases c : stale.length < 1024 ∨ (look stale y.1).isSome
    swap
    · have e : Lane.addMark stale y = stale := if_neg c
      have := ih stale h
      rw [e]; exact ⟨this.1, le_trans this.2 (by simp only [List.map_cons, List.sum_cons]; omega)⟩
    have e : Lane.addMark stale y = put stale y.1 (min (((look stale y.1).getD (0, 0, y.2.sent.1)).1 + y.2.flying) (2 ^ 64 - 1),
      min (((look stale y.1).getD (0, 0, y.2.sent.1)).2.1 + 1) (2 ^ 32 - 1), ((look stale y.1).getD (0, 0, y.2.sent.1)).2.2) :=
      if_pos c
    have := ih (Lane.addMark stale y) (e ▸ ⟨h.1.put _ _, fun x hx => ?_⟩)
    · refine ⟨this.1, le_trans this.2 ?_⟩
      have a := sum_put h.1 y.1 (min (((look stale y.1).getD (0, 0, y.2.sent.1)).1 + y.2.flying) (2 ^ 64 - 1),
        min (((look stale y.1).getD (0, 0, y.2.sent.1)).2.1 + 1) (2 ^ 32 - 1), ((look stale y.1).getD (0, 0, y.2.sent.1)).2.2) (·.1)
      have b : ((look stale y.1).map (·.1)).getD 0 = ((look stale y.1).getD (0, 0, y.2.sent.1)).1 := by
        cases look stale y.1 <;> rfl
      simp only [e, List.map_cons, List.sum_cons]
      omega
    · rcases mem_put.1 hx with rfl | ⟨hx, -⟩
      · dsimp only; omega
      · exact h.2 x hx

/-- A mark is added only below 1,024 marks. -/
theorem Lane.mark_length {stale : List (Name × ℕ × ℕ × ℕ)} (h : Rises stale) (y : Name × Stream) :
    Rises (Lane.addMark stale y) ∧ (Lane.addMark stale y).length ≤ max 1024 stale.length := by
  unfold Lane.addMark
  dsimp only
  split_ifs with c
  · refine ⟨h.put _ _, ?_⟩
    rcases c with c | c
    · exact le_trans (length_put_le h _ _) (by omega)
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 c
      exact le_trans (length_of_keys (keys_put h hv _)).le (le_max_right ..)
  · exact ⟨h, le_max_right ..⟩
theorem Lane.marks_length (dropped : List (Name × Stream)) {stale : List (Name × ℕ × ℕ × ℕ)} (h : Rises stale) :
    (dropped.foldl Lane.addMark stale).length ≤ max 1024 stale.length := by
  induction dropped generalizing stale with
  | nil => exact le_max_right ..
  | cons y dropped ih =>
    have a := Lane.mark_length h y
    have := ih a.1
    rw [List.foldl_cons]; omega

theorem Lane.prune_good {l : Lane} {now : ℕ} (h : l.Good B now) (wanted : Name → Bool) :
    (l.prune now wanted).1.Good B now ∧ (l.prune now wanted).1.streams.length ≤ l.streams.length ∧
      (l.prune now wanted).2.length ≤ l.streams.length ∧ (l.prune now wanted).1.flying ≤ l.flying := by
  rw [Lane.prune_eq]
  have a := Lane.marks (l.streams.filter fun x => !wanted x.1 && x.2.upTo.isSome) l.stale h.stale
  refine ⟨⟨⟨h.streams.1.filter _, fun x hx => h.streams.2 x (List.mem_filter.1 hx).1⟩, a.1, h.times,
    fun x hx => h.since x (List.mem_filter.1 hx).1, by dsimp only; split_ifs; exacts [h.came, le_rfl], h.ended⟩, List.length_filter_le .., by simpa using List.length_filter_le .., ?_⟩
  have b := sum_filter_two l.streams (wanted ·.1) (fun x => !wanted x.1 && x.2.upTo.isSome) (·.2.flying)
    fun x c d => by simp [c] at d
  simp only [Lane.flying]
  omega

theorem Lane.fresh_good (now : ℕ) : ({} : Lane).Good B now := ⟨by simp [Rises], by simp [Rises], by simp, by simp, Nat.zero_le _, Nat.zero_le _⟩

theorem Lane.want_good {l : Lane} {now : ℕ} (h : l.Good B now) (n : Name) (order most : ℕ) (hm : most ≤ B) :
    (l.want n order most).Good B now ∧ (l.want n order most).streams.length ≤ l.streams.length + 1 := by
  refine ⟨⟨⟨h.streams.1.put _ _, fun x hx => ?_⟩, h.stale, h.times, fun x hx => ?_, h.came, h.ended⟩, length_put_le h.streams.1 _ _⟩
  rcases mem_put.1 hx with rfl | ⟨hx, -⟩
  · cases e : look l.streams n with
    | none => exact Stream.fresh_good order most hm
    | some s =>
      have g := h.streams.2 _ (mem_of_look e)
      exact ⟨hm, g.held, g.asked, g.upTo, g.ahead, g.done⟩
  · exact h.streams.2 x hx
  rcases mem_put.1 hx with rfl | ⟨hx, -⟩
  · cases e : look l.streams n with
    | none => exact Nat.zero_le _
    | some s => exact h.since (n, s) (mem_of_look e)
  · exact h.since x hx

theorem Lane.want_flying {l : Lane} (h : Rises l.streams) (n : Name) (order most : ℕ)
    (hm : ∀ s ∈ look l.streams n, most ≤ s.most) : (l.want n order most).flying ≤ l.flying := by
  have a := sum_put h n { (look l.streams n).getD {} with order, most } Stream.flying
  simp only [Lane.want, Lane.flying]
  cases e : look l.streams n with
  | none => simp only [e, Option.map_none, Option.getD_none, Stream.flying] at a ⊢; omega
  | some s =>
    have := hm s e
    simp only [e, Option.map_some, Option.getD_some] at a ⊢
    have : ({ s with order, most } : Stream).flying ≤ s.flying := by simp only [Stream.flying]; split <;> omega
    omega

theorem Lane.Good.later {l : Lane} {now later : ℕ} (h : l.Good B now) (hl : now ≤ later) : l.Good B later :=
  ⟨h.streams, h.stale, ⟨le_trans h.times.1 hl, h.times.2⟩, h.since, le_trans h.came hl, le_trans h.ended hl⟩

/-- The wait of the stream's open requests has ended. -/
def Lane.due (l : Lane) (now : ℕ) (s : Stream) : Bool := s.upTo.isSome && s.since + l.wait ≤ now
/-- The stream after its wait has ended. -/
def Lane.shut (l : Lane) (now : ℕ) (s : Stream) : Stream :=
  if l.due now s then { s with upTo := none, misses := min (s.misses + 1) (2 ^ 32 - 1), yields := l.least now < s.leave } else s
/-- The marks that stay at a tick. -/
def Lane.kept (l : Lane) (now : ℕ) : List (Name × ℕ × ℕ × ℕ) := if l.came + l.wait ≤ now then [] else l.stale
/-- The lane of a tick whose wait has ended, before it fills again. -/
def Lane.closed (l : Lane) (now : ℕ) : Lane :=
  { l with streams := l.streams.map fun x => (x.1, l.shut now x.2), stale := l.kept now,
           wait := min 256 (2 * l.wait), ended := now }
theorem Lane.shut_same (l : Lane) (now : ℕ) (s : Stream) : (l.shut now s).view = s.view ∧ (l.shut now s).since = s.since ∧
    (l.shut now s).flying ≤ s.flying ∧ ∀ e ∈ (l.shut now s).upTo, s.upTo = some e ∧ now < s.since + l.wait := by
  unfold Lane.shut
  split_ifs with c
  · exact ⟨rfl, rfl, by simp [Stream.flying], by simp⟩
  · refine ⟨rfl, rfl, le_rfl, fun e he => ⟨he, ?_⟩⟩
    simpa [Lane.due, Option.mem_def.1 he] using c
theorem Lane.closed_look (l : Lane) (now : ℕ) (n : Name) : look (l.closed now).streams n = (look l.streams n).map (l.shut now) :=
  look_map l.streams (fun _ s => l.shut now s) n
theorem Lane.kept_le (l : Lane) (now : ℕ) : (l.kept now).Sublist l.stale := by
  unfold Lane.kept; split_ifs
  exacts [List.nil_sublist _, List.Sublist.refl _]
theorem Lane.closed_good {l : Lane} {now : ℕ} (h : l.Good B now) (t : ℕ) (ht : t ≤ now := by rfl) : (l.closed t).Good B now := by
  refine ⟨⟨h.streams.1.map _, fun x hx => ?_⟩, ⟨List.Pairwise.sublist (l.kept_le t) h.stale.1,
    fun x hx => h.stale.2 x ((l.kept_le t).subset hx)⟩, ⟨h.times.1, ?_⟩, fun x hx => ?_, h.came, ht⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have g := h.streams.2 y hy
    simp only [Lane.shut]
    split_ifs
    · exact ⟨g.most, g.held, g.asked, by simp, g.ahead, fun d => ⟨(g.done d).1, (g.done d).2.1, rfl⟩⟩
    · exact g
  · have := h.times
    simp only [Lane.closed]; omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (l.shut_same t y.2).2.1 ▸ h.since y hy
theorem Lane.closed_flying (l : Lane) (now : ℕ) : (l.closed now).flying ≤ l.flying := by
  have a : ((l.closed now).streams.map (·.2.flying)).sum ≤ (l.streams.map (·.2.flying)).sum := by
    simp only [Lane.closed, List.map_map]
    exact List.sum_le_sum fun x _ => (l.shut_same now x.2).2.2.1
  have b : ((l.kept now).map (·.2.1)).sum ≤ (l.stale.map (·.2.1)).sum := by unfold Lane.kept; split_ifs <;> simp
  exact Nat.add_le_add a b
/-- After a silent wait of the lane, all requests close and all marks go. -/
theorem Lane.closed_silent {l : Lane} {t now : ℕ} (h : l.Good B t) (c : l.heard + l.wait ≤ now) (c' : l.came + l.wait ≤ now) :
    (∀ x ∈ (l.closed now).streams, x.2.upTo = none) ∧ (l.closed now).stale = [] ∧ (l.closed now).flying = 0 := by
  have a : ∀ x ∈ (l.closed now).streams, x.2.upTo = none := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := h.since y hy
    by_contra d
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 d
    have := ((l.shut_same now y.2).2.2.2 e he).2
    omega
  have b : (l.closed now).stale = [] := if_pos c'
  refine ⟨a, b, ?_⟩
  have : ((l.closed now).streams.map (·.2.flying)).sum = 0 := List.sum_eq_zero fun v hv => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    simp [Stream.flying, a x hx]
  simp [Lane.flying, this, b]
theorem Lane.closed_view (l : Lane) (now : ℕ) (n : Name) :
    (look (l.closed now).streams n).map Stream.view = (look l.streams n).map Stream.view := by
  rw [Lane.closed_look]
  cases look l.streams n with
  | none => rfl
  | some s => exact congrArg some (l.shut_same now s).1

/-- The streams whose wait has ended. -/
def Lane.missed (l : Lane) (now : ℕ) : List Name := (l.streams.filter (l.due now ·.2)).map (·.1)
/-- Those that get no room when the window fills again. -/
def Lane.gaveWay (l : Lane) (now window : ℕ) : List (Name × Stream) :=
  (l.missed now).filterMap fun n => ((look ((l.closed now).fill now window chunk).1.streams n).filter (·.upTo.isNone)).map (n, ·)
theorem Lane.tick_eq (l : Lane) (now window busy : ℕ) : l.tick now window busy =
    if now < l.ends busy ∨ (l.missed now = [] ∧ (l.kept now).length = l.stale.length)
    then (l, []) else
      ({ ((l.closed now).fill now window chunk).1 with
          stale := (l.gaveWay now window).foldl Lane.addMark ((l.closed now).fill now window chunk).1.stale },
        (l.gaveWay now window).map (withdrawal ·.1) ++ ((l.closed now).fill now window chunk).2) := rfl
theorem Lane.mem_gaveWay {l : Lane} {now window : ℕ} {x : Name × Stream} : x ∈ l.gaveWay now window ↔ x.1 ∈ l.missed now ∧
    look ((l.closed now).fill now window chunk).1.streams x.1 = some x.2 ∧ x.2.upTo = none := by
  simp only [Lane.gaveWay, List.mem_filterMap, Option.map_eq_some_iff, Option.filter_eq_some_iff, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨n, hn, s, ⟨h1, h2⟩, rfl⟩; exact ⟨hn, h1, h2⟩
  · rintro ⟨hn, h1, h2⟩; exact ⟨x.1, hn, x.2, ⟨h1, h2⟩, rfl⟩
theorem Lane.gaveWay_length (l : Lane) (now window : ℕ) : (l.gaveWay now window).length ≤ l.streams.length :=
  le_trans (List.length_filterMap_le ..) (by simpa [Lane.missed] using List.length_filter_le ..)
theorem foldl_min_le (l : List ℕ) (a : ℕ) : l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    have := ih (min a y)
    refine ⟨le_trans this.1 (min_le_left ..), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [le_trans this.1 (min_le_right ..), this.2 x hx]
theorem Lane.oldest_le (l : Lane) : l.oldest ≤ l.heard ∧ ∀ y ∈ l.streams, y.2.upTo.isSome → l.oldest ≤ y.2.since :=
  ⟨(foldl_min_le ..).1, fun _ hy ho => (foldl_min_le ..).2 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hy, ho⟩))⟩

theorem Lane.tick_good {l : Lane} {now window : ℕ} (h : l.Good B now) (hw : window ≤ 255 * chunk) (busy : ℕ) :
    (l.tick now window busy).1.Good B now ∧ (l.tick now window busy).1.streams.map (·.1) = l.streams.map (·.1) ∧
      (l.tick now window busy).2.length ≤ 2 * l.streams.length ∧
      (l.tick now window busy).1.flying ≤ max window l.flying := by
  rw [Lane.tick_eq]
  split_ifs
  · exact ⟨h, rfl, by simp, by simp⟩
  have a := Lane.fill_good (Lane.closed_good h now) hw chunk
  have k : (l.closed now).streams.map (·.1) = l.streams.map (·.1) := by simp [Lane.closed]
  have m := Lane.marks (l.gaveWay now window) _ a.1.stale
  refine ⟨⟨a.1.streams, m.1, a.1.times, a.1.since, a.1.came, a.1.ended⟩, a.2.1.trans k, ?_, ?_⟩
  · have b := l.gaveWay_length now window
    have c := length_of_keys k
    have := a.2.2.2.2.1
    simp only [List.length_append, List.length_map]; omega
  · have b := a.2.2.2.2.2
    have e := l.closed_flying now
    have c : ((l.gaveWay now window).map (·.2.flying)).sum = 0 := List.sum_eq_zero fun v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      simp [Stream.flying, (Lane.mem_gaveWay.1 hx).2.2]
    have := m.2
    simp only [Lane.flying] at b e ⊢
    omega

theorem Lane.tick_view (l : Lane) (now window busy : ℕ) (n : Name) :
    (look (l.tick now window busy).1.streams n).map Stream.view = (look l.streams n).map Stream.view := by
  rw [Lane.tick_eq]
  split_ifs
  · rfl
  · exact (Lane.fill_view ..).trans (l.closed_view now n)
theorem Lane.tick_wants (l : Lane) (now window busy : ℕ) : ∀ m ∈ (l.tick now window busy).2, ∃ n a, m = .want n a := by
  rw [Lane.tick_eq]
  split_ifs
  · simp
  · intro m hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨n, -, rfl⟩ := List.mem_map.1 hm; exact ⟨_, _, rfl⟩
    · exact Lane.fill_wants _ _ _ _ m hm

/-- The streams b are the streams a, but for the ticks from which they wait. -/
def Retimed (a b : List (Name × Stream)) : Prop := ∃ f : Name → Stream → ℕ, b = a.map fun x => (x.1, x.2.at (f x.1 x.2))
theorem Retimed.refl (a : List (Name × Stream)) : Retimed a a := ⟨fun _ s => s.since, by simp [Stream.at]⟩
theorem Retimed.trans {a b c} (h : Retimed a b) (h' : Retimed b c) : Retimed a c := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨g, rfl⟩ := h'
  exact ⟨fun n s => g n (s.at (f n s)), by simp [Stream.at]⟩
theorem Retimed.keys {a b} (h : Retimed a b) : b.map (·.1) = a.map (·.1) := by obtain ⟨f, rfl⟩ := h; simp
theorem Retimed.rises {a b} (h : Retimed a b) (ha : Rises a) : Rises b := by obtain ⟨f, rfl⟩ := h; exact ha.map _
theorem Retimed.mem {a b} (h : Retimed a b) {y} (hy : y ∈ b) : ∃ x ∈ a, ∃ t, y = (x.1, x.2.at t) := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact ⟨x, hx, _, rfl⟩
theorem Retimed.mem' {a b} (h : Retimed a b) {x} (hx : x ∈ a) : ∃ t, (x.1, x.2.at t) ∈ b := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨_, List.mem_map_of_mem hx⟩
theorem Retimed.look {a b} (h : Retimed a b) (n : Name) : ∃ t, look b n = (look a n).map (·.at t) := by
  obtain ⟨f, rfl⟩ := h
  rw [look_map a (fun n s => s.at (f n s)) n]
  cases Spec.look a n with
  | none => exact ⟨0, rfl⟩
  | some s => exact ⟨_, rfl⟩
theorem Retimed.view {a b} (h : Retimed a b) (n : Name) : (Spec.look b n).map Stream.view = (Spec.look a n).map Stream.view := by
  obtain ⟨t, e⟩ := h.look n
  rw [e]; cases Spec.look a n <;> rfl
theorem Retimed.flying {a b} (h : Retimed a b) : (b.map (·.2.flying)).sum = (a.map (·.2.flying)).sum := by
  obtain ⟨f, rfl⟩ := h; rw [List.map_map]; rfl
theorem Retimed.good {a b} (h : Retimed a b) (ha : Rises a ∧ ∀ x ∈ a, x.2.Good B) : Rises b ∧ ∀ x ∈ b, x.2.Good B :=
  ⟨h.rises ha.1, fun y hy => by obtain ⟨x, hx, t, rfl⟩ := h.mem hy; exact (ha.2 x hx).at t⟩

theorem Lane.renew_streams (l : Lane) (first now : ℕ) : Retimed l.streams (l.renew first now).streams :=
  ⟨fun _ s => if first ≤ s.sent.2 then now else s.since, by simp only [Lane.renew, Stream.renew_eq]⟩
theorem Lane.renew_look (l : Lane) (first now : ℕ) (n : Name) :
    look (l.renew first now).streams n = (look l.streams n).map (·.renew first now) :=
  look_map l.streams (fun _ s => s.renew first now) n
theorem Lane.renew_good {l : Lane} {now : ℕ} (h : l.Good B now) (first : ℕ) :
    (l.renew first now).Good B now ∧ (l.renew first now).flying = l.flying :=
  ⟨⟨(l.renew_streams first now).good h.streams, h.stale, ⟨le_rfl, h.times.2⟩, fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := le_trans (h.since y hy) h.times.1
      simp only [Stream.renew, Lane.renew]; split_ifs
      exacts [le_rfl, this], h.came, h.ended⟩, by
    simp only [Lane.flying, (l.renew_streams first now).flying]; rfl⟩

theorem Lane.note_streams (l : Lane) (now : ℕ) (n : Name) (total len : ℕ) :
    Retimed l.streams (l.note now n total len).1.streams := by
  unfold Lane.note; split
  · exact .refl _
  · exact l.renew_streams ..
theorem Lane.note_look (l : Lane) (now : ℕ) (n : Name) (total len : ℕ) (m : Name) : look (l.note now n total len).1.streams m =
    (look l.streams m).map fun s => match look l.stale n with | none => s | some k => s.renew k.2.2 now := by
  unfold Lane.note; split
  · rename_i e; simp [e]
  · rename_i e; simp only [e]; exact l.renew_look ..

theorem Lane.note_good {l : Lane} {now : ℕ} (h : l.Good B now) (n : Name) (total len : ℕ) :
    (l.note now n total len).1.Good B now ∧ (l.note now n total len).1.streams.map (·.1) = l.streams.map (·.1) ∧
      (l.note now n total len).1.wait = l.wait ∧ (l.note now n total len).1.flying ≤ l.flying := by
  have r := l.note_streams now n total len
  have st := r.good h.streams
  have fl := r.flying
  have ks := r.keys
  revert st fl ks
  unfold Lane.note
  split
  · exact fun _ _ _ => ⟨⟨h.streams, h.stale, h.times, h.since, le_rfl, h.ended⟩, rfl, rfl, le_rfl⟩
  rename_i bytes words first e
  have w : 1 ≤ words := h.stale.2 _ (mem_of_look e)
  dsimp only
  generalize hg : (if total = 0 then decide ((if total = 0 then words - 1 else words) = 0)
    else decide (0 < bytes ∧ bytes - len = 0 ∧ look l.streams n = none)) = gone
  intro st fl ks
  cases gone with
  | true =>
    refine ⟨⟨st, ⟨h.stale.1.erase _, fun x hx => h.stale.2 x (mem_erase.1 hx).1⟩, ⟨le_rfl, h.times.2⟩,
      (Lane.renew_good h first).1.since, le_rfl, h.ended⟩, ks, rfl, ?_⟩
    simp only [Lane.flying, fl]
    exact Nat.add_le_add_left (sum_filter_le l.stale _ (·.2.1)) _
  | false =>
    refine ⟨⟨st, ⟨h.stale.1.put _ _, fun x hx => ?_⟩, ⟨le_rfl, h.times.2⟩, (Lane.renew_good h first).1.since, le_rfl, h.ended⟩, ks, rfl, ?_⟩
    · rcases mem_put.1 hx with rfl | ⟨hx, -⟩
      · dsimp only
        split_ifs at hg ⊢ with c
        · simp at hg; omega
        · exact w
      · exact h.stale.2 x hx
    · have := sum_put h.stale.1 n (bytes - len, if total = 0 then words - 1 else words, first) (·.1)
      simp only [e, Option.map_some, Option.getD_some] at this
      simp only [Lane.flying, Bool.false_eq_true, if_false, fl]; omega

/-- The lane after a chunk that was asked for, before it fills again. -/
def Lane.took (l l' : Lane) (now : ℕ) (n : Name) (s : Stream) (how : Bool × Bool) (total place : ℕ) (bytes : Bytes) (t : ℕ) :
    Lane :=
  { l'.renew s.sent.1 now with
    streams := put (l'.renew s.sent.1 now).streams n ((s.take how total place bytes).1.at t)
    wait := if place = s.held.length then min (max (4 + 2 * (now - l.heard)) (l'.wait * 3 / 4)) 256 else l'.wait }

/-- The three ways in which a chunk is taken: the lane rests, or fills again, or its stream takes the chunk. -/
theorem Lane.take_cases (l : Lane) (now window : ℕ) (n : Name) (marked : Bool) (total place : ℕ) (bytes : Bytes) :
    let l' := (l.note now n total bytes.length).1
    let r := l.take now window n marked total place bytes
    (r = (l', [], none) ∧ (l.note now n total bytes.length).2 = false) ∨
      r = ((l'.fill now window chunk).1, (l'.fill now window chunk).2, none) ∨
      ∃ s how t, total ≠ 0 ∧ look l.streams n = some s ∧ s.done = false ∧ place < s.asked ∧
        ((t = s.since ∨ s.sent.1 ≤ s.sent.2 ∨ ∃ k ∈ look l.stale n, k.2.2 ≤ s.sent.2) ∧ (t = s.since ∨ t = now)) ∧
        let x := (l.took l' now n s how total place bytes t).fill now window (s.take how total place bytes).2.1
        r = (x.1, x.2, (s.take how total place bytes).2.2) := by
  intro l' r
  have hl := l.note_look now n total bytes.length n
  simp only [r, Lane.take]
  by_cases c1 : total = 0
  · rw [if_pos c1]
    split_ifs with c2
    · exact .inr (.inl rfl)
    · exact .inl ⟨rfl, by simpa using c2⟩
  rw [if_neg c1]
  split
  · exact .inr (.inl rfl)
  rename_i s' e
  obtain ⟨s, hs, u, rfl, hu⟩ : ∃ s, look l.streams n = some s ∧ ∃ u, s' = s.at u ∧
      (u = s.since ∨ u = now ∧ ∃ k ∈ look l.stale n, k.2.2 ≤ s.sent.2) := by
    rw [e] at hl
    obtain ⟨s, hs, e'⟩ := Option.map_eq_some_iff.1 hl.symm
    refine ⟨s, hs, ?_⟩
    cases hk : look l.stale n with
    | none => rw [hk] at e'; exact ⟨s.since, e'.symm, .inl rfl⟩
    | some k =>
      rw [hk] at e'
      refine ⟨_, e'.symm.trans (s.renew_eq ..), ?_⟩
      split_ifs with c
      exacts [.inr ⟨rfl, k, rfl, c⟩, .inl rfl]
  by_cases c : (s.at u).done = true ∨ (s.at u).asked ≤ place
  · rw [if_pos c]
    refine .inl ⟨rfl, ?_⟩
    unfold Lane.note
    split
    · rfl
    · simp [c1, hs]
  rw [if_neg c]
  refine .inr (.inr ⟨s, (marked, (look l'.stale n).isSome), if s.sent.1 ≤ s.sent.2 then now else u, c1, hs,
    by simpa [Stream.at] using (not_or.1 c).1, by simpa [Stream.at] using (not_or.1 c).2, ?_, ?_⟩)
  · split_ifs with d
    · exact ⟨.inr (.inl d), .inr rfl⟩
    · exact ⟨hu.imp id fun z => .inr z.2, hu.imp id (·.1)⟩
  · have : (s.at u).renew (s.at u).sent.1 now = s.at (if s.sent.1 ≤ s.sent.2 then now else u) := (s.at u).renew_eq ..
    rw [this, Stream.take_at]
    rfl

theorem Lane.took_good {l l' : Lane} {now : ℕ} (h : l'.Good B now) {n : Name} {s : Stream} (hs : ∃ u, look l'.streams n = some (s.at u))
    (g : s.Good B) (hd : s.done = false) (how : Bool × Bool) (total : ℕ) {place : ℕ} {bytes : Bytes} (hp : place < s.asked)
    (hb : bytes.length ≤ chunk) {t : ℕ} (ht : t ≤ now) :
    (l.took l' now n s how total place bytes t).Good B now ∧
      (l.took l' now n s how total place bytes t).streams.map (·.1) = l'.streams.map (·.1) ∧
      (l.took l' now n s how total place bytes t).flying ≤ l'.flying := by
  have a := Lane.renew_good h s.sent.1
  have t' := Stream.take_good g hd how total place bytes hp hb
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := (l'.renew_streams s.sent.1 now).look n
  rw [hu] at hv
  refine ⟨⟨⟨a.1.streams.1.put _ _, fun x hx => ?_⟩, a.1.stale, ⟨le_rfl, ?_⟩, fun x hx => ?_, h.came, h.ended⟩, ?_, ?_⟩
  · rcases mem_put.1 hx with rfl | ⟨hx, -⟩
    exacts [t'.1.at t, a.1.streams.2 x hx]
  · have := h.times
    simp only [Lane.took]; split_ifs <;> omega
  · rcases mem_put.1 hx with rfl | ⟨hx, -⟩
    exacts [ht, a.1.since x hx]
  · exact (keys_put a.1.streams.1 hv _).trans (l'.renew_streams ..).keys
  · have := sum_put a.1.streams.1 n ((s.take how total place bytes).1.at t) Stream.flying
    simp only [hv, Option.map_some, Option.getD_some] at this
    have e1 : ((s.take how total place bytes).1.at t).flying = (s.take how total place bytes).1.flying := rfl
    have e2 : ((s.at u).at v).flying = s.flying := rfl
    have := t'.2.2.1
    have := a.2
    simp only [Lane.took, Lane.flying] at *; omega

theorem Lane.note_at {l : Lane} (now : ℕ) (m : Name) (total len : ℕ) {n : Name} {s : Stream} (hs : look l.streams n = some s) :
    ∃ u, look (l.note now m total len).1.streams n = some (s.at u) := by
  obtain ⟨t, e⟩ := (l.note_streams now m total len).look n
  exact ⟨t, by rw [e, hs]; rfl⟩

theorem Lane.Good.soon {l : Lane} {now t : ℕ} (h : l.Good B now) {n s} (hs : look l.streams n = some s)
    (ht : t = s.since ∨ t = now) : t ≤ now :=
  ht.elim (fun e => e ▸ le_trans (h.since (n, s) (mem_of_look hs)) h.times.1) (·.le)

theorem Lane.take_good {l : Lane} {now window : ℕ} (h : l.Good B now) (hw : window ≤ 255 * chunk) (n : Name) (marked : Bool)
    (total place : ℕ) (bytes : Bytes) (hb : bytes.length ≤ chunk) :
    (l.take now window n marked total place bytes).1.Good B now ∧
      (l.take now window n marked total place bytes).1.streams.map (·.1) = l.streams.map (·.1) ∧
      (l.take now window n marked total place bytes).1.flying ≤ max window l.flying ∧
      ∀ w ∈ (l.take now window n marked total place bytes).2.2, w.length ≤ B := by
  have a := Lane.note_good h n total bytes.length
  rcases l.take_cases now window n marked total place bytes with ⟨e, -⟩ | e | ⟨s, how, t, -, hs, hd, hp, ht, e⟩
  · rw [e]; exact ⟨a.1, a.2.1, le_trans a.2.2.2 (le_max_right ..), by simp⟩
  · have b := Lane.fill_good a.1 hw chunk
    rw [e]; exact ⟨b.1, by rw [b.2.1, a.2.1], le_trans b.2.2.2.2.2 (max_le_max_left _ a.2.2.2), by simp⟩
  · have g := h.streams.2 _ (mem_of_look hs)
    have c := Lane.took_good (l := l) a.1 (Lane.note_at now n total bytes.length hs) g hd how total hp hb (h.soon hs ht.2)
    have b := Lane.fill_good c.1 hw (s.take how total place bytes).2.1
    rw [e]
    exact ⟨b.1, b.2.1.trans (c.2.1.trans a.2.1), le_trans b.2.2.2.2.2 (max_le_max_left _ (le_trans c.2.2 a.2.2.2)),
      (Stream.take_good g hd how total place bytes hp hb).2.2.2⟩

theorem Lane.take_wants (l : Lane) (now window : ℕ) (n : Name) (marked : Bool) (total place : ℕ) (bytes : Bytes) :
    ∀ m ∈ (l.take now window n marked total place bytes).2.1, ∃ n a, m = .want n a := by
  rcases l.take_cases now window n marked total place bytes with ⟨e, -⟩ | e | ⟨s, _, _, -, -, -, -, -, e⟩ <;> rw [e]
  · simp
  · exact Lane.fill_wants _ _ _ _
  · exact Lane.fill_wants _ _ _ _

end Refine.ChainStreams.Spec
