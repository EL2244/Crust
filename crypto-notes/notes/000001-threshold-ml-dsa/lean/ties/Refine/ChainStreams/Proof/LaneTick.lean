import Refine.ChainStreams.Proof.LanePrune
/-! # A lane at a tick -/
namespace Refine.ChainStreams
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Spec
open alloc.collections.btree.map
variable {B : ℕ}

/-- The wait of the stream's open requests has ended. -/
def over (wait now : ℕ) (s : Stream) : Bool := s.upTo.isSome && s.since + wait ≤ now
/-- A stream whose open requests found no answer. -/
def shut (wait now least : ℕ) (s : Stream) : Stream :=
  if over wait now s then { s with upTo := none, misses := min (s.misses + 1) (2 ^ 32 - 1), yields := least < s.leave } else s

theorem rises_of_keys {K V W : Type} [LinearOrder K] {m : List (K × V)} {m' : List (K × W)} (e : m'.map (·.1) = m.map (·.1))
    (h : Rises m) : Rises m' := by
  have : (m.map (·.1)).Pairwise (· < ·) := List.pairwise_map.2 h
  exact List.pairwise_map.1 (e ▸ this)

theorem stream_due (s : streams.Stream) (wait now : U64) (hb : s.since.val + wait.val ≤ 2 ^ 41) :
    streams.Stream.due s wait now ⦃ r => r = over wait.val now.val (toStream s) ⦄ := by
  unfold streams.Stream.due
  dsimp only
  by_cases ho : s.open.isSome = true
  · rw [if_pos (show core.option.Option.is_some s.open = true from ho)]
    step as ⟨i, hi⟩
    have : i ≤ now ↔ s.since.val + wait.val ≤ now.val := by rw [← hi]; rfl
    simp only [over, toStream, Option.isSome_map, ho, Bool.true_and]
    exact decide_eq_decide.2 this
  · rw [if_neg (show ¬ core.option.Option.is_some s.open = true from ho)]
    simp [over, toStream, ho]

theorem lane_least (l : streams.Lane) (now : U64) (hb : ∀ x ∈ (toLane l).streams, x.2.since + l.wait.val ≤ 2 ^ 41) :
    streams.Lane.least l now ⦃ r => r.val = (toLane l).least now.val ⦄ := by
  unfold streams.Lane.least streams.Lane.least_loop
  simp only [BTreeMap.iter, bind_tc_ok]
  refine iter_loop _ (fun m (x : U64) => (∀ y ∈ m, y.2.since.val + l.wait.val ≤ 2 ^ 41) ∧
    ((m.filter fun y => over l.wait.val now.val (toStream y.2)).map (·.2.leave.val)).foldl min x.val = (toLane l).least now.val)
    _ _ _ ⟨fun y hy => hb _ (List.mem_map_of_mem (f := fun x => (toName x.1, toStream x.2)) hy), ?_⟩ ?_ ?_
  · have : core.num.U64.MAX.val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax]
    rw [this]
    simp only [Lane.least, toLane, read, List.filter_map, List.map_map, Function.comp_def]
    rfl
  · rintro ⟨a, s⟩ m x ⟨h1, h2⟩
    simp only [streams.Lane.least_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (stream_due s l.wait now (h1 _ List.mem_cons_self)) fun b hb => ?_
    have rest : ∀ y ∈ m, y.2.since.val + l.wait.val ≤ 2 ^ 41 := fun y hy => h1 y (List.mem_cons_of_mem _ hy)
    cases b with
    | true =>
      simp only [if_true]
      step as ⟨y, hy⟩
      exact ⟨_, rfl, rest, by rw [← h2, hy]; simp [← hb]⟩
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨_, rfl, rest, by rw [← h2]; simp [← hb]⟩
  · rintro x ⟨h1, h2⟩
    simp only [streams.Lane.least_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using h2⟩

theorem lane_miss (l : streams.Lane) (n : RName) (wait now least : U64) (s : Stream) (h : Rises (toLane l).streams)
    (hs : look (toLane l).streams (toName n) = some s) (hb : s.since + wait.val ≤ 2 ^ 41) :
    streams.Lane.miss l n (wait, now) least ⦃ r => r.1 = over wait.val now.val s ∧
      toLane r.2 = { toLane l with streams := put (toLane l).streams (toName n) (shut wait.val now.val least.val s) } ⦄ := by
  unfold streams.Lane.miss
  obtain ⟨back, e, -, h1⟩ := get_mut_eq core.core.clone.CloneGlobal nameOrd reads_name h n
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  have look_eq : look (toLane l).streams (toName n) = (found toName l.streams n).map toStream := look_read n
  rw [hs] at look_eq
  cases hf : found toName l.streams n with
  | none => simp [hf] at look_eq
  | some t =>
    obtain rfl : s = toStream t := by simpa [hf] using look_eq
    rw [hf] at h1
    dsimp only
    refine spec_bind (stream_due t wait now hb) fun b c => ?_
    cases b with
    | true =>
      simp only [lift, bind_tc_ok, spec_ok, ← c, shut, if_true, true_and]
      simp only [toLane, h1 _ rfl]
      simp only [toStream, u32_sat_add]
      rfl
    | false =>
      simp only [spec_ok, ← c, shut, Bool.false_eq_true, if_false, true_and]
      simp only [toLane, h1 t rfl]

theorem lane_miss_all (w : Words64) (l : streams.Lane) (now : U64) (h : Rises (toLane l).streams)
    (hn : l.streams.items.length < 2 ^ 62) (hb : ∀ x ∈ (toLane l).streams, x.2.since + l.wait.val ≤ 2 ^ 41) :
    streams.Lane.miss_all l now ⦃ r => r.1.val.map toName = ((toLane l).streams.filter (over l.wait.val now.val ·.2)).map (·.1) ∧
      toLane r.2 = { toLane l with streams := (toLane l).streams.map fun x =>
        (x.1, shut l.wait.val now.val ((toLane l).least now.val) x.2) } ⦄ := by
  have hbig := big w
  unfold streams.Lane.miss_all
  refine spec_bind (lane_least l now hb) fun least hleast => ?_
  rw [← hleast]
  obtain ⟨names, e, hnames⟩ := spec_imp_exists (keys_spec (BuiltinClone RName) (fun _ => rfl) l.streams (by omega))
  simp only [e, bind_tc_ok]
  set S := (toLane l).streams with hS
  have hlen : names.val.length = S.length := by rw [hnames, hS, toLane_streams, length_read, List.length_map]
  have hname (i : ℕ) (hi : i < names.val.length) : toName names.val[i] = (S[i]'(by omega)).1 := by
    simp only [hnames, hS, toLane_streams, read, List.getElem_map]
  unfold streams.Lane.miss_all_loop
  refine Rust.index_loop _ (fun i (x : streams.Lane × alloc.vec.Vec RName) =>
    toLane x.1 = { toLane l with streams := (S.take i).map (fun x => (x.1, shut l.wait.val now.val least.val x.2)) ++ S.drop i } ∧
    x.2.val.map toName = ((S.take i).filter (over l.wait.val now.val ·.2)).map (·.1)) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨by simp [hS], by simp⟩
  · rintro i it it' ⟨x, out⟩ hi e ⟨h1, h3⟩
    dsimp only at h1 h3
    have hi : i.val < names.val.length := by simpa using hi
    have hi' : i.val < S.length := by omega
    obtain ⟨A, y, C, c1, c2, c3, c4, c5, c6, c7⟩ := cut_at S hi'
    have hk0 := hname _ hi
    rw [c5] at hk0
    simp only [c2, c4]
    rw [c1] at h3
    rw [c1, c3] at h1
    have hout : out.val.length ≤ i.val := by
      have := congrArg List.length h3
      simp only [List.length_map] at this
      rw [this, ← c6]
      exact List.length_filter_le ..
    simp only [streams.Lane.miss_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨n, hn'⟩
    have hk : toName n = y.1 := by rw [hn']; exact hk0
    have hx : (toLane x).streams = A.map (fun x => (x.1, shut l.wait.val now.val least.val x.2)) ++ (toName n, y.2) :: C := by rw [h1, hk]
    have hr : Rises (toLane x).streams := by
      have : Rises (A ++ y :: C) := c7 ▸ h
      rw [h1]
      exact rises_of_keys (by simp) this
    have hl : look (toLane x).streams (toName n) = some y.2 := by rw [hx]; exact look_mid (hx ▸ hr)
    have xw : x.wait.val = l.wait.val := congrArg Lane.wait h1
    obtain ⟨⟨b, x'⟩, e1, h4, h5⟩ := spec_imp_exists (lane_miss x n x.wait now least _ hr hl
      (by rw [xw]; exact hb y (by rw [c7]; simp)))
    dsimp only at h4 h5
    rw [xw] at h4 h5
    have he : put (toLane x).streams (toName n) (shut l.wait.val now.val least.val y.2) = A.map (fun x => (x.1, shut l.wait.val now.val least.val x.2)) ++ (toName n, shut l.wait.val now.val least.val y.2) :: C := by
      rw [hx]; exact put_mid (hx ▸ hr) _
    simp only [e1, bind_tc_ok, uncurry_apply_pair]
    cases hu : over l.wait.val now.val y.2 with
    | true =>
      rw [hu] at h4
      simp only [h4, if_true]
      step as ⟨n2, hn2⟩
      obtain rfl : n2 = n := by rw [hn2, hn']
      step as ⟨out', ho⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [h5, he, h1, hk]; simp
      · simp [ho, h3, hu, List.filter_append, hk]
    | false =>
      rw [hu] at h4
      simp only [h4, Bool.false_eq_true, if_false, spec_ok]
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [h5, he, h1, hk]; simp
      · simp [h3, hu, List.filter_append]
  · rintro it it' ⟨x, out⟩ e ⟨h1, h3⟩
    simp only [streams.Lane.miss_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have : (alloc.vec.Vec.len names).val = S.length := by simpa using hlen
    rw [this, List.take_length] at h1 h3
    rw [List.drop_length, List.append_nil] at h1
    exact ⟨_, rfl, h3, h1⟩

/-- A stream that made way. -/
def madeWay (l : Lane) (n : Name) : Option (Name × Stream) := ((look l.streams n).filter (·.upTo.isNone)).map (n, ·)

theorem lane_closed (l : streams.Lane) (n : RName) (h : Rises (toLane l).streams) : streams.Lane.closed l n ⦃ r =>
    r.map (·.val) = (madeWay (toLane l) (toName n)).map (·.2.sent.1) ⦄ := by
  unfold streams.Lane.closed madeWay
  have look_eq : look (toLane l).streams (toName n) = (found toName l.streams n).map toStream := look_read n
  rw [get_eq core.core.clone.CloneGlobal nameOrd reads_name h n, look_eq]
  cases found toName l.streams n with
  | none => simp
  | some s =>
    obtain ⟨a, b, c⟩ : ∃ a b, s.sent = (a, b) := ⟨_, _, rfl⟩
    cases ho : s.open <;> simp [core.option.Option.is_none, toStream, ho, c, Option.filter]

theorem lane_withdraw (w : Words64) (l : streams.Lane) (missed : Slice RName) (h : Rises (toLane l).streams)
    (h0 : Few 0 (toLane l).stale) (hm : missed.val.length < 2 ^ 62) :
    streams.Lane.withdraw l missed ⦃ r =>
      let gave := (missed.val.map toName).filterMap (madeWay (toLane l))
      toLane r.2 = { toLane l with stale := gave.foldl Lane.addMark (toLane l).stale } ∧ Says r.1 (gave.map (withdrawal ·.1)) ⦄ := by
  have hbig := big w
  unfold streams.Lane.withdraw streams.Lane.withdraw_loop
  set M := missed.val.map toName with hM
  refine Rust.index_loop _ (fun i (x : streams.Lane × alloc.vec.Vec streams.Message) =>
    toLane x.1 = { toLane l with stale := ((M.take i).filterMap (madeWay (toLane l))).foldl Lane.addMark (toLane l).stale } ∧
    Few i (toLane x.1).stale ∧
    Says x.2 (((M.take i).filterMap (madeWay (toLane l))).map (withdrawal ·.1))) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨by simp, h0, Says.nil⟩
  · rintro i it it' ⟨x, out⟩ hi e ⟨h1, ⟨h2, hz⟩, h3⟩
    dsimp only at h1 h2 h3 hz
    have hi : i.val < missed.val.length := by simpa using hi
    have hi' : i.val < M.length := by simpa [hM] using hi
    obtain ⟨A, y, C, c1, c2, c3, c4, c5, c6, c7⟩ := cut_at M hi'
    have hk0 : toName missed.val[i.val] = y := by rw [← c5]; simp [hM]
    simp only [c2]
    rw [c1] at h1 h3
    have hout : out.val.length ≤ i.val := by
      rw [h3.length, List.length_map, ← c6]
      exact List.length_filterMap_le ..
    simp only [streams.Lane.withdraw_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨n, hn'⟩
    have hk : toName n = y := by rw [hn']; exact hk0
    have hx : (toLane x).streams = (toLane l).streams := by rw [h1]
    obtain ⟨o, eo, ho'⟩ := spec_imp_exists (lane_closed x n (hx ▸ h))
    have same : madeWay (toLane x) (toName n) = madeWay (toLane l) y := by simp only [madeWay, hx, hk]
    rw [same] at ho'
    simp only [eo, bind_tc_ok]
    cases way : madeWay (toLane l) y with
    | none =>
      obtain rfl : o = none := by simpa [way] using ho'
      simp only [spec_ok]
      exact ⟨_, rfl, by rw [h1]; simp [way, List.filterMap_append], ⟨h2, Nat.le_succ_of_le hz⟩,
        by simpa [way, List.filterMap_append] using h3⟩
    | some z =>
      obtain ⟨first, rfl, hfirst⟩ : ∃ f, o = some f ∧ f.val = z.2.sent.1 := by simpa [way] using ho'
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 way
      have quiet : s.flying = 0 := by
        have : s.upTo = none := by simpa using (Option.filter_eq_some_iff.1 hs).2
        simp [Stream.flying, this]
      dsimp only
      step as ⟨n1, hn1⟩
      obtain rfl : n1 = n := by rw [hn1, hn']
      obtain ⟨u, eu, hu⟩ := spec_imp_exists (lane_mark w x n1 0#usize first s (by simp [quiet]) hfirst h2 (by omega))
      simp only [eu, bind_tc_ok]
      step as ⟨n2, hn2⟩
      obtain rfl : n2 = n1 := by rw [hn2, hn']
      step as ⟨out', ho⟩
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · rw [hu, h1, hk]; simp [way, List.filterMap_append]
      · rw [hu]; exact ⟨withMark_rises h2 _, (withMark_length h2 _).trans (Nat.succ_le_succ hz)⟩
      · unfold Says at h3 ⊢
        simp [ho, h3, way, List.filterMap_append, toMessage, withdrawal, hk, toAsked]
  · rintro it it' ⟨x, out⟩ e ⟨h1, -, h3⟩
    simp only [streams.Lane.withdraw_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have : (Slice.len missed).val = M.length := by simp [hM]
    rw [this, List.take_length] at h1 h3
    exact ⟨_, rfl, h1, h3⟩

theorem lane_oldest (l : streams.Lane) : streams.Lane.oldest l ⦃ r => r.val = (toLane l).oldest ∧ r.val ≤ l.heard.val ⦄ := by
  unfold streams.Lane.oldest streams.Lane.oldest_loop
  simp only [BTreeMap.iter, bind_tc_ok]
  refine iter_loop _ (fun m (x : U64) => x.val ≤ l.heard.val ∧
    ((m.filter (·.2.open.isSome)).map (·.2.since.val)).foldl min x.val = (toLane l).oldest) _ _ _ ⟨le_rfl, ?_⟩ ?_ ?_
  · simp [Lane.oldest, toLane, read, List.filter_map, Function.comp_def, toStream]
  · rintro ⟨a, s⟩ m x ⟨h1, h2⟩
    simp only [streams.Lane.oldest_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair]
    by_cases c : s.open.isSome = true
    · rw [if_pos (show core.option.Option.is_some s.open = true from c)]
      step as ⟨y, hy⟩
      exact ⟨_, rfl, by omega, by rw [← h2, hy]; simp [c]⟩
    · rw [if_neg (show ¬ core.option.Option.is_some s.open = true from c)]
      exact (spec_ok _).2 ⟨_, rfl, h1, by rw [← h2]; simp [c]⟩
  · rintro x ⟨h1, h2⟩
    simp only [streams.Lane.oldest_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using h2, h1⟩

theorem lane_renew (w : Words64) (l : streams.Lane) (first now : U64) (h : Rises (toLane l).streams)
    (hn : l.streams.items.length < 2 ^ 62) :
    streams.Lane.renew l first now ⦃ r => toLane r = (toLane l).renew first.val now.val ⦄ := by
  have hbig := big w
  unfold streams.Lane.renew
  obtain ⟨names, e, hnames⟩ := spec_imp_exists (keys_spec (BuiltinClone RName) (fun _ => rfl) l.streams (by omega))
  simp only [e, bind_tc_ok]
  set S := (toLane l).streams with hS
  have hlen : names.val.length = S.length := by rw [hnames, hS, toLane_streams, length_read, List.length_map]
  have hname (i : ℕ) (hi : i < names.val.length) : toName names.val[i] = (S[i]'(by omega)).1 := by
    simp only [hnames, hS, toLane_streams, read, List.getElem_map]
  unfold streams.Lane.renew_loop
  refine Rust.index_loop _ (fun i (x : streams.Lane) => toLane x = { toLane l with
    heard := now.val, streams := (S.take i).map (fun x => (x.1, x.2.renew first.val now.val)) ++ S.drop i }) _ _ _ _ (by simp) ?_ ?_ ?_
  · simp [hS, toLane]
  · rintro i it it' x hi e h1
    have hi : i.val < names.val.length := by simpa using hi
    have hi' : i.val < S.length := by omega
    obtain ⟨A, y, C, c1, c2, c3, c4, c5, c6, c7⟩ := cut_at S hi'
    have hk0 := hname _ hi
    rw [c5] at hk0
    simp only [c2, c4]
    rw [c1, c3] at h1
    simp only [streams.Lane.renew_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨n, hn'⟩
    have hk : toName n = y.1 := by rw [hn']; exact hk0
    have hx : (toLane x).streams = A.map (fun x => (x.1, x.2.renew first.val now.val)) ++ (toName n, y.2) :: C := by rw [h1, hk]
    have hr : Rises (toLane x).streams := by
      have : Rises (A ++ y :: C) := c7 ▸ h
      rw [h1]
      exact rises_of_keys (by simp) this
    have hl : look (toLane x).streams (toName n) = some y.2 := by rw [hx]; exact look_mid (hx ▸ hr)
    obtain ⟨back, eb, -, hb⟩ := get_mut_eq core.core.clone.CloneGlobal nameOrd reads_name hr n
    have look_eq : look (toLane x).streams (toName n) = (found toName x.streams n).map toStream := look_read n
    rw [hl] at look_eq
    obtain ⟨t, hf, ht⟩ := Option.map_eq_some_iff.1 look_eq.symm
    obtain ⟨t', et, ht'⟩ := spec_imp_exists (stream_renew t first now)
    simp only [streams.Lane.renew_one, eb, hf, et, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have h6 : toLane { x with streams := back (some t') } = { toLane x with streams := read toName toStream (back (some t')) } := rfl
    rw [h6, hb t' (by simp [hf]), ← toLane_streams, hx, put_mid (hx ▸ hr), ht', ht, h1, hk]; simp
  · rintro it it' x e h1
    simp only [streams.Lane.renew_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have : (alloc.vec.Vec.len names).val = S.length := by simpa using hlen
    rw [this, List.take_length, List.drop_length, List.append_nil] at h1
    exact ⟨_, rfl, h1⟩

/-- The lane of a tick that acts, before it fills again. -/
def shutLane (l : Lane) (now : ℕ) : Lane :=
  { l with streams := l.streams.map fun x => (x.1, shut l.wait now (l.least now) x.2), stale := if l.came + l.wait ≤ now then [] else l.stale,
           wait := min 256 (2 * l.wait), ended := now }
theorem tick_form (l : Lane) (now window busy : ℕ) : l.tick now window busy =
    let missed := (l.streams.filter (over l.wait now ·.2)).map (·.1)
    if now < l.ends busy ∨ (missed = [] ∧ (shutLane l now).stale.length = l.stale.length)
    then (l, []) else
      let r := (shutLane l now).fill now window chunk
      let gave := missed.filterMap (madeWay r.1)
      ({ r.1 with stale := gave.foldl Lane.addMark r.1.stale }, gave.map (withdrawal ·.1) ++ r.2) := rfl
theorem shutLane_good {l : Lane} {now : ℕ} (h : l.Good B now) : (shutLane l now).Good B now := by
  refine ⟨⟨h.streams.1.map _, fun x hx => ?_⟩, ?_, ⟨h.times.1, ?_⟩, fun x hx => ?_, h.came, le_rfl⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have g := h.streams.2 y hy
    unfold shut
    dsimp only
    split_ifs
    · exact ⟨g.most, g.held, g.asked, by simp, g.ahead, fun d => ⟨(g.done d).1, (g.done d).2.1, rfl⟩⟩
    · exact g
  · unfold shutLane; dsimp only; split_ifs
    exacts [by simp [Rises], h.stale]
  · have := h.times
    simp only [shutLane]; omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := h.since y hy
    unfold shut
    dsimp only
    split_ifs <;> exact this

theorem lane_ends (l : streams.Lane) (busy : U64) {now : ℕ} (h : (toLane l).Good B now) (ht : now ≤ 2 ^ 40) :
    streams.Lane.ends l busy ⦃ r => r.val = (toLane l).ends busy.val ⦄ := by
  obtain ⟨t1, t2, t3⟩ : l.heard.val ≤ now ∧ 4 ≤ l.wait.val ∧ l.wait.val ≤ 256 := h.times
  have t4 : l.ended.val ≤ now := h.ended
  have hrefill : streams.REFILL.val = 16 := by simp [streams.REFILL]
  unfold streams.Lane.ends
  refine spec_bind (lane_oldest l) fun heard ⟨hh, hle⟩ => ?_
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have v2 : i2.val = max heard.val (min busy.val (heard.val + 16)) := by
    rw [hi2, hi1, hi, hrefill]
  have b2 : i2.val ≤ 2 ^ 41 := by omega
  step as ⟨due, hdue⟩
  step as ⟨i3, hi3⟩
  simp only [streams.WAIT, uncurry_apply_pair]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  rw [hi7, hi6, hi5, hi3, hdue, v2, hh]; rfl

theorem lane_tick (w : Words64) (hB : B < 2 ^ 32) (l : streams.Lane) (now : U64) (window : Usize) (busy : U64)
    (h : (toLane l).Good B now.val) (hn : l.streams.items.length < 2 ^ 62) (hz : (toLane l).stale.length ≤ 2 ^ 60)
    (hw : window.val ≤ 255 * chunk) (ht : now.val ≤ 2 ^ 40) :
    streams.Lane.tick l now window busy ⦃ r => toLane r.2 = ((toLane l).tick now.val window.val busy.val).1 ∧
      Says r.1 ((toLane l).tick now.val window.val busy.val).2 ⦄ := by
  have hbig := big w
  obtain ⟨t1, t2, t3⟩ : l.heard.val ≤ now.val ∧ 4 ≤ l.wait.val ∧ l.wait.val ≤ 256 := h.times
  unfold streams.Lane.tick
  refine spec_bind (lane_ends l busy h ht) fun i3 v3 => ?_
  rw [tick_form]
  dsimp only
  by_cases early : now < i3
  · have : now.val < i3.val := by scalar_tac
    rw [if_pos early, if_pos (.inl (v3 ▸ this))]
    simp [Says.nil]
  have late : ¬ now.val < i3.val := by scalar_tac
  rw [if_neg early]
  obtain ⟨⟨missed, x⟩, e, hm, hx⟩ := spec_imp_exists (lane_miss_all w l now h.streams.1 hn fun y hy => by
    have : y.2.since ≤ l.heard.val := h.since y hy
    omega)
  dsimp only at hm hx
  have lw : (toLane l).wait = l.wait.val := rfl
  rw [lw, ← hm]
  have xstale : read toName toMark x.stale = (toLane l).stale := by rw [← toLane_stale, hx]
  have xwait : x.wait.val = l.wait.val := congrArg Lane.wait hx
  have xheard : x.came.val = l.came.val := congrArg Lane.came hx
  have t4 : l.came.val ≤ now.val := h.came
  have xs : x.stale.items.length = (toLane l).stale.length := by rw [← xstale, length_read]
  simp only [e, bind_tc_ok, uncurry_apply_pair, BTreeMap.len]
  step as ⟨i4, hi4⟩
  refine spec_bind (Pₘ := fun bm => read toName toMark bm = (shutLane (toLane l) now.val).stale) ?_ fun bm hbm => ?_
  · have v4 : i4.val = (toLane l).came + (toLane l).wait := by rw [hi4, xheard, xwait]; rfl
    unfold shutLane
    by_cases c : i4 ≤ now
    · rw [if_pos c, if_pos (v4 ▸ c)]; simp [BTreeMap.clear]
    · rw [if_neg c, if_neg (v4 ▸ c)]; simpa using xstale
  have hg := shutLane_good h
  have few : (shutLane (toLane l) now.val).stale.length ≤ (toLane l).stale.length := by
    unfold shutLane; dsimp only; split_ifs <;> simp
  have bs : bm.items.length = (shutLane (toLane l) now.val).stale.length := by rw [← hbm, length_read]
  have ml : missed.val.length ≤ l.streams.items.length := by
    have := congrArg List.length hm
    have h2 := List.length_filter_le (fun y : Name × Stream => over l.wait.val now.val y.2) (toLane l).streams
    simp only [List.length_map, toLane_streams, length_read] at this h2 ⊢; omega
  have rest (due : ¬ (missed.val.map toName = [] ∧ (shutLane (toLane l) now.val).stale.length = (toLane l).stale.length)) :
      (do let (_, i4) := streams.WAIT
          let i5 ← 2#u64 * x.wait
          let i6 ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 i4 i5
          let i7 ← streams.CHUNK
          let (requests, self2) ← streams.Lane.fill { x with stale := bm, wait := i6, ended := now } now window i7
          let s := alloc.vec.Vec.deref missed
          let (out, self3) ← streams.Lane.withdraw self2 s
          let (out1, _) ← alloc.vec.Vec.append Global out requests
          ok (out1, self3)) ⦃ r =>
        let q := (shutLane (toLane l) now.val).fill now.val window.val chunk
        let gave := (missed.val.map toName).filterMap (madeWay q.1)
        toLane r.2 = { q.1 with stale := gave.foldl Lane.addMark q.1.stale } ∧ Says r.1 (gave.map (withdrawal ·.1) ++ q.2) ⦄ := by
    simp only [streams.WAIT, uncurry_apply_pair]
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    have v6 : i6.val = min 256 (2 * l.wait.val) := by rw [hi6, hi5, xwait]
    have hc : toLane { x with stale := bm, wait := i6, ended := now } = shutLane (toLane l) now.val := by
      have h6 : toLane { x with stale := bm, wait := i6, ended := now } =
        { toLane x with stale := read toName toMark bm, wait := i6.val, ended := now.val } := rfl
      rw [h6, hx, v6, hbm]; rfl
    have hlen : x.streams.items.length = l.streams.items.length := by
      have := congrArg (fun y : Lane => y.streams.length) hx
      simpa [toLane_streams] using this
    obtain ⟨⟨requests, y⟩, e1, h1, h2⟩ := spec_imp_exists (lane_fill w hB { x with stale := bm, wait := i6, ended := now } now window i7
      (hc ▸ hg) (by simpa [hlen] using hn) hw (by rw [hi7]; simp [chunk]))
    dsimp only at h1 h2
    rw [hc, hi7] at h1 h2
    obtain ⟨g1, -, g3, -, g5, -⟩ := Lane.fill_good hg hw chunk
    have hs : (alloc.vec.Vec.deref missed).val = missed.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨⟨out, z⟩, e2, h3, h4⟩ := spec_imp_exists (lane_withdraw w y (alloc.vec.Vec.deref missed) (h1 ▸ g1.streams.1)
      ⟨h1 ▸ g1.stale.1, by rw [h1, g3]; omega⟩ (by rw [hs]; omega))
    dsimp only at h3 h4
    rw [hs, h1] at h3 h4
    have l1 : out.val.length ≤ l.streams.items.length := by
      rw [h4.length, List.length_map]
      refine le_trans (List.length_filterMap_le ..) ?_
      rw [List.length_map]; exact ml
    have l2 : requests.val.length ≤ l.streams.items.length := by
      rw [h2.length]
      refine le_trans g5 ?_
      simp [shutLane, toLane_streams]
    have fits : (out.val ++ requests.val).length ≤ Usize.max := by rw [List.length_append]; omega
    simp only [e1, e2, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.append, dif_pos fits, spec_ok]
    refine ⟨h3, ?_⟩
    unfold Says at h2 h4 ⊢
    simp only [List.map_append, ← h2, ← h4]
    simp
  have late' : ¬ now.val < (toLane l).ends busy.val := v3 ▸ late
  step as ⟨b, hb⟩
  cases b with
  | false =>
    have due : ¬ (missed.val.map toName = [] ∧ (shutLane (toLane l) now.val).stale.length = (toLane l).stale.length) :=
      fun c => by rw [List.map_eq_nil_iff] at c; simp [c.1] at hb
    rw [if_neg (not_or.2 ⟨late', due⟩)]
    exact rest due
  | true =>
    have none_missed : missed.val.map toName = [] := by rw [List.map_eq_nil_iff]; simpa using hb.symm
    have s1 := stale_size w bm (by omega)
    have s2 := stale_size w x.stale (by omega)
    simp only [if_true]
    by_cases c : (⟨BitVec.ofNat _ bm.items.length⟩ : Usize) = ⟨BitVec.ofNat _ x.stale.items.length⟩
    · have st : (shutLane (toLane l) now.val).stale.length = (toLane l).stale.length := by rw [← bs, ← xs, ← s1, ← s2, c]
      rw [if_pos c, if_pos (.inr ⟨none_missed, st⟩)]
      simp only [spec_ok, Says.nil, and_true]
      have h6 : toLane { x with stale := bm } = { toLane x with stale := read toName toMark bm } := rfl
      have same : (shutLane (toLane l) now.val).stale = (toLane l).stale := by
        unfold shutLane at st ⊢; dsimp only at st ⊢
        split_ifs at st ⊢
        · exact (List.length_eq_zero_iff.1 st.symm).symm
        · rfl
      have : ((toLane l).streams.map fun x => (x.1, shut l.wait.val now.val ((toLane l).least now.val) x.2)) =
          (toLane l).streams := by
        conv_rhs => rw [← List.map_id (toLane l).streams]
        refine List.map_congr_left fun y hy => ?_
        have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 (hm ▸ none_missed)) y hy
        simp [shut, this]
      rw [h6, hbm, same, hx, this]
    · have due : ¬ (missed.val.map toName = [] ∧ (shutLane (toLane l) now.val).stale.length = (toLane l).stale.length) :=
        fun d => c (UScalar.eq_of_val_eq (by rw [s1, s2, bs, xs, d.2]))
      rw [if_neg c, if_neg (not_or.2 ⟨late', due⟩)]
      exact rest due

end Refine.ChainStreams
