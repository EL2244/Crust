import Refine.ChainStreams.Proof.LaneTick
/-! # A lane takes a chunk -/
namespace Refine.ChainStreams
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Spec
open alloc.collections.btree.map
variable {B : ℕ}

theorem renew_length {l x : streams.Lane} {first now : ℕ} (h : toLane x = (toLane l).renew first now) :
    x.streams.items.length = l.streams.items.length := by
  have := congrArg (fun y : Lane => y.streams.length) h
  simpa [toLane_streams, Lane.renew] using this

theorem lane_note (w : Words64) (l : streams.Lane) (now : U64) (n : RName) (total len : Usize) (h : Rises (toLane l).streams)
    (hn : l.streams.items.length < 2 ^ 62) (h' : Rises (toLane l).stale) (hw : ∀ x ∈ (toLane l).stale, 1 ≤ x.2.2.1) :
    streams.Lane.note l now n total len ⦃ r => (toLane r.2, r.1) = (toLane l).note now.val (toName n) total.val len.val ⦄ := by
  unfold streams.Lane.note
  obtain ⟨m, e, hm⟩ := remove_eq (g := toMark) (m := l.stale) core.core.clone.CloneGlobal nameOrd reads_name h' n
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  have look_eq : look (toLane l).stale (toName n) = (found toName l.stale n).map toMark := look_read (g := toMark) n
  unfold Lane.note
  cases hf : found toName l.stale n with
  | none =>
    rw [hf] at look_eq
    have : toLane { l with stale := m, came := now } = { toLane l with came := now.val } := by
      have : toLane { l with stale := m, came := now } = { toLane l with stale := read toName toMark m, came := now.val } := rfl
      rw [this, hm, ← toLane_stale, erase_of_none look_eq]
    simp [look_eq, this]
  | some x =>
    obtain ⟨a, b, g⟩ := x
    rw [hf] at look_eq
    have hb : 1 ≤ b.val := hw _ (mem_of_look look_eq)
    simp only [look_eq, Option.map_some, uncurry_apply_pair, lift, bind_tc_ok]
    refine spec_bind (Pₘ := fun r => r.val = if total.val = 0 then b.val - 1 else b.val) ?_ fun words hwords => ?_
    · by_cases z : total = 0#usize
      · rw [if_pos z, if_pos (by simp [z])]
        step as ⟨i, hi⟩
        exact hi
      · rw [if_neg z, if_neg (fun c => z (by scalar_tac))]
        simp
    refine spec_bind (lane_renew w { l with stale := m, came := now } g now h hn) fun y hy => ?_
    have hy : toLane y = { (toLane l).renew g.val now.val with
        came := now.val, stale := erase (toLane l).stale (toName n) } := by
      rw [hy]; simp only [Lane.renew, toLane, hm]
    have ry : Rises (toLane y).streams := by rw [hy]; exact h.map _
    have hc := contains_eq (g := toStream) (m := y.streams) core.core.clone.CloneGlobal nameOrd reads_name ry n
    have same : (look (read toName toStream y.streams) (toName n)).isSome = (look (toLane l).streams (toName n)).isSome := by
      rw [← toLane_streams, hy]
      show (look ((toLane l).renew g.val now.val).streams _).isSome = _
      rw [Lane.renew_look]; simp
    refine spec_bind (Pₘ := fun r => r.1 = y ∧ r.2 = if total.val = 0 then decide (words.val = 0) else
      decide (0 < a.val ∧ a.val - len.val = 0 ∧ look (toLane l).streams (toName n) = none)) ?_ ?_
    · by_cases z : total = 0#usize
      · have : (words = 0#u32) ↔ words.val = 0 := ⟨fun c => by simp [c], fun c => by scalar_tac⟩
        simp [z, this]
      have z' : total.val ≠ 0 := fun c => z (by scalar_tac)
      rw [if_neg z, if_neg z']
      by_cases q : a > 0#usize
      swap
      · have q' : ¬ 0 < a.val := q
        simp [q, q']
      have q' : 0 < a.val := q
      by_cases u : core.num.Usize.saturating_sub a len = 0#usize
      · have u' : a.val - len.val = 0 := by rw [← usize_sat_sub, u]; rfl
        simp only [if_pos q, if_pos u, hc, same, bind_tc_ok, spec_ok]
        cases look (toLane l).streams (toName n) <;> simp [q', u']
      · have u' : a.val - len.val ≠ 0 := fun c => u (by rw [← usize_sat_sub] at c; scalar_tac)
        simp [q, u, u']
    rintro ⟨y', gone⟩ ⟨ey, hg⟩
    obtain rfl : y = y' := ey.symm
    dsimp only at hg
    simp only [uncurry_apply_pair, toMark, ← hwords]
    have hg' : (if total.val = 0 then decide (words.val = 0) else
      decide (0 < a.val ∧ a.val - len.val = 0 ∧ look (toLane l).streams (toName n) = none)) = gone := hg.symm
    rw [hg']
    cases gone with
    | true => simp only [if_true, spec_ok, hy]
    | false =>
      have hr : Rises (toLane y).stale := by rw [hy]; exact h'.erase _
      obtain ⟨old, m', e', h1⟩ := insert_eq (g := toMark) (m := y.stale) core.core.clone.CloneGlobal reads_name hr n
        (core.num.Usize.saturating_sub a len, words, g)
      simp only [Bool.false_eq_true, if_false, e', bind_tc_ok, uncurry_apply_pair, spec_ok]
      have : toLane { y with stale := m' } = { toLane y with stale := read toName toMark m' } := rfl
      rw [this, h1, ← toLane_stale, hy, put_erase]
      simp only [toMark, usize_sat_sub]

theorem take_keeps_since (s : Stream) (how : Bool × Bool) (total place : ℕ) (bytes : Common.Bytes) :
    (s.take how total place bytes).1.since = s.since := by
  have := congrArg (·.1.since) (Stream.take_at s how total place bytes s.since)
  simpa [Stream.at] using this

theorem lane_take (w : Words64) (hB : B < 2 ^ 32) (l : streams.Lane) (now : U64) (window : Usize) (n : RName) (marked : Bool)
    (total place : Usize) (b : Slice U8) (h : (toLane l).Good B now.val) (hn : l.streams.items.length < 2 ^ 62)
    (hw : window.val ≤ 255 * chunk) (ht : now.val ≤ 2 ^ 40) (hb : b.val.length ≤ chunk) :
    streams.Lane.take l (now, window) (n, marked) total place b ⦃ r =>
      let x := (toLane l).take now.val window.val (toName n) marked total.val place.val (Rust.bytes b.val)
      toLane r.2 = x.1 ∧ Says r.1.1 x.2.1 ∧ toWhole r.1.2 = x.2.2 ⦄ := by
  obtain ⟨t1, t2, t3⟩ : l.heard.val ≤ now.val ∧ 4 ≤ l.wait.val ∧ l.wait.val ≤ 256 := h.times
  unfold streams.Lane.take
  simp only [uncurry_apply_pair]
  step as ⟨took, htook⟩
  obtain ⟨⟨freed, x⟩, e, hx⟩ := spec_imp_exists (lane_note w l now n total (Slice.len b) h.streams.1 hn h.stale.1 h.stale.2)
  dsimp only at hx
  have hlenb : (Slice.len b).val = (Rust.bytes b.val).length := by simp
  rw [hlenb] at hx
  obtain ⟨g1, g2, g3, -⟩ := Lane.note_good h (toName n) total.val (Rust.bytes b.val).length
  rw [← hx] at g1 g2 g3
  dsimp only at g1 g2 g3
  have xlen : x.streams.items.length < 2 ^ 62 := by
    have := congrArg List.length g2
    simp only [List.length_map, toLane_streams, length_read] at this; omega
  have xwait : x.wait.val = l.wait.val := g3
  simp only [e, bind_tc_ok, uncurry_apply_pair, Lane.take, ← hx]
  obtain ⟨ch, ec, hch⟩ := chunk_eq
  have filled (y : streams.Lane) (again : Usize) (whole : Option (alloc.vec.Vec U8)) (hy : (toLane y).Good B now.val)
      (hl : y.streams.items.length < 2 ^ 62) (ha : again.val < 2 ^ 40) :
      (do let (v, z) ← streams.Lane.fill y now window again; ok ((v, whole), z)) ⦃ r =>
        toLane r.2 = ((toLane y).fill now.val window.val again.val).1 ∧
        Says r.1.1 ((toLane y).fill now.val window.val again.val).2 ∧ r.1.2 = whole ⦄ := by
    obtain ⟨⟨v, z⟩, e, h1, h2⟩ := spec_imp_exists (lane_fill w hB y now window again hy hl hw ha)
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨h1, h2, trivial⟩
  have small : ch.val < 2 ^ 40 := by rw [hch]; simp [chunk]
  by_cases z : total = 0#usize
  · have z' : total.val = 0 := by simp [z]
    rw [if_pos z]
    simp only [z', if_true]
    cases freed with
    | true =>
      simp only [if_true, ec, bind_tc_ok]
      refine spec_mono (filled x ch none g1 xlen small) fun r ⟨h1, h2, h3⟩ => ?_
      rw [hch] at h1 h2
      exact ⟨h1, h2, by rw [h3]; rfl⟩
    | false => simp [Says.nil, toWhole]
  have z' : total.val ≠ 0 := fun c => z (by scalar_tac)
  rw [if_neg z]
  simp only [z', if_false]
  obtain ⟨m, e1, hm⟩ := remove_eq (g := toStream) (m := x.streams) core.core.clone.CloneGlobal nameOrd reads_name g1.streams.1 n
  have look_eq : look (toLane x).streams (toName n) = (found toName x.streams n).map toStream := look_read n
  have hr : Rises (read toName toStream m) := hm ▸ g1.streams.1.erase _
  simp only [e1, bind_tc_ok, uncurry_apply_pair]
  have lane_eq (m' : BTreeMap RName streams.Stream Global) (t u : U64) : toLane { x with streams := m', heard := t, wait := u } =
      { toLane x with streams := read toName toStream m', heard := t.val, wait := u.val } := rfl
  cases hf : found toName x.streams n with
  | none =>
    rw [hf] at look_eq
    have same : toLane { x with streams := m } = toLane x := by
      have := lane_eq m x.heard x.wait
      rw [hm, ← toLane_streams, erase_of_none look_eq] at this
      exact this
    have hl : m.items.length < 2 ^ 62 := by
      have := congrArg (fun y : Lane => y.streams.length) same
      simp only [toLane_streams, length_read] at this; omega
    simp only [look_eq, Option.map_none, ec, bind_tc_ok]
    refine spec_mono (filled { x with streams := m } ch none (same ▸ g1) hl small) fun r ⟨h1, h2, h3⟩ => ?_
    rw [hch, same] at h1 h2
    exact ⟨h1, h2, by rw [h3]; rfl⟩
  | some s =>
    rw [hf] at look_eq
    simp only [look_eq, Option.map_some]
    have hs : (toStream s).Good B := g1.streams.2 _ (mem_of_look look_eq)
    have back : (do let (_, bm1) ← BTreeMap.insert core.core.clone.CloneGlobal nameOrd m n s
                    ok ((alloc.vec.Vec.new streams.Message, (none : Option (alloc.vec.Vec U8))), ({ x with streams := bm1 } : streams.Lane))) ⦃ r =>
        toLane r.2 = toLane x ∧ Says r.1.1 [] ∧ toWhole r.1.2 = none ⦄ := by
      obtain ⟨old, m', e', h1⟩ := insert_eq core.core.clone.CloneGlobal reads_name hr n s
      simp only [e', bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨?_, Says.nil, rfl⟩
      have := lane_eq m' x.heard x.wait
      rw [h1, hm, put_erase, ← toLane_streams, put_same g1.streams.1 look_eq] at this
      exact this
    by_cases hd : s.done = true
    · rw [if_pos hd, if_pos (.inl (show (toStream s).done = true from hd))]
      exact back
    rw [if_neg hd]
    by_cases hp : place ≥ s.asked
    · rw [if_pos hp, if_pos (.inr (show (toStream s).asked ≤ place.val by simp only [toStream]; scalar_tac))]
      exact back
    have hp' : place.val < s.asked.val := by scalar_tac
    rw [if_neg hp, if_neg (show ¬ ((toStream s).done = true ∨ (toStream s).asked ≤ place.val) from by
      rintro (c | c)
      · exact hd c
      · exact absurd hp' (not_lt.2 c))]
    obtain ⟨first, last, es⟩ : ∃ a b, s.sent = (a, b) := ⟨_, _, rfl⟩
    have hfirst : (toStream s).sent.1 = first.val := by simp [toStream, es]
    have ml : m.items.length < 2 ^ 62 := by
      have := congrArg List.length hm
      have h2 : (erase (read toName toStream x.streams) (toName n)).length ≤ _ := List.length_filter_le ..
      simp only [length_read] at this h2; omega
    simp only [es, uncurry_apply_pair, hfirst]
    refine spec_bind (lane_renew w { x with streams := m } first now hr ml) fun y hy => ?_
    have ylen := renew_length hy
    have gy := (Lane.renew_good g1 first.val).1
    have hy : toLane y = { (toLane x).renew first.val now.val with
        streams := erase ((toLane x).renew first.val now.val).streams (toName n) } := by
      rw [hy]; simp only [Lane.renew, toLane, hm, erase, List.filter_map, Function.comp_def]
    refine spec_bind (stream_renew s first now) fun s1 hs1 => ?_
    have g1' : (toStream s1).Good B := hs1 ▸ hs.renew _ _
    have keep : (toStream s1).held = (toStream s).held ∧ (toStream s1).done = (toStream s).done ∧
        (toStream s1).asked = (toStream s).asked := by rw [hs1, Stream.renew]; split <;> exact ⟨rfl, rfl, rfl⟩
    have ywait : y.wait.val = (toLane x).wait := congrArg Lane.wait hy
    refine spec_bind (Pₘ := fun u => toLane u = { toLane y with wait := (if place.val = (toStream s).held.length then
      min (max (4 + 2 * (now.val - (toLane l).heard)) ((toLane x).wait * 3 / 4)) 256 else (toLane x).wait) }) ?_ fun u hu => ?_
    · have hl : (toStream s).held.length = s1.held.val.length := by rw [← keep.1]; simp [toStream]
      have xw : (toLane x).wait ≤ 256 := g1.times.2.2
      by_cases c : place = alloc.vec.Vec.len s1.held
      · rw [if_pos c, if_pos (by rw [hl, c]; simp)]
        simp only [streams.WAIT, uncurry_apply_pair]
        step as ⟨i4, h4⟩
        step as ⟨i5, h5⟩
        step as ⟨i6, h6⟩
        step as ⟨i7, h7⟩
        step as ⟨i8, h8⟩
        step as ⟨i9, h9⟩
        have : toLane { y with wait := i9 } = { toLane y with wait := i9.val } := rfl
        rw [this, h9, h8, h5, h4, h7, h6, htook, ywait]
        rfl
      · rw [if_neg c, if_neg (fun d => c (by rw [hl] at d; scalar_tac)), ← ywait]
        simp only [spec_ok]; rfl
    have ustale : (toLane u).stale = (toLane x).stale := by rw [hu, hy]; rfl
    have ustreams : (toLane u).streams = erase ((toLane x).renew first.val now.val).streams (toName n) := by rw [hu, hy]
    have eo := contains_eq (g := toMark) (m := u.stale) core.core.clone.CloneGlobal nameOrd reads_name
      (show Rises (toLane u).stale from ustale ▸ g1.stale.1) n
    rw [← toLane_stale, ustale] at eo
    have hd' : s1.done = false := keep.2.1.trans (by simpa [toStream] using hd)
    have hp1 : place.val < s1.asked.val := by have : s1.asked.val = s.asked.val := keep.2.2; omega
    obtain ⟨⟨⟨again, whole⟩, s'⟩, et, hs'⟩ := spec_imp_exists
      (stream_take w hB s1 g1' hd' (marked, (look (toLane x).stale (toName n)).isSome) total place b hp1 hb)
    dsimp only at hs'
    obtain ⟨k1, k2, -⟩ := Stream.take_good g1' hd' (marked, (look (toLane x).stale (toName n)).isSome) total.val place.val
      (Rust.bytes b.val) hp1 (by simpa using hb)
    have ksince : (toStream s').since ≤ now.val := by
      have e := congrArg (·.1.since) hs'
      have g := gy.since (toName n, toStream s1) (mem_of_look (by rw [Lane.renew_look, look_eq, hs1]; rfl))
      dsimp only at e g
      rw [e, take_keeps_since]; exact g
    rw [← hs1, ← hs']
    rw [← hs'] at k1 k2
    dsimp only at k1 k2
    obtain ⟨old, m', e', h1⟩ := insert_eq (g := toStream) (m := u.streams) core.core.clone.CloneGlobal reads_name
      (show Rises (toLane u).streams from ustreams ▸ gy.streams.1.erase _) n s'
    rw [← toLane_streams, ustreams, put_erase] at h1
    simp only [eo, et, e', bind_tc_ok, uncurry_apply_pair]
    have next : toLane { u with streams := m' } = { (toLane x).renew first.val now.val with
        streams := put ((toLane x).renew first.val now.val).streams (toName n) (toStream s')
        wait := if place.val = (toStream s).held.length then
          min (max (4 + 2 * (now.val - (toLane l).heard)) ((toLane x).wait * 3 / 4)) 256 else (toLane x).wait } := by
      have : toLane { u with streams := m' } = { toLane u with streams := read toName toStream m' } := rfl
      rw [this, h1, hu, hy]
    have good : (toLane { u with streams := m' }).Good B now.val := by
      rw [next]
      refine ⟨⟨gy.streams.1.put _ _, fun z hz => ?_⟩, gy.stale, ⟨le_rfl, ?_⟩, fun z hz => ?_, gy.came, gy.ended⟩
      · rcases mem_put.1 hz with rfl | hz
        exacts [k1, gy.streams.2 z hz.1]
      · have := g1.times
        dsimp only
        split <;> omega
      · rcases mem_put.1 hz with rfl | hz
        · exact ksince
        · exact gy.since z hz.1
    have hl : m'.items.length < 2 ^ 62 := by
      have lk : look ((toLane x).renew first.val now.val).streams (toName n) = some ((toStream s).renew first.val now.val) := by
        rw [Lane.renew_look, look_eq]; rfl
      have := congrArg List.length (keys_put gy.streams.1 lk (toStream s'))
      rw [← h1] at this
      simp only [List.length_map, Lane.renew, toLane_streams, length_read] at this; omega
    refine spec_mono (filled { u with streams := m' } again whole good hl
      (by simp only [chunk] at k2; omega)) fun r ⟨h2, h3, h4⟩ => ?_
    rw [next] at h2 h3
    exact ⟨h2, h3, by rw [h4]⟩

end Refine.ChainStreams
