import Refine.ChainStreams.Proof.Lane
/-! # A step in each lane -/
namespace Refine.ChainStreams
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Spec
open alloc.collections.btree.map
variable {B : ℕ}

variable {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P}

abbrev Sent (P : Type) := alloc.vec.Vec (P × streams.Message)
def heard (v : Sent P) : List (P × Option Message) := v.val.map fun x => (x.1, toMessage x.2)
def some2 (l : List (P × Message)) : List (P × Option Message) := l.map fun m => (m.1, some m.2)

/-- The state and the messages after the first i lanes have taken their step. -/
def Turned (S : Streams P) (f : P → Lane → Lane × List Message) (first : List (P × Option Message)) (i : ℕ)
    (s : streams.Streams P) (out : Sent P) : Prop :=
  toStreams s = { S with lanes := ((S.lanes.take i).map fun x => (x.1, (f (ofLex x.1).1 x.2).1)) ++ S.lanes.drop i } ∧
    heard out = first ++ some2 ((S.lanes.take i).flatMap fun x => (f (ofLex x.1).1 x.2).2.map ((ofLex x.1).1, ·))

theorem Turned.start {s : streams.Streams P} {f} {out : Sent P} : Turned (toStreams s) f (heard out) 0 s out := by
  simp [Turned, some2]
theorem Turned.end {S : Streams P} {f first s out} (h : Turned S f first S.lanes.length s out) :
    toStreams s = (S.each f).1 ∧ heard out = first ++ some2 (S.each f).2 := by
  simpa [Turned, Streams.each] using h

/-- The call F takes the step f in the lane at its key. -/
def Steps1 (S : Streams P) (f : P → Lane → Lane × List Message)
    (F : streams.Streams P → P × U8 → Result (alloc.vec.Vec streams.Message × streams.Streams P)) : Prop :=
  ∀ s key l, toStreams s = { S with lanes := (toStreams s).lanes } → Rises (toStreams s).lanes →
    (byLane key, toLane l) ∈ S.lanes → found byLane s.lanes key = some l →
    F s key ⦃ r => toStreams r.2 = { S with lanes := put (toStreams s).lanes (byLane key) (f key.1 (toLane l)).1 } ∧
      Says r.1 (f key.1 (toLane l)).2 ⦄

theorem each_turn {β : Type} (hP : Lawful c o) {S : Streams P} {f F} (hF : Steps1 S f F) (hS : Rises S.lanes)
    (keys : alloc.vec.Vec (P × U8)) (hk : keys.val.map byLane = S.lanes.map (·.1)) {first}
    (hl : first.length + (S.each f).2.length ≤ Usize.max) (k : streams.Streams P → Sent P → β)
    (i : Usize) (hi : i.val < S.lanes.length) {s out} (h : Turned S f first i.val s out) :
    (do let p ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (P × U8)) keys i
        let (m, s1) ← F s p
        let (t, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (P × U8)) keys i
        let out1 ← streams.address c out t m
        ok (k s1 out1)) ⦃ r => ∃ s' out', r = k s' out' ∧ Turned S f first (i.val + 1) s' out' ⦄ := by
  have hn : keys.val.length = S.lanes.length := by simpa using congrArg List.length hk
  obtain ⟨h1, h2⟩ := h
  have ex : S.lanes.drop i.val = S.lanes[i.val] :: S.lanes.drop (i.val + 1) := List.drop_eq_getElem_cons hi
  have tk : S.lanes.take (i.val + 1) = S.lanes.take i.val ++ [S.lanes[i.val]] := by
    rw [List.take_add_one]; simp [hi]
  generalize hx : S.lanes[i.val] = x at ex tk
  have key : byLane keys.val[i.val] = x.1 := by
    have := congrArg (·[i.val]?) hk
    simpa [hi, hn, hx] using this
  have ln : (toStreams s).lanes = ((S.lanes.take i.val).map fun x => (x.1, (f (ofLex x.1).1 x.2).1)) ++
      (x.1, x.2) :: S.lanes.drop (i.val + 1) := by rw [h1, ex]
  have ri : Rises (toStreams s).lanes := by
    have : (toStreams s).lanes.map (·.1) = S.lanes.map (·.1) := by
      rw [h1]; simp only [List.map_append, List.map_map, Function.comp_def]
      rw [← List.map_append, List.take_append_drop]
    have hS' : (S.lanes.map (·.1)).Pairwise (· < ·) := List.pairwise_map.2 hS
    exact List.pairwise_map.1 (this ▸ hS')
  have lk : look (toStreams s).lanes (byLane keys.val[i.val]) = some x.2 := by rw [key, ln]; exact look_mid (ln ▸ ri)
  obtain ⟨l, fl, el⟩ : ∃ l, found byLane s.lanes keys.val[i.val] = some l ∧ toLane l = x.2 := by
    have := (look_read (f := byLane) (g := toLane) (m := s.lanes) keys.val[i.val]).symm.trans lk
    simpa using this
  have mem : (byLane keys.val[i.val], toLane l) ∈ S.lanes := by rw [key, el, ← hx]; simp
  have peer : keys.val[i.val].1 = (ofLex x.1).1 := by rw [← key]; rfl
  step as ⟨p, hp⟩
  subst hp
  refine spec_bind (hF s _ l (by rw [h1]) ri mem fl) ?_
  rintro ⟨m, s1⟩ ⟨g1, g2⟩
  rw [peer, el] at g1 g2
  simp only [uncurry_apply_pair]
  step as ⟨t, u, ht⟩
  obtain rfl : t = (ofLex x.1).1 := by rw [← peer, ← ht]
  have whole : (S.each f).2.length = ((S.lanes.take (i.val + 1)).flatMap fun x => (f (ofLex x.1).1 x.2).2.map ((ofLex x.1).1, ·)).length +
      ((S.lanes.drop (i.val + 1)).flatMap fun x => (f (ofLex x.1).1 x.2).2.map ((ofLex x.1).1, ·)).length := by
    rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]; rfl
  have lo := congrArg List.length h2
  have lm := g2.length
  simp only [heard, some2, List.length_map, List.length_append] at lo
  rw [tk, List.flatMap_append, List.length_append, List.flatMap_singleton, List.length_map] at whole
  refine spec_bind (address_spec hP.clone out _ m (by dsimp only at lm; omega)) ?_
  intro out1 ho
  refine (spec_ok _).2 ⟨_, _, rfl, ?_, ?_⟩
  · rw [g1, key, ln, put_mid (ln ▸ ri), tk]; simp
  · have g2 : m.val.map toMessage = _ := g2
    rw [tk, List.flatMap_append, List.flatMap_singleton, some2, List.map_append, ← List.append_assoc, ← some2, ← h2, heard, ho]
    simp only [heard, List.map_append, List.map_map, Function.comp_def, List.append_cancel_left_eq]
    have := congrArg (List.map fun y => ((ofLex x.1).1, y)) g2
    simpa [Function.comp_def] using this

theorem each_length (S : Streams P) (f : P → Lane → Lane × List Message)
    (hf : ∀ x ∈ S.lanes, (f (ofLex x.1).1 x.2).2.length ≤ 2 * x.2.streams.length) : (S.each f).2.length ≤ 2 * S.entries := by
  have : (S.each f).2.length ≤ (S.lanes.map fun x => 2 * x.2.streams.length).sum := by
    simp only [Streams.each, List.length_flatMap, List.length_map]
    exact List.sum_le_sum hf
  rw [List.sum_map_mul_left] at this
  unfold Streams.entries; omega

theorem streams_le {S : Streams P} {x} (hx : x ∈ S.lanes) : x.2.streams.length ≤ S.entries := by
  have := List.single_le_sum (l := S.lanes.map (·.2.streams.length)) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hx)
  unfold Streams.entries; omega

theorem lane_keys (hP : Lawful c o) (w : Words64) (s : streams.Streams P) (h : (toStreams s).entries < 2 ^ 62) :
    streams.keys (BuiltinClone (P × U8)) s.lanes ⦃ v => v.val.map byLane = (toStreams s).lanes.map (·.1) ∧
      (alloc.vec.Vec.len v).val = (toStreams s).lanes.length ⦄ := by
  have w' : Usize.max = 2 ^ 64 - 1 := w
  have : s.lanes.items.length ≤ (toStreams s).entries := by simp [Streams.entries, toStreams]; omega
  refine spec_mono (keys_spec _ (fun _ => rfl) _ (by omega)) fun v hv => ?_
  simp [hv, toStreams, read, Function.comp_def]

end Refine.ChainStreams
