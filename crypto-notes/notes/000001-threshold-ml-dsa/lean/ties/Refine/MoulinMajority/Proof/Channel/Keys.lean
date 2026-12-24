import Refine.MoulinMajority.Proof.Channel.Base
open Common MoulinMajority
/-! # Session keys and their commitments -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {g : group.Group} {role : Role} {early : Bool} {skew : ℕ} {ch : channel.Channel} {H : Here G}

theorem ChannelIs.pair_key_spec (h : ChannelIs .live early skew ch H) {j : Party G} (hj : j ∈ partyList H.l.task) (hn : j ≠ H.l.party)
    (hk : H.keys j ≠ []) {p : Usize} (e : p.val = placeOf H.l.task j) : ch.pair_key p ⦃ r => bytes r.val = H.keys j ⦄ := by
  have k := h.keys
  rw [if_pos rfl] at k
  exact spec_mono (pair_block rfl k.1 (e ▸ placeOf_lt hj)) fun r u => by rw [u.1, e, k.2 j hj hn hk]
/-- The two places of a pair, the lower first, are those of the ends of the pair. -/
theorem lower_ends {t : MoulinMajority.Task G} (s : Sound t) {i j : Party G} (hi : i ∈ partyList t) (hj : j ∈ partyList t) {p q : Usize} (ep : p.val = placeOf t i)
    (eq : q.val = placeOf t j) {β : Type} {k : Usize → Usize → Result β} {post : β → Prop}
    (h : ∀ (a c : Usize) (x y : Party G), x ∈ partyList t → y ∈ partyList t → a.val = placeOf t x → c.val = placeOf t y →
      [x, y] = (if t.number i < t.number j then [i, j] else [j, i]) → k a c ⦃ post ⦄) :
    (do let a ← channel.lower_first p q
        let low ← Array.index_usize a 0#usize
        let high ← Array.index_usize a 1#usize
        k low high) ⦃ post ⦄ := by
  step as ⟨a, ha⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  by_cases c : p.val < q.val
  · rw [if_pos c] at ha
    exact h _ _ i j hi hj (by simp [hx, ha, ep]) (by simp [hy, ha, eq]) (if_pos ((s.place_lt hi hj).1 (ep ▸ eq ▸ c))).symm
  · rw [if_neg c] at ha
    exact h _ _ j i hj hi (by simp [hx, ha, eq]) (by simp [hy, ha, ep]) (if_neg fun u => c (ep ▸ eq ▸ (s.place_lt hi hj).2 u)).symm
theorem read_length (u : MoulinMajority.Stream) (a n : ℕ) : (u.read a n).length = n := by simp [Stream.read]
theorem ChannelIs.session_key_spec (h : ChannelIs .live early skew ch H) (hn : H.l.n ≠ 0) {j : Party G} (hj : j ∈ H.l.task.partners H.l.party)
    (hk : H.keys j ≠ []) {p : Usize} (e : p.val = placeOf H.l.task j) : channel.Channel.session_key (X := X.ext) ch p ⦃ r =>
      bytes (show Array U8 64#usize from r).val = H.runKeyAt X (H.keys j) j ⦄ := by
  have m := partners_sub hj
  unfold channel.Channel.session_key
  refine lower_ends h.group.sound h.member m (h.me_eq (by simp)) e fun a c x y hx hy ea ec exy => ?_
  refine spec_bind (h.group.part_spec hx ea) fun u hu => spec_bind (h.group.part_spec hy ec) fun v hv =>
    spec_bind (h.pair_key_spec m (fun w => h.group.sound.partners_nodup.2 (w ▸ hj)) hk e) fun k ek => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (X.prf_spec k label_session_key _) fun s hs => spec_bind (hs.at.bytes 64#usize (by simp)) fun z hz => (spec_ok _).2 ?_
  rw [Here.runKeyAt, Link.ends, ← exy]
  simpa [parts, ek, hu, hv, h.session hn] using hz.1
/-- A party derives its session keys, and the channel of a replay or a follower stays as it is. -/
theorem ChannelIs.derive_live (h : ChannelIs .live early skew ch H) (hn : H.l.n ≠ 0)
    (hk : ∀ j ∈ H.l.task.partners H.l.party, H.keys j ≠ [] ∧ H.runs j = H.runKeyAt X (H.keys j) j) :
    channel.Channel.derive_session_keys (X := X.ext) ch ⦃ r => ChannelIs .live true skew r H ∧ ∃ k, r = { ch with session_keys := k } ⦄ := by
  have S := h.group.sound
  have mx := S.max; have := S.size_le; have kv := key_val; have k := h.keys; have := placeOf_lt h.member
  rw [if_pos rfl] at k
  unfold channel.Channel.derive_session_keys channel.Channel.derive_session_keys_loop
  simp only [secret_deref, secret_new, bind_tc_ok]
  step as ⟨c, hc⟩
  rw [if_neg (by rw [hc, List.isEmpty_iff, ← List.length_eq_zero_iff]; omega)]
  refine spec_bind (h.group.partners_spec h.member (h.me_eq (by simp))) fun p hp => spec_bind h.group.size_spec fun n hn' => ?_
  step as ⟨m, hm⟩
  step as ⟨v, hv, lv⟩
  refine spec_bind (write_keys hp H.runs (by rw [← hn', ← kv, ← hm]; simpa using lv) _ ?_ ?_) fun k ⟨k1, k2⟩ => ?_
  · intro k it it' z hk' w lz hq lt
    have ey : p.val[k.val].val = placeOf H.l.task (H.l.task.partners H.l.party)[k.val] := by
      have := congrArg (·[k.val]?) hp
      simpa only [nats_at hq, placesOf, List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some, Option.some.injEq] using this
    simp only [channel.Channel.derive_session_keys_loop.body, w, secret_deref_mut, secret_deref, bind_tc_ok]
    step as ⟨i0, hi0⟩
    obtain ⟨a1, a2⟩ := hk _ (List.getElem_mem hk')
    refine spec_bind (h.session_key_spec (X := X) hn (List.getElem_mem hk') a1 (hi0 ▸ ey)) fun y hy => ?_
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨s, back, hs1, l1, hb⟩
    refine spec_bind (Pₘ := fun s1 : Slice U8 => s1.val = (show Array U8 64#usize from y).val)
      ((spec_ok (Array.to_slice (show Array U8 64#usize from y))).2 (to_slice_val _)) fun s1 hs2 => ?_
    rw [kv] at hi1 hi4
    have l3 : s1.val.length = 64 := by rw [hs2]; exact (show Array U8 64#usize from y).property
    have l4 : s.length = s1.length := by rw [l1, show s1.length = 64 from l3, hi4, hi1, hi3, hi2, hi]; omega
    step as ⟨s2, hs3⟩
    exact ⟨back s2, s1.val, rfl, l3, by rw [a2, ← hy, hs2], by rw [hb, hs3, hi1, hi]; simp [alloc.vec.Vec.setSlice!]; rfl⟩
  · intro it it' z w
    simp only [channel.Channel.derive_session_keys_loop.body, w, bind_tc_ok]; exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 ⟨⟨h.group, h.member, h.me, h.session, h.view, h.round, h.small, h.keys, h.own, fun _ _ => ⟨k1, k2⟩, by simp,
      h.tail⟩, _, rfl⟩
theorem ChannelIs.derive_other (h : ChannelIs role early skew ch H) (hr : role ≠ .live) :
    channel.Channel.derive_session_keys (X := X.ext) ch = ok ch := by
  have k := h.keys
  rw [if_neg hr] at k
  simp [channel.Channel.derive_session_keys, alloc.vec.Vec.is_empty, k]
theorem blockAt_length {y : Bytes} {n p : ℕ} (h : y.length = 64 * n) (hp : p < n) : (blockAt 64 p y).length = 64 := by
  simp [blockAt]; omega
theorem ChannelIs.session_keys_spec (h : ChannelIs role early skew ch H) : channel.Channel.impl.session_keys ch ⦃ r =>
    bytes (show alloc.vec.Vec U8 from r).val = if role ≠ .follower ∧ early then (H.l.task.partners H.l.party).flatMap H.runs else [] ⦄ := by
  have S := h.group.sound
  have mx := S.max; have := S.size_le; have kv := key_val; have := placeOf_lt h.member
  unfold channel.Channel.impl.session_keys channel.Channel.impl.session_keys_loop
  simp only [secret_deref, secret_new, bind_tc_ok]
  by_cases c : role ≠ .follower ∧ early
  · obtain ⟨k1, k2⟩ := h.runs c.1 c.2
    refine spec_bind (h.group.partners_spec h.member (h.me_eq c.1)) fun p hp => ?_
    have n : p.val.length = (H.l.task.partners H.l.party).length := by simpa [placesOf] using congrArg List.length hp
    have pl := ((List.subperm_of_subset S.partners_nodup.1 (partners_sub (i := H.l.party))).length_le).trans S.size_le
    step as ⟨b, hb⟩
    rw [if_neg (by rw [hb, List.isEmpty_iff, ← List.length_eq_zero_iff]; omega), bind_tc_ok]
    simp only [if_pos c]
    refine index_loop _ (fun k (z : alloc.vec.Vec U8) => z.val.length = 64 * k ∧ bytes z.val = ((H.l.task.partners H.l.party).take k).flatMap H.runs)
      _ 0#usize p.len _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
    · rintro k it it' z hk w ⟨h1, h2⟩
      have hq : k.val < p.val.length := by simpa using hk
      have ey : p.val[k.val].val = placeOf H.l.task (H.l.task.partners H.l.party)[k.val] := by
        have := congrArg (·[k.val]?) hp
        simpa only [nats_at hq, placesOf, List.getElem?_map, List.getElem?_eq_getElem (n ▸ hq), Option.map_some, Option.some.injEq] using this
      have m := List.getElem_mem (n ▸ hq : k.val < (H.l.task.partners H.l.party).length)
      have lt := placeOf_lt (partners_sub m)
      simp only [channel.Channel.impl.session_keys_loop.body, w, secret_deref, bind_tc_ok]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨s, hs, ls⟩
      rw [kv] at hi1 hi4
      have l3 : s.val.length = 64 := by scalar_tac
      refine spec_bind (Code.secret_extend_spec z s (by omega)) fun z' hz => (spec_ok _).2 ⟨_, rfl, by rw [hz]; simp; omega, ?_⟩
      rw [hz, bytes_append, h2, List.take_succ_eq_append_getElem (n ▸ hq), List.flatMap_append, hs, hi1, hi4, hi3, hi, hi2, blockAt_slice, ey, k2 _ m]
      simp
    · rintro it it' z w ⟨-, h2⟩
      simp only [channel.Channel.impl.session_keys_loop.body, w, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [n])] at h2⟩
  · have e := h.erased (by tauto)
    refine spec_bind (h.group.partners_any _) fun p _ => ?_
    step as ⟨b, hb⟩
    rw [if_pos (by simp [hb, e]), bind_tc_ok]
    simp only [if_neg c]
    refine index_loop _ (fun _ (z : alloc.vec.Vec U8) => bytes z.val = []) _ 0#usize 0#usize _ le_rfl rfl (fun i _ _ _ hi => absurd hi (by simp))
      fun it it' z w hz => ?_
    simp only [channel.Channel.impl.session_keys_loop.body, w, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hz⟩
theorem ChannelIs.runs_length (h : ChannelIs role true skew ch H) (hr : role ≠ .follower) {j} (hj : j ∈ H.l.task.partners H.l.party) :
    (H.runs j).length = 64 := by
  obtain ⟨k1, k2⟩ := h.runs hr rfl
  rw [← k2 j hj]; exact blockAt_length (by simpa using k1) (placeOf_lt (partners_sub hj))
/-- The commitments of party i to the keys of a row, one for each partner. -/
def commitmentsAt (X : Tables) (t : MoulinMajority.Task G) (sid : Bytes) (i : Party G) (keys : Bytes) : Bytes :=
  (t.partners i).zipIdx.flatMap fun (j, k) => (X.gOf "key" (blockAt 64 k keys :: sid ::
    (if t.number i < t.number j then [i, j] else [j, i]).map fun e => le 2 (t.number e))).read 0 192
theorem key_commitment_spec {t : MoulinMajority.Task G} (hg : GroupIs g t) (session : Array U8 64#usize) {i j : Party G} (hi : i ∈ partyList t)
    (hj : j ∈ partyList t) {p q : Usize} (ep : p.val = placeOf t i) (eq : q.val = placeOf t j) (key : Slice U8) :
    channel.key_commitment (X := X.ext) g session p q key ⦃ r => bytes r.val = (X.gOf "key" (bytes key.val :: bytes session.val ::
      (if t.number i < t.number j then [i, j] else [j, i]).map fun e => le 2 (t.number e))).read 0 192 ⦄ := by
  unfold channel.key_commitment
  refine lower_ends hg.sound hi hj ep eq fun a c x y hx hy ea ec exy => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (hg.number_spec hx ea) fun u hu => spec_bind (hg.number_spec hy ec) fun v hv =>
    spec_bind (X.g_under_spec key label_key_hash _) fun s hs => spec_bind (hs.at.bytes 192#usize (by simp)) fun z hz => (spec_ok _).2 ?_
  rw [← exy]
  simpa [parts, hu, hv] using hz.1
theorem key_commitments_spec {t : MoulinMajority.Task G} (hg : GroupIs g t) (session : Array U8 64#usize) {i : Party G} (hi : i ∈ partyList t) {p : Usize}
    (e : p.val = placeOf t i) {keys : Slice U8} (hl : 64 * (t.partners i).length ≤ keys.val.length) :
    channel.key_commitments (X := X.ext) g session p keys ⦃ r => bytes r.val = commitmentsAt X t (bytes session.val) i (bytes keys.val) ⦄ := by
  have S := hg.sound
  have mx := S.max; have kv := key_val; have := keys.property
  unfold channel.key_commitments channel.key_commitments_loop
  refine spec_bind (hg.partners_spec hi e) fun ps hp => ?_
  have n : ps.val.length = (t.partners i).length := by simpa [placesOf] using congrArg List.length hp
  have pl := ((List.subperm_of_subset S.partners_nodup.1 (partners_sub (i := i))).length_le).trans S.size_le
  refine index_loop _ (fun k (z : alloc.vec.Vec U8) => z.val.length = 192 * k ∧ bytes z.val = ((t.partners i).zipIdx.take k).flatMap
    fun (j, k) => (X.gOf "key" (blockAt 64 k (bytes keys.val) :: bytes session.val ::
      (if t.number i < t.number j then [i, j] else [j, i]).map fun e => le 2 (t.number e))).read 0 192) _ 0#usize ps.len _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro k it it' z hk w ⟨h1, h2⟩
    have hq : k.val < ps.val.length := by simpa using hk
    have ey : ps.val[k.val].val = placeOf t (t.partners i)[k.val] := by
      have := congrArg (·[k.val]?) hp
      simpa only [nats_at hq, placesOf, List.getElem?_map, List.getElem?_eq_getElem (n ▸ hq), Option.map_some, Option.some.injEq] using this
    simp only [channel.key_commitments_loop.body, w, bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨s, hs, ls⟩
    step as ⟨q, hq'⟩
    refine spec_bind (key_commitment_spec hg session hi (partners_sub (List.getElem_mem (n ▸ hq))) e (hq' ▸ ey) s) fun a ha => ?_
    simp only [Std.lift, bind_tc_ok]
    step as ⟨z', hz⟩
    refine ⟨_, rfl, by rw [hz]; simp; omega, ?_⟩
    rw [hz, bytes_append, h2, List.take_succ_eq_append_getElem (by simpa [← n] using hq), List.flatMap_append, to_slice_val, ha, hs, hi1, hi3, hi2,
      kv, blockAt_slice]
    simp
  · rintro it it' z w ⟨-, h2⟩
    simp only [channel.key_commitments_loop.body, w, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [n])] at h2⟩
/-- On the own session keys these are the entry of round 2. -/
theorem commitments_entry (h1 : H.l.n = 1) (hl : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) (y : Message G) (s) :
    commitmentsAt X H.l.task H.l.sid H.l.party ((H.l.task.partners H.l.party).flatMap H.runs) = H.entryAt X y (.octets s) := by
  simp only [Here.entryAt, h1, one_ne_zero, if_false, if_true, commitmentsAt]
  conv_rhs => rw [← List.zipIdx_map_fst 0 (H.l.task.partners H.l.party), List.flatMap_map]
  refine List.flatMap_congr fun ⟨j, k⟩ m => ?_
  obtain ⟨hk, rfl⟩ : ∃ hk : k < _, (H.l.task.partners H.l.party)[k] = j := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m)
  have a := flat_at H.runs _ k hk
  rw [List.map_congr_left fun i hi => hl i (List.mem_of_mem_take hi), hl _ (List.getElem_mem hk)] at a
  simp only [List.map_const', List.sum_replicate, List.length_take, min_eq_left hk.le, smul_eq_mul, mul_comm k] at a
  simp only [blockAt, a]; rfl
end Refine.Moulin
