import Refine.MoulinHelpedSealed.Layer.Statement.Inner
import Refine.MoulinHelpedSealed.Layer.Proof.Cut
import Refine.MoulinHelpedSealed.Layer.Proof.Layer
/-! # The holders go on alone -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {P : Type} {I : prepare.Program P} {p p' : prepare.Prepare P}
  {L H : List (Party G)} {ch ch' : channel.Channel}

theorem held_at {v : List Usize} (h : v.map (fun x => L[x.val]?) = H.map some) : v.length = H.length ∧ ∀ k (hk : k < v.length) (hk' : k < H.length), L[v[k].val]? = some H[k] :=
  ⟨by simpa using congrArg List.length h, fun k hk hk' => by
    have := List.getElem_of_eq h (i := k) (by simpa)
    rwa [List.getElem_map, List.getElem_map] at this⟩
theorem held_sub {v : List Usize} (h : v.map (fun x => L[x.val]?) = H.map some) : H ⊆ L := fun j hj => by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
  exact List.mem_of_getElem? ((held_at h).2 k ((held_at h).1 ▸ hk) hk)
/-- The place of the own entry among the holders' places is the place of the party among the holders. -/
theorem held_position (S : Seated R ch L [] i keys) (h : ch.group.holders.val.map (fun x => L[x.val]?) = H.map some) {r}
    (e : group.position ch.group.holders.deref ch.me = ok r) : if i ∈ H then H[r.val]? = some i else r.val = H.length := by
  have nd : L.Nodup := (List.append_nil L ▸ S.rising).imp ne_of_lt
  have me : L[ch.me.val]? = some i := by simpa using S.me
  obtain ⟨lh, at'⟩ := held_at h
  have er := of_spec (position_last _ _) e
  rw [deref_val] at er
  have lt := @lastAt_lt (nats ch.group.holders.val) ch.me.val
  rw [← er, nats_length] at lt
  have iff : ch.me.val ∈ nats ch.group.holders.val ↔ i ∈ H := by
    refine ⟨fun m => ?_, fun m => ?_⟩
    · obtain ⟨x, hx, ex⟩ := List.mem_map.1 m
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      exact Option.some.inj ((ex ▸ at' k hk (lh ▸ hk)).symm.trans me) ▸ List.getElem_mem _
    · obtain ⟨k, hk, ek⟩ := List.getElem_of_mem m
      obtain ⟨a, u⟩ := List.getElem?_eq_some_iff.1 (at' k (lh ▸ hk) hk); obtain ⟨b, v⟩ := List.getElem?_eq_some_iff.1 me
      exact List.mem_map.2 ⟨_, List.getElem_mem (lh ▸ hk), nd.getElem_inj_iff.1 (u.trans (ek.trans v.symm))⟩
  rcases lastAt_aux (nats ch.group.holders.val) ch.me.val (nats ch.group.holders.val).length (nats ch.group.holders.val).length with ⟨a, -⟩ | ⟨a, b⟩
  · have : r.val = H.length := by rw [er, ← lh, ← nats_length]; exact a
    rw [if_neg fun m => by have := lt.2 (iff.2 m); omega]; exact this
  · change lastAt _ _ < _ at a; change List.getD _ (lastAt _ _) 0 = _ at b
    rw [← er] at a b; rw [nats_length] at a
    rw [if_pos (iff.1 (lt.1 a)), List.getElem?_eq_getElem (lh ▸ a), ← at' _ a, ← me]
    congr 1; simpa [nats, a] using b
theorem narrow_of (S : Seated R ch L [] i keys) (h : ch.group.holders.val.map (fun x => L[x.val]?) = H.map some) (up : H.Pairwise (· < ·))
    (plain : ch.group.k.val = 0 → H = L) (hi : i ∈ H) (kind : ch.group.kind ≠ .Reshare) (e : ch.narrow = ok ch') :
    Seated R ch' H [] i keys ∧ ch'.group.kind ≠ .Reshare ∧ ch'.group.holders.val.map (fun x => H[x.val]?) = H.map some := by
  obtain ⟨lh, at'⟩ := held_at h
  have few : H.length ≤ 256 := (List.Nodup.subperm (up.imp ne_of_lt) (held_sub h)).length_le.trans (by simpa using S.few)
  have ks : bytes (show Octets from ch.pair_keys).val = L.flatMap fun j => List.ofFn (keys j) := by simpa using S.keys
  have lk : (show Octets from ch.pair_keys).val.length = 64 * L.length := by rw [← bytes_length, ks, flat_length]
  have pos : 0 < L.length := List.length_pos_of_mem (held_sub h hi)
  unfold channel.Channel.narrow at e
  simp only [secret_new, secret_deref, bind_tc_ok, is_empty_eq, decide_eq_false (show ¬ (show Octets from ch.pair_keys).val = [] from fun z => by rw [z, List.length_nil] at lk; omega),
    Bool.false_eq_true, if_false] at e
  replace e := of_bind e; obtain ⟨z, ez, e⟩ := e
  have hz : bytes (show Octets from z).val = H.flatMap fun j => List.ofFn (keys j) := by
    refine of_spec (P := fun z : Octets => bytes z.val = H.flatMap fun j => List.ofFn (keys j)) ?_ ez
    unfold channel.Channel.narrow_loop
    refine index_loop _ (fun k (z : Octets) => bytes z.val = (H.take k).flatMap fun j => List.ofFn (keys j)) _ 0#usize _ _ (by simp) rfl ?_ ?_
    · intro k it it' z hk w h2
      have hk' : k.val < ch.group.holders.val.length := by simpa using hk
      have lz : z.val.length ≤ 64 * 256 := by rw [← bytes_length, h2, flat_length]; simp; omega
      simp only [channel.Channel.narrow_loop.body, w, bind_tc_ok]
      step as ⟨x, hx⟩
      have ex := hx ▸ at' _ hk' (lh ▸ hk')
      refine spec_bind (pair_block (keys := ch.pair_keys) rfl lk (List.getElem?_eq_some_iff.1 ex).1) fun s ⟨s1, s2⟩ => ?_
      refine spec_bind (Code.secret_extend_spec z s (by scalar_tac)) fun z' hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hz, bytes_append, h2, s1, ks, block_flat keys _ _ ex, List.take_add_one, List.getElem?_eq_getElem (lh ▸ hk'), List.flatMap_append]; simp
    · intro it it' z w hz
      simp only [channel.Channel.narrow_loop.body, w, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hz, List.take_of_length_le (by simp [lh])]⟩
  replace e := of_bind e; obtain ⟨r, er, e⟩ := e
  replace e := of_bind e; obtain ⟨g, eg, e⟩ := e
  cases Result.ok_injective e
  have me := held_position S h er
  rw [if_pos hi] at me
  have num : ∀ j ∈ H, R.number j = G.point j := fun j hj => S.number.1 j (held_sub h hj)
  unfold group.Group.committed at eg
  split at eg
  · next k =>
    obtain rfl := plain (by scalar_tac)
    rw [group_clone] at eg; cases Result.ok_injective eg
    exact ⟨⟨S.rising, S.few, S.old, S.new, S.number, by simpa using me, by simpa using hz⟩, kind, h⟩
  · replace eg := of_bind eg; obtain ⟨o, eo, eg⟩ := eg
    replace eg := of_bind eg; obtain ⟨v, ev, eg⟩ := eg
    cases Result.ok_injective eg
    have ho : nats o.val = H.map G.point := by
      refine of_spec (P := fun o : Octets => nats o.val = H.map G.point) ?_ eo
      unfold group.Group.points group.Group.points_loop
      refine index_loop _ (fun k (r : Octets) => nats r.val = (H.take k).map G.point) _ 0#usize _ _ (by simp) (by simp [nats]) ?_ ?_
      · intro k it it' s hk u h2
        have hk' : k.val < ch.group.holders.val.length := by simpa [deref_val] using hk
        have m : s.val.length ≤ 256 := by have := congrArg List.length h2; simp at this; omega
        simp only [group.Group.points_loop.body, u, bind_tc_ok]
        step as ⟨y, hy⟩
        refine spec_bind (S.grouped.point_spec (p := y) (j := H[k.val]'(lh ▸ hk')) (by simpa [hy, deref_val] using at' _ hk' (lh ▸ hk'))) fun z hz => ?_
        step as ⟨o, ho⟩
        exact ⟨_, rfl, by rw [ho, nats_append, h2, List.take_succ_eq_append_getElem (lh ▸ hk'), List.map_append]; simp [nats, hz]⟩
      · intro it it' s u h2
        simp only [group.Group.points_loop.body, u, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by rw [h2, List.take_of_length_le (by simp [deref_val, lh])]⟩
    have lo : o.val.length = H.length := by simpa using congrArg List.length ho
    refine ⟨⟨by simpa, by simpa, ho, ⟨rfl, rfl⟩, ⟨num, nofun⟩, by simpa using me, by simpa using hz⟩, nofun, ?_⟩
    simpa using places_from (L := H) (a := 0) (by simpa [lo] using of_spec (span_spec _ _ (by simp)) ev)
theorem narrow_keeps (e : ch.narrow = ok ch') : ch'.view = ch.view ∧ ch'.session = ch.session ∧ ch'.round = ch.round := by
  unfold channel.Channel.narrow at e
  repeat (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  cases Result.ok_injective e; exact ⟨rfl, rfl, rfl⟩
end Refine.HelpedLayer
