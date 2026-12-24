import Refine.MoulinHelped.Proof.Reshare.Steps
open Common MoulinMajority MoulinHelped
/-! # The share of a new party -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Helped.Reshare
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open moulin_helped.reshare (Reshare)
variable {G : Setup} {X : Tables} {role : Role} {p : Fixed G} {s : Reshare} {H : Here G}

theorem news_points (hG : Laid G) {t : MoulinHelped.Task G} {ρ : ℕ} (hn : t.receivers = G.members ρ) : t.receiverList.map G.point = (List.range #(G.members ρ)).map (· + 1) := by
  have inj := (hG.ok.2 ρ).1
  refine List.Perm.eq_of_pairwise' (r := (· < ·)) ?_ ?_ ?_
  · rw [List.pairwise_map, Task.receiverList, hn]
    exact (List.Pairwise.and_mem.1 (sortedLT_sort _).pairwise).imp fun ⟨a, b, c⟩ => inj (by simpa using a) (by simpa using b) c
  · exact List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => by omega)
  · refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun x => ?_
    · exact (sort_nodup _ _).map_on fun a ha b hb e => inj.injOn (hn ▸ mem_news.1 ha) (hn ▸ mem_news.1 hb) e
    · exact List.nodup_range.map (add_left_injective 1)
    · have := congrArg (x ∈ ·) (hG.dense ρ)
      simp only [mem_image, mem_Icc, eq_iff_iff] at this
      simp only [List.mem_map, mem_news, hn, this, List.mem_range]
      exact ⟨fun h => ⟨x - 1, by omega, by omega⟩, fun ⟨a, b, c⟩ => by omega⟩
theorem blocks_eq (y : Bytes) : ∀ n a, y.length = 64 * (a + n) → y.drop (64 * a) = (List.range n).flatMap fun k => blockAt 64 (a + k) y
  | 0, a, h => by simp [h]
  | n + 1, a, h => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, ← List.take_append_drop 64 (y.drop (64 * a)), List.drop_drop,
      show 64 * a + 64 = 64 * (a + 1) by ring, blocks_eq y n (a + 1) (by rw [h]; ring)]
    simp only [blockAt, Nat.add_zero, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]
/-- What a new party stores. -/
def storedAt (p : Fixed G) (H : Here G) (share : Vals) : Stored := ⟨H.l.digest, p.key.rho, p.key.t, share, fun q =>
  if h : ∃ j ∈ (G.members (G.committee H.l.party)).erase H.l.party, G.point j = q then H.keys h.choose else List.replicate 64 0⟩
theorem keys_stored (hG : Laid G) (h : Base X .live p false s H) (hn : H.l.n ≠ 0) (hi : H.l.party ∈ H.l.task.receivers) (share : Vals) :
    (bytes s.ch.pair_keys.val).drop (64 * H.l.task.partyList.length) = (List.range #(G.members p.ρ)).flatMap (fun q => (storedAt p H share).keys (q + 1)) ∧
      ∀ q, ((storedAt p H share).keys q).length = 64 := by
  have nw : H.l.task.receivers = G.members p.ρ := by rw [h.t]; rfl
  have home : G.committee H.l.party = p.ρ := by rw [nw] at hi; simpa [Setup.members] using hi
  have sized (j) (hj : j ∈ (G.members p.ρ).erase H.l.party) : (H.keys j).length = 64 :=
    h.keys rfl j (mem_partiesOf.2 (.inr (nw ▸ mem_of_mem_erase hj))) (ne_of_mem_erase hj) (.inl hn)
  refine ⟨?_, fun q => by
    simp only [storedAt, home]; split_ifs with a
    exacts [sized _ a.choose_spec.1, by simp]⟩
  have k := h.ch.keys
  rw [if_pos rfl] at k
  have pts := news_points hG nw
  have nl : H.l.task.receiverList.length = #(G.members p.ρ) := by simpa using congrArg List.length pts
  rw [blocks_eq _ #(G.members p.ρ) _ (by rw [bytes_length, k.1, partyList, List.length_append, nl])]
  refine List.flatMap_congr fun q hq => ?_
  have hq : q < H.l.task.receiverList.length := nl ▸ List.mem_range.1 hq
  have pt : G.point H.l.task.receiverList[q] = q + 1 := by simpa [List.getElem?_eq_getElem hq, nl ▸ hq] using congrArg (·[q]?) pts
  have m := List.getElem_mem hq
  have pl : placeOf H.l.task H.l.task.receiverList[q] = H.l.task.partyList.length + q := by
    simpa [placesOf, List.getElem?_eq_getElem hq, hq] using congrArg (·[q]?) h.sound.places_news
  have on : H.l.task.receiverList[q] ∈ G.members p.ρ := nw ▸ mem_news.1 m
  have same {j} (hj : j ∈ G.members p.ρ) (e : G.point j = q + 1) : j = H.l.task.receiverList[q] := point_injOn hG.ok p.ρ hj on (e.trans pt.symm)
  rw [← pl]
  simp only [storedAt, home]
  by_cases a : H.l.task.receiverList[q] = H.l.party
  · rw [dif_neg fun ⟨j, hj, e⟩ => ne_of_mem_erase hj ((same (mem_of_mem_erase hj) e).trans a), a]
    exact h.ch.own rfl (h.own rfl hi)
  · have ex : ∃ j ∈ (G.members p.ρ).erase H.l.party, G.point j = q + 1 := ⟨_, mem_erase.2 ⟨a, on⟩, pt⟩
    rw [dif_pos ex, same (mem_of_mem_erase ex.choose_spec.1) ex.choose_spec.2]
    exact k.2 _ (List.mem_append_right _ m) a fun e => by have := sized _ (mem_erase.2 ⟨a, on⟩); rw [e] at this; cases this
theorem storedAt_forgot (h : Base X role p false s (forgot H)) (hi : H.l.party ∈ H.l.task.receivers) (y : Vals) : storedAt p (forgot H) y = storedAt p H y := by
  have nw : H.l.task.receivers = G.members p.ρ := by rw [show H.l.task = _ from h.t]; rfl
  have home : G.committee H.l.party = p.ρ := by rw [nw] at hi; simpa [Setup.members] using hi
  refine congrArg (Stored.mk _ _ _ _) (funext fun q => dite_congr rfl (fun a => if_neg fun u => h.apart u ?_) fun _ => rfl)
  show _ ∈ H.l.task.receivers
  rw [nw, ← home]; exact mem_of_mem_erase a.choose_spec.1
/-- Round 9: the test has passed, and a new party gives its share. -/
theorem store_ok (hG : Laid G) (h : Base X role p false s H) (h8 : H.l.n = 8) (hi : H.l.party ∈ H.l.task.receivers) {y : Vals} {mp mq}
    (hy : role = .live → HoldsBoth (mp, mq) (5912, 2608) y) (hc : y = cut (5912, 2608) y) {β : Type} {go : _ → _ → _ → _ → Result β} {Q : β → Prop}
    (k : ∀ keys index (v : alloc.vec.Vec U8) c, let H' := H.sending {} H.l.task.receivers false false .other; let on := { s.next with «name» := s.ch.view }
      bytes v.val = sentAt X role H' {} → Waiting' X role p false { s with ch := c, next := on, test := none } H' →
      SharedIs (G := G) X on H.l.digest (moved p.key p.ρ) p.new →
      (role = .live → ShareIs X ⟨on, index, mp, mq, keys⟩ H.l.party { p.key with committee := p.ρ } p.new (storedAt p H y)) → go keys index v c ⦃ Q ⦄) :
    (do let b ← channel.Channel.is_party s.ch
        let (keys, index) ← if b then do
            let i ← committee.KEY * s.ch.group.old.len
            let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s.ch.pair_keys { start := i }
            let keys ← secret.SecretVec.extend_from_slice moulin_helped.U8.Insts.ZeroizeDefaultIsZeroes (alloc.vec.Vec.new U8) t
            let index ← group.Group.point s.ch.group s.ch.me
            ok (keys, index)
          else ok (alloc.vec.Vec.new U8, 0#u8)
        let last ← moulin_helped.tags.stored s.ch
        let (v, c) ← channel.Channel.send (X := X.ext) s.ch last
        go keys index v c) ⦃ Q ⦄ := by
  have g := h.ch.group; have ol := g.old_length; have kv := key_val; have o128 := h.sound.olds_le; have big := usize_big
  have sh : SharedIs (G := G) X { s.next with «name» := s.ch.view } H.l.digest (moved p.key p.ρ) p.new := ⟨h.ch.view (by omega), h.next⟩
  refine spec_bind h.ch.is_party fun b hb => spec_bind (Pₘ := fun r : alloc.vec.Vec U8 × U8 => role = .live →
    ShareIs X ⟨{ s.next with «name» := s.ch.view }, r.2, mp, mq, r.1⟩ H.l.party { p.key with committee := p.ρ } p.new (storedAt p H y)) ?_ fun ⟨keys, index⟩ hs => ?_
  · split
    swap
    · exact (spec_ok _).2 fun lv => absurd (hb.trans (decide_eq_true (by simp [lv]))) ‹_›
    obtain rfl : role = .live := h.live (of_decide_eq_true (hb.symm.trans ‹_›))
    obtain ⟨q1, q2⟩ := keys_stored hG h (by omega) hi y
    have K := h.ch.keys
    rw [if_pos rfl, partyList, List.length_append] at K
    step as ⟨i, ei⟩
    step as ⟨t, et⟩
    refine spec_bind (extend_any _ (fun _ => rfl) _ t (by have := t.property; simpa using this)) fun keys ek => spec_bind (g.point_party h.ch.member (h.ch.me_eq (by simp))) fun idx ex =>
      (spec_ok _).2 ?_
    refine ⟨sh, ⟨rfl, rfl⟩, by have := hi; rw [h.t] at this; simpa [Task.receivers, Setup.members] using this, ex, (hy rfl).1, (hy rfl).2, hc, Eq.trans ?_ q1, q2⟩
    show bytes keys.val = _
    rw [ek, et, show i.val = 64 * H.l.task.partyList.length by rw [ei, kv, ← ol, alloc.vec.Vec.len_val]]
    exact bytes_drop ..
  have f8 : H.l.fields = [.echo "stored" H.l.task.receiverList H.l.task.receiverList] := by rw [fields_eq h.t h.plain.2, h8]; rfl
  refine spec_bind (Tags.stored_spec (l := (H.sending {} H.l.task.receivers false false .other).l) g rfl) fun m ⟨c, e, m1, m2, m3, m4⟩ => ?_
  rw [show Tags.testersOf (H.sending {} H.l.task.receivers false false .other).l.task = H.l.task.receiverList from if_neg h.new_ne] at m4
  refine spec_bind (h.send (b := {}) (echo := H.l.task.receivers) (lists := false) plain_other (by omega) (fun f hf _ => ?_) (fun _ => sized_of_values fun f hf => ?_)
    (fun _ => back_of_quiet X rfl) ⟨by rw [FieldsAre, m1]; exact f8 ▸ .cons m4 .nil, by
      rw [m2, show (H.sending {} H.l.task.receivers false false .other).l.fields = _ from f8]
      exact .cons (fun _ _ => by rw [m3]; show _ = MoulinHelped.pack (Field.entry _ _ _) _; rw [echo_entry]; rfl) .nil⟩) fun ⟨v, c'⟩ ⟨v1, v2⟩ =>
    k keys index v c' v1 ⟨v2.base.congr v2.base.ch rfl rfl rfl, v2.flies, v2.waits, v2.back, v2.spread⟩ sh hs
  · rw [f8, List.mem_singleton] at hf; subst hf; exact ⟨by omega, fun j hj => mem_news.1 hj⟩
  · rw [show (H.sending {} H.l.task.receivers false false .other).l.fields = _ from f8, List.mem_singleton] at hf; subst hf; simp
end Refine.Helped.Reshare
