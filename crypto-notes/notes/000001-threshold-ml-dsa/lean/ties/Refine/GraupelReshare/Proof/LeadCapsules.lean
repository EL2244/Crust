import Refine.GraupelReshare.Proof.LeadLists
/-! # The coordinator: the start and the first round -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Coord Relay
namespace Lead
variable {C : Setting} {st : graupel_reshare.Coordinator} {q : Request C.L}
/-- The participants with which k makes a key. -/
def peers (q : Request C.L) (k : Number) : Finset Number := {j | q.Keyed k j}
theorem mem_peers {k j : Number} : j ∈ peers q k ↔ q.Keyed k j := by simp [peers]
theorem peers_old {j : Party} : peers q (oldNo j) = news q := by
  ext k; rw [mem_peers, mem_news', Request.Keyed]
  have : ¬ 128 ≤ (oldNo j).val := by simp [oldNo]
  exact ⟨fun ⟨_, h⟩ => h.resolve_right fun c => this c.2, fun h => ⟨fun c => this (c ▸ h.1), .inl h⟩⟩
theorem peers_new {i : Party} : peers q (newNo i) = (members q).erase (newNo i) := by
  ext k; rw [mem_peers, mem_erase, mem_members, Request.Keyed]
  have : 128 ≤ (newNo i).val := by simp [newNo]
  tauto
theorem peers_sub {k j : Number} (h : q.Keyed k j) : j ∈ members q := mem_members.2 (h.2.symm.imp And.left id)
theorem keyed_symm {k j : Number} (hk : k ∈ members q) (h : q.Keyed k j) : q.Keyed j k := by
  refine ⟨h.1.symm, (mem_members.1 hk).symm.imp_right fun c => ⟨c, ?_⟩⟩
  exact (h.2.resolve_right fun d => by have := c.1; omega).1
def Greets (x : Replies) (q : Request C.L) (u : Number → Option Digest) (caps : Number → Number → Option Capsule) : Prop :=
  On (· ∈ members q) u ∧ (∀ k, On (q.Keyed k) (caps k)) ∧ From x (members q) fun k => (u k).bind fun n => said (.greeting n (caps k))

variable (h : C.Leads st q) (x : Replies)
include h
theorem card_peers {k : Number} (hk : k ∈ members q) :
    #(peers q k) = if place (members q) k < st.old.val then st.new.val else st.old.val + st.new.val - 1 := by
  have hm := card_members (q := q) (C.sizes q.new).2.2; have e := h.2.2.2.2.1; have e' := h.2.2.2.1
  rcases number_cases k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hj := old_mem.1 hk
    rw [place_old hj, if_pos (by have := place_lt hj; omega), peers_old, card_news (C.sizes q.new).2.2, e]
  · rw [place_new (new_mem.1 hk), if_neg (by omega), peers_new, card_erase_of_mem hk]; omega
theorem slot_peers {k j : Number} (hk : k ∈ members q) (hj : q.Keyed k j) :
    (if place (members q) j < st.old.val then place (members q) k - st.old.val
      else Relay.slotOf (place (members q) j) (place (members q) k)) = place (peers q j) k := by
  have e' := h.2.2.2.1; have hm := peers_sub hj
  rcases number_cases j with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha := old_mem.1 hm
    have : k ∈ news q := peers_old (j := a) ▸ mem_peers.2 (keyed_symm hk hj)
    obtain ⟨i, rfl, hi⟩ := mem_news.1 this
    rw [place_old ha, if_pos (by have := place_lt ha; omega), peers_old, place_news hi, place_new hi]; omega
  · rw [place_new (new_mem.1 hm), if_neg (by omega), ← place_new (new_mem.1 hm), peers_new, place_erase, Relay.slotOf]
    exact if_congr ((place_lt_place hm hk).trans ⟨fun c => ⟨hm, c⟩, And.right⟩) rfl rfl
theorem capsules_to_spec (st' : graupel_reshare.Coordinator) (ho : st'.old = st.old) (hk' : st'.keyed = st.keyed) (nonces : Slice U8)
    (t : Usize) (k : Number) (hk : k ∈ members q) (ht : t.val = place (members q) k) (hn : nonces.length ≤ 2 ^ 16)
    (hl : x.length = #(members q)) (sz : ∀ j ∈ members q, (at' x.val (place (members q) j)).length = 64 + 1568 * #(peers q j)) :
    graupel_reshare.Coordinator.capsules_to st' x nonces t ⦃ v => bytes v.val = bytes nonces.val ++ (peers q k).sort.flatMap fun j =>
      cutAt ((at' x.val (place (members q) j)).drop 64) 1568 (place (peers q j) k) ⦄ := by
  have := usize_big
  have h256 : ∀ S : Finset Number, #S ≤ 256 := fun S => by simpa using S.card_le_univ
  obtain ⟨l1, l2⟩ := map_sort_iff.1 h.2.2.2.2.2.2
  have row := l2 k hk
  have hp := place_lt hk
  obtain ⟨r1, r2⟩ := (map_sort_iff (S := peers q k) (g := fun n : Usize => n.val) (f := place (members q))).1 row
  rw [getElem!_pos _ _ (by omega)] at r1 r2
  unfold graupel_reshare.Coordinator.capsules_to graupel_reshare.Coordinator.capsules_to_loop
  rw [ho, hk']
  step as ⟨v₀, hv₀⟩
  step as ⟨w, hw⟩
  have hw' : w = st.keyed.val[place (members q) k] := by rw [hw]; congr 1
  let G (n : ℕ) : Bytes := ((peers q k).sort[n]?).elim [] fun j =>
    cutAt ((at' x.val (place (members q) j)).drop 64) 1568 (place (peers q j) k)
  refine spec_mono (append_loop _ G 1568 _ _ (fun n => by simp only [G]; cases _h : (peers q k).sort[n]?; simp; exact cutAt_length_le ..)
    ?_ ?_) fun v hv => ?_
  · intro i it it' v hi hn' hv
    have hi' : i.val < #(peers q k) := by rw [← r1, ← hw']; scalar_tac
    obtain ⟨j, hj, e⟩ := exists_place hi'
    have hkj := mem_peers.1 hj
    have hm := peers_sub hkj
    have := r2 j hj
    rw [e, getElem!_pos _ _ (by omega)] at this
    have hs := slot_peers h hk hkj
    have hlt : place (peers q j) k < #(peers q j) := place_lt (mem_peers.2 (keyed_symm hk hkj))
    have hj' := place_lt hm
    have := h256 (peers q j); have := h256 (peers q k)
    have hvl : v.val.length ≤ 2 ^ 16 + 1568 * 256 := by
      have := Nat.mul_le_mul_left 1568 (show i.val ≤ 256 by omega); rw [hv₀] at hv; simp only [Slice.length] at hn; omega
    simp only [graupel_reshare.Coordinator.capsules_to_loop.body, hn', bind_tc_ok, graupel_reshare.NONCE, graupel_reshare.CAPSULE]
    step as ⟨w1, hw1⟩
    obtain rfl : w1 = st.keyed.val[place (members q) k] := by rw [hw1]; congr 1
    step as ⟨f, hf⟩
    have hf' : f.val = place (members q) j := by rw [hf]; assumption
    have slot : (if f < st.old then t - st.old else graupel_reshare.slot f t : Result Usize) ⦃ s => s.val = place (peers q j) k ⦄ := by
      rw [← hs, ← hf', ← ht]
      split
      · have c : f.val < st.old.val := ‹_›
        have : st.old.val ≤ t.val := by
          rw [ht]
          rcases number_cases k with ⟨a, rfl⟩ | ⟨a, rfl⟩
          · obtain ⟨b, rfl, hb⟩ := mem_news.1 (peers_old (j := a) ▸ hj)
            rw [hf', place_new hb, h.2.2.2.1] at c; omega
          · rw [place_new (new_mem.1 hk), h.2.2.2.1]; omega
        step*
      · refine spec_mono (slot_spec f t) fun s e => by rw [e, if_neg ‹_›]
    step with slot as ⟨s, hs'⟩
    step as ⟨y, hy⟩
    have e1 : at' x.val (place (members q) j) = bytes y.val := by
      rw [at', ← hf', getElem!_pos _ _ (by scalar_tac), hy]
    have e2 := sz j hm
    rw [e1, bytes_length] at e2
    step as ⟨z, hz⟩
    step with piece_spec z 1568#usize s (by
      simp only [Slice.length, hz, List.length_drop, e2, hs', Nat.add_sub_cancel_left]; exact Nat.mul_le_mul_left _ hlt)
      (by omega) as ⟨p, hp'⟩
    have : p.val.length ≤ 1568 := by rw [hp', List.length_take]; omega
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    simp only [G, ← e, sort_place hj, Option.elim_some]
    rw [hv', bytes_append, hp', bytes_take, bytes_drop, hz, bytes_drop, e1, cutAt, hs']
  · intro it it' v hn; simp [graupel_reshare.Coordinator.capsules_to_loop.body, hn]
  · rw [hv, hv₀, vec_len_val, hw', r1, List.flatMap_def, List.flatMap_def,
      sort_eq_range _ (fun j => cutAt ((at' x.val (place (members q) j)).drop 64) 1568 (place (peers q j) k)) G fun j hj => by simp only [G, sort_place hj, Option.elim_some]]
end Lead
end Refine.GraupelReshare
