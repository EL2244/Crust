import Refine.GyreHelpedBatch.Proof.ServiceBase
/-! # One key for a pair -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Rust Classical Finset Common Common.Channels Refine.GyreHelped _root_.GyreHelped.Links
open gyre_helped.wire (Abort)
open List (ofFn)
namespace Service
variable {O : Oracles} {K : Kem} {y y' : Linking}

theorem flat_part {w : ℕ} {f : ℕ → Bytes} {p : ℕ} : ∀ {l : List ℕ}, (∀ i ∈ l, (f i).length = w) → p ∈ l →
    ∃ rest, (l.flatMap f).drop (w * l.idxOf p) = f p ++ rest
  | i :: l, h, hp => by
    by_cases e : i = p
    · subst e; exact ⟨l.flatMap f, by simp⟩
    · obtain ⟨rest, g⟩ := flat_part (fun j hj => h j (List.mem_cons_of_mem _ hj)) ((List.mem_cons.1 hp).resolve_left (Ne.symm e))
      refine ⟨rest, ?_⟩
      rw [List.idxOf_cons_ne _ e, List.flatMap_cons, Nat.succ_eq_add_one, mul_add, mul_one, add_comm, ← List.drop_drop,
        List.drop_left' (h i List.mem_cons_self), g]
theorem part_flat {w n : ℕ} {f g : ℕ → Bytes} {p : ℕ} (h : ∀ i ∈ y.peers, (f i ++ g i).length = w) (hp : p ∈ y.peers)
    (hn : (f p).length = n) : y.part (y.peers.flatMap fun i => f i ++ g i) w 0 n p = f p := by
  obtain ⟨rest, e⟩ := flat_part h hp
  rw [Linking.part, add_zero, e, List.append_assoc, List.take_left' hn]
theorem closed_length {pass e p} (h : (y.enclose O K pass e p).isSome) : ((y.enclose O K pass e p).getD ([], [])).1.length = 1568 := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  rw [hx]
  exact K.enc_length _ _ x hx
theorem opens {pass s p} (c : ∀ x, y.enclose O K pass (K.key s) p = some x → K.dec s x.1 = some x.2)
    (h : (y.enclose O K pass (K.key s) p).isSome) :
    (K.dec s ((y.enclose O K pass (K.key s) p).getD ([], [])).1).getD [] = ((y.enclose O K pass (K.key s) p).getD ([], [])).2 := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  rw [hx, Option.getD_some, c x hx, Option.getD_some]
theorem ordered_comm (ne : y'.me ≠ y.me) (run : y.run = y'.run) (l s t) : y.ordered O l y'.me s t = y'.ordered O l y.me t s := by
  unfold Linking.ordered
  rw [run, min_comm, max_comm]
  rcases lt_or_gt_of_ne ne with h | h
  · simp only [if_pos h, if_neg h.not_gt]
  · simp only [if_pos h, if_neg h.not_gt]
/-- What a linked party sent to a peer, and the keys that it holds with it. -/
theorem linked (u : Linkage O K y) {p : ℕ} (hp : p ∈ y.peers) :
    let c := y.enclose O K 0 (y.keys p) p
    let c' := y.enclose O K 1 (y.part u.m₂ 3136 0 1568 p) p
    c.isSome ∧ c'.isSome ∧ u.o₁.take 1568 = K.key y.fresh ∧ y.part (u.o₁.drop 1568) 1568 0 1568 p = (c.getD ([], [])).1 ∧
      y.part u.o₂ 1600 0 1568 p = (c'.getD ([], [])).1 ∧
      u.keys.1 p = y.ordered O "pair" p (c.getD ([], [])).2 ((K.dec y.own (y.part u.m₂ 3136 1568 1568 p)).getD []) ∧
      u.keys.2 p = y.ordered O "run" p (c'.getD ([], [])).2 ((K.dec y.fresh (y.part u.m₃ 1600 0 1568 p)).getD []) := by
  obtain ⟨o₁, o₂, m₂, m₃, y₁, y₂, keys, e₁, e₂, e₃⟩ := u
  unfold Linking.first at e₁
  simp only [] at e₁
  split_ifs at e₁ with a₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e₁)
  unfold Linking.second at e₂
  simp only [] at e₂
  split_ifs at e₂ with a₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e₂)
  unfold Linking.third at e₃
  simp only [] at e₃
  split_ifs at e₃
  obtain rfl := Except.ok.inj e₃
  refine ⟨a₁ p hp, (a₂.2 p hp).2, List.take_left' (K.key_length _), ?_, ?_, (if_pos hp).trans ?_, (if_pos hp).trans ?_⟩
  · rw [List.drop_left' (K.key_length _)]
    simpa using part_flat (g := fun _ => []) (fun i hi => by simpa using closed_length (a₁ i hi)) hp (closed_length (a₁ p hp))
  · refine part_flat (fun i hi => ?_) hp (closed_length (a₂.2 p hp).2)
    rw [List.length_append, closed_length (a₂.2 i hi).2, Linking.mac, List.length_ofFn]
  · exact congrArg (y.ordered O "pair" p · _) (if_pos hp)
  · exact congrArg (y.ordered O "run" p · _) (if_pos hp)
end Service

open Service in
theorem oneKey_holds : OneKey := by
  intro O K y y' u u' c c' h h'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := linked u h.peer.1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := linked u' h'.peer.1
  rw [h.fresh, b3] at a2 a5 a7
  rw [h'.fresh, a3] at b2 b5 b7
  rw [h.peer.2.2] at a1 a4 a6
  rw [h'.peer.2.2] at b1 b4 b6
  have ne := (mem_peers.1 h.peer.1).2
  rw [a6, b6, a7, b7, h.first, h'.first, h.second, h'.second, a4, b4, a5, b5, opens c.1 a1, opens c'.1 b1, opens c.2 a2, opens c'.2 b2]
  exact ⟨ordered_comm ne h.peer.2.1 .., ordered_comm ne h.peer.2.1 ..⟩
end Refine.GyreHelpedBatch
