import Honest.LJob
/-! The stored shares that the code writes are held. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical
attribute [local irreducible] tab tOf marks Job.made session Job.run

theorem key_holds : KeyHolds := by
  intro O W h o J S hk
  dsimp only
  intro a b c e
  obtain ⟨y, k, K, Rp⟩ := honest_keygen O W h o J S hk a b c e
  have ok := S.2.1.1.1
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := ((setup W h).par J.C.hd).S) (by have := ok.S_len; omega)
  have F := (S.2.2.2.2 i (List.mem_append_left _ hi)).2.2.2
  have eO : ∀ j : Place, j.val < 128 → J.own j = J.old := fun j c => if_neg (by omega)
  rw [show J.entry i = .keygen by rw [Job.entry, hk], eO i (ok.S_old i hi)] at F
  simp only [taskOf] at F
  split at F
  case isFalse => cases F
  have e1 := (Prod.mk.inj (Option.some.inj F)).1
  have eS : ((setup W h).par J.C.hd).S = (toFin (List.range (W J.old).N)).map oldId := by
    show J.C.hd.W.map oldId = _
    rw [JPf.W_eq (by rw [hk]; decide), ← e1]
  have ef : ((setup W h).par J.C.hd).f = (W J.old).f := by
    show ((setup W h).com J.C.hd.desc).f = _
    rw [← e1]; exact (JPf.setup_f h J.old).1
  have f4 := (h J.old).2.2.2.1
  rw [ef] at K
  generalize keyK _ _ = x at K ⊢
  refine ⟨y, k, ?_, Rp⟩
  rw [eS] at K Rp
  refine ⟨K, fun j hj => ?_⟩
  obtain ⟨-, -, -, G, g1, g2, g3⟩ := Rp j ((mem_all f4).2 hj)
  have z : J.partySlot j = (J.old.val, Fin.ofNat 128 j.val) := by rw [Job.partySlot, eO j (by omega)]
  exact ⟨G, g1, z ▸ g2, g3.trans (by rw [Job.bytesOfFile, z])⟩

theorem res_holds : ResHolds := by
  intro O W h o J y k x S hk h1 h2
  dsimp only
  intro a b c
  obtain ⟨y', K, Rp, -⟩ := honest_reshare O W h o J y k x S hk h1 h2 a b c
  have ok := S.2.1.1.1
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := ((setup W h).par J.C.hd).S) (by have := ok.S_len; omega)
  have hp : i ∈ ((setup W h).par J.C.hd).places := List.mem_append_left _ hi
  have lo := ok.S_old i hi
  have G := ((task_facts (S.2.2.2.2 i hp).2.2.2).2.2.1 ((partySlot_facts S hp).2.2.1.2 ⟨hk, lo⟩)).2.1
  rw [show J.other i = J.new from if_neg (by omega)] at G
  obtain ⟨sf, sN, -⟩ := JPf.setup_f h J.new
  have f4 := (h J.new).2.2.2.1
  have eN : ((setup W h).par J.C.hd).N = ((setup W h).com J.new).parties.map newId := by rw [← G]; exact if_pos hk
  have ef : ((setup W h).par J.C.hd).f' = (W J.new).f := by show ((setup W h).com J.C.hd.newDesc).f = _; rw [G, sf]
  have up : ∀ j : Place, j.val < 128 → (j + 128).val = 128 + j.val := fun j c => by
    show (j.val + 128) % 256 = _; omega
  have mem : ∀ j : Place, j.val < (W J.new).N → j + 128 ∈ ((setup W h).par J.C.hd).N := fun j c => by
    rw [eN]
    exact List.mem_map.2 ⟨⟨j.val, by omega⟩, List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (by rw [sN]; exact c)⟩,
      Fin.ext (up j (by omega)).symm⟩
  rw [ef] at K
  refine ⟨y', ⟨K.sub fun j hj => List.mem_map.2 ⟨j + 128, mem j ((mem_all f4).1 hj), by grind⟩, fun j hj => ?_⟩, Rp⟩
  obtain ⟨-, -, -, F, g1, g2, g3⟩ := Rp _ (mem j hj)
  have u := up j (by omega)
  have z : J.partySlot (j + 128) = (J.new.val, Fin.ofNat 128 j.val) := by
    rw [Job.partySlot, show J.own (j + 128) = J.new from if_pos (by omega)]
    exact Prod.ext rfl (Fin.ext (by show (j + 128).val % 128 = j.val % 128; omega))
  exact ⟨F, g1, z ▸ g2, g3.trans (by rw [Job.bytesOfFile, z])⟩
end Threshold.Moulin.Hon
