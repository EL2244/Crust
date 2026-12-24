import Refine.MoulinMajorityFull.Proof.LinkKeysLoop
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem placed_loop_spec (ok : G.Ok) {t : MoulinMajority.Task G} (keys : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8)))
    (v : alloc.vec.Vec U8) (hv : v.val.map (·.val) = t.partyList.map G.point)
    (hk : ∀ j ∈ t.partyList, 64 * G.point j ≤ keys.val.val.length) (count : Usize) (hc : count.val = t.partyList.length)
    (N : ℕ) (hN : t.partyList.length ≤ N) (hNm : 64 * N ≤ Usize.max)
    (placed : secret.Secret (alloc.vec.Vec U8)) (k : Usize) (hk0 : k.val ≤ count.val) (hlen : placed.val.length = 64 * N)
    (hdone : ∀ k' < k.val, blockAt 64 k' (bytes placed.val) = blockAt 64 ((t.partyList.map G.point).getD k' 0 - 1) (bytes keys.val.val))
    (hrest : ∀ k', k.val ≤ k' → k' < N → blockAt 64 k' (bytes placed.val) = List.replicate 64 0) :
    link.placed_loop keys v placed count k ⦃ r => r.val.length = 64 * N ∧
      (∀ k' < t.partyList.length, blockAt 64 k' (bytes r.val) = blockAt 64 ((t.partyList.map G.point).getD k' 0 - 1) (bytes keys.val.val)) ∧
      (∀ k', t.partyList.length ≤ k' → k' < N → blockAt 64 k' (bytes r.val) = List.replicate 64 0) ⦄ := by
  have hpk : link.PAIR_KEY.val = 64 := by simp [link.PAIR_KEY]
  have hvl : v.val.length = t.partyList.length := by have := congrArg List.length hv; simpa using this
  have kl : keys.val.val.length ≤ Usize.max := keys.val.property
  unfold link.placed_loop
  refine loop.spec_decr_nat (fun y => count.val - y.2.val)
    (fun y => y.2.val ≤ count.val ∧ y.1.val.length = 64 * N ∧
      (∀ k' < y.2.val, blockAt 64 k' (bytes y.1.val) = blockAt 64 ((t.partyList.map G.point).getD k' 0 - 1) (bytes keys.val.val)) ∧
      (∀ k', y.2.val ≤ k' → k' < N → blockAt 64 k' (bytes y.1.val) = List.replicate 64 0))
    _ _ _ ?_ ⟨hk0, hlen, hdone, hrest⟩
  rintro ⟨pl, kk⟩ ⟨a1, a2, a3, a4⟩
  unfold link.placed_loop.body
  dsimp only at *
  split
  · rename_i lt
    have lt' : kk.val < t.partyList.length := by scalar_tac
    have hpt : (t.partyList.map G.point).getD kk.val 0 = G.point t.partyList[kk.val] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt']
    have hp1 := (ok.1 t.partyList[kk.val]).1
    have hpk' := hk _ (List.getElem_mem lt')
    step as ⟨i, hi⟩
    have hiv : i.val = G.point t.partyList[kk.val] := by
      have := congrArg (·[kk.val]?) hv
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : kk.val < v.val.length),
        List.getElem?_eq_getElem lt', Option.map_some, Option.some.injEq] at this
      rw [hi]; exact this
    simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
      secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step*
    · simp only [hpk]; scalar_tac
    · have hsv : party.val = G.point t.partyList[kk.val] := by rw [party_post]; simp [hiv]
      simp only [hpk]; scalar_tac
    have hsv : party.val = G.point t.partyList[kk.val] := by rw [party_post]; simp [hiv]
    have hkl : 64 * kk.val + 64 ≤ pl.val.length := by rw [a2]; omega
    have hs1l : s.val.length = pl.val.length - 64 * kk.val := by rw [s_post, List.length_drop, i1_post, hpk]
    have hl4 : s4.val.length = 64 := by simp [s4_post1, hpk]
    have ein : s.val.setSlice! 0 s4.val = s4.val ++ s.val.drop 64 := by
      rw [keys_setSlice_eq s.val s4.val 0 (by rw [hl4, hs1l]; omega)]
      simp [hl4]
    have wl : (s4.val ++ s.val.drop 64).length = pl.val.length - i1.val := by
      rw [List.length_append, List.length_drop, hl4, hs1l, i1_post, hpk]; omega
    have hi1' : i1.val = 64 * kk.val := by rw [i1_post, hpk]
    have hw5 : i1.val + (s4.val ++ s.val.drop 64).length ≤ pl.val.length := by rw [wl]; omega
    have hd5 : pl.val.length ≤ i1.val + (s4.val ++ s.val.drop 64).length := by rw [wl]; omega
    have ev : (index_mut_back (index_mut_back1 s5)).val = pl.val.take (64 * kk.val) ++ (s4.val ++ (pl.val.drop (64 * kk.val)).drop 64) := by
      rw [s_post2, s1_post2, s5_post, ein, keys_setSlice_eq pl.val (s4.val ++ s.val.drop 64) i1.val hw5,
        List.drop_eq_nil_of_le hd5, List.append_nil, s_post, hi1']
    have hb4 : bytes s4.val = blockAt 64 ((t.partyList.map G.point).getD kk.val 0 - 1) (bytes keys.val.val) := by
      rw [hpt, s4_post, s3_post, i3_post, i2_post, hpk, hsv]
      simp [blockAt, bytes, List.slice, List.map_take, List.map_drop]
    refine ⟨by omega, by rw [ev]; simp only [List.length_append, List.length_take, List.length_drop, hl4]; omega, ?_, ?_, by omega⟩
    · intro k' hk'
      rw [ev, keys_blockAt_set _ _ _ _ hl4 hkl]
      split_ifs with e
      · rw [e]; exact hb4
      · exact a3 k' (by omega)
    · intro k' h1 h2
      rw [ev, keys_blockAt_set _ _ _ _ hl4 hkl, if_neg (by omega)]
      exact a4 k' (by omega) h2
  · rename_i ge
    have e : kk.val = t.partyList.length := by scalar_tac
    simp only [spec_ok]
    refine ⟨a2, fun k' hk' => a3 k' (by omega), fun k' h1 h2 => a4 k' (by omega) h2⟩

omit X in
theorem placed_main {c : quorum.Quorum} {t : MoulinMajority.Task G} (f : LinkFits t) (hc : QuorumIs c t)
    (keys : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8)))
    (hk : ∀ j ∈ t.partyList, 64 * G.point j ≤ keys.val.val.length) :
    link.placed keys c ⦃ r => (bytes r.val).length = 64 * (allParties t).length ∧
      (∀ k (hk : k < t.partyList.length), blockAt 64 k (bytes r.val) = blockAt 64 (G.point t.partyList[k] - 1) (bytes keys.val.val)) ∧
      (∀ k, t.partyList.length ≤ k → k < (allParties t).length → blockAt 64 k (bytes r.val) = List.replicate 64 0) ⦄ := by
  have hN := allParties_length_le f.ok f.task
  have hbig := Code.usize_big
  have hpk : link.PAIR_KEY.val = 64 := by simp [link.PAIR_KEY]
  have ol := old_length hc
  have hAl : (allParties t).length = t.partyList.length + t.receiverList.length := by simp [allParties]
  unfold link.placed
  step with quorum_len_spec hc f.small as ⟨n, hnl⟩
  step as ⟨i1, hi1⟩
  step as ⟨v, hv⟩
  simp only [secret.Secret.new, bind_tc_ok]
  step with quorum_len_spec hc f.small as ⟨n2, hnl2⟩
  have hv' : c.old.val.map (·.val) = t.partyList.map G.point := hc.old
  have hz : ∀ k', 0 ≤ k' → k' < (allParties t).length → blockAt 64 k' (bytes v.val) = List.replicate 64 0 := by
    intro k' _ h2
    rw [hv, hi1, hpk, hnl, ← hAl]
    simp only [blockAt, bytes, List.map_replicate, List.drop_replicate, List.take_replicate]
    congr 1
    omega
  have hcount : ∀ cnt : Usize, cnt.val = t.partyList.length →
      link.placed_loop keys c.old v cnt 0#usize ⦃ r => (bytes r.val).length = 64 * (allParties t).length ∧
        (∀ k (hk : k < t.partyList.length), blockAt 64 k (bytes r.val) = blockAt 64 (G.point t.partyList[k] - 1) (bytes keys.val.val)) ∧
        (∀ k, t.partyList.length ≤ k → k < (allParties t).length → blockAt 64 k (bytes r.val) = List.replicate 64 0) ⦄ := by
    intro cnt hcnt
    have L := placed_loop_spec f.ok keys c.old hv' hk cnt hcnt (allParties t).length (by omega) (by omega) v 0#usize
      (by simp) (by simp [hv, hi1, hpk, hnl, hAl]) (by simp) hz
    refine spec_mono L ?_
    rintro r ⟨h1, h2, h3⟩
    refine ⟨by simp [bytes, h1], fun k hk => ?_, h3⟩
    rw [h2 k hk]
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  split
  · simp only [bind_tc_ok]
    apply hcount
    scalar_tac
  · step with quorum_len_spec hc f.small as ⟨n3, hnl3⟩
    apply hcount
    rename_i hh
    scalar_tac
end Refine.MoulinMajorityFull
