import CoordinatorProg.RDef
import MoulinProg.OTests1
/-! Candidates and pairs, with their offsets. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
attribute [local irreducible] Sig.Assemble.score Sig.Assemble.w1Of in
theorem rcands_spec {p e w : Vec} {A : Mat} {wt : Nat → Nat → Int} (hp : p.size = 32768 ∧ Bnd p 256) (hk : ks.size = 64 ∧ Bnd ks 256) (he : Pf.IsE e A)
    (hw : IsWt w wt) : r_cands.Does O [] [p, ks, e, w] fun _ out => (out 0).size = 32768 ∧ Bnd (out 0) 256 ∧ Cands (out 0) A wt 32 ∧
      Bnd (out 1) 256 ∧ Best A wt (out 1) := by
  have se : e.size = 12288 := he.1
  have sw : w.size = 2048 := hw.1.1
  obtain ⟨sp, bp⟩ := hp
  obtain ⟨sk, bk⟩ := hk
  vc_start
  vc_call scores_spec O size_zeros he hw
  have hs : ∀ i, i < 8192 → Sig.Assemble.score A wt i < 4294967295 := fun i hi => by
    have := h_j_scores.2.1 i; rw [← h_j_scores.2.2 i hi]; omega
  vc_for Bnd p 256 ∧ Bnd sc (2 ^ 32) ∧ Cands p A wt t ∧ Bnd ks 256 ∧
      (∀ u, u < t → (best32 A wt)[u]? = some (rd ks (2 * u) + 256 * rd ks (2 * u + 1))) ∧
      ∀ i, i < 8192 → (rd sc i : Int) = if i ∈ ((List.range (2 ^ 13)).mergeSort (Sig.Assemble.before (Sig.Assemble.score A wt))).take t
        then 4294967295 else Sig.Assemble.score A wt i
  · exact ⟨bp, h_j_scores.2.1.mono (by decide), fun _ h => by omega, bk, fun _ h => by omega,
      fun i hi => by rw [List.take_zero, if_neg List.not_mem_nil]; exact h_j_scores.2.2 i hi⟩
  · obtain ⟨i2, i3, i5, i6, i7, i4⟩ := inv
    vc_step 2
    have kk : k < 8192 := h_j_least.1
    have nc := next_cand hi_t kk hs i4 h_j_least.2
    have bt : (best32 A wt)[t]? = some k := by rw [best32, List.getElem?_take, if_pos hi_t, nc]
    vc_step 2
    vc_call high_spec O sz_w1 he hw kk
    have b16 : Bnd w1 (2 ^ 4) := h_j_high.bnd (by decide) fun n _ => by
      have := Sig.Pack.high_range (Sig.Assemble.pk A wt k (n / 256) (n % 256))
      unfold Sig.Assemble.w1Of; omega
    vc
    have b1 : Bnd p' 256 := Pf.bnd_of_bytes h_pack Pm.pack_bytes
    rw [sz_w1, Pm.pack_congr h_j_high.2, ← Pm.w1Encode_eq] at h_pack
    refine ⟨i2.splice b1, i3.wr (by decide), fun u hu => ?_, (i6.wr (by omega)).wr (by omega), fun u hu => ?_, fun i hi => ?_⟩
    · by_cases eu : u = t
      · subst eu
        exact ⟨k, bt, by rw [slice_splice_same sz_p' (by omega), h_pack]⟩
      · rw [slice_splice_out (by omega)]; exact i5 u (by omega)
    · by_cases eu : u = t
      · subst eu
        rw [bt, rd_wr_ne (by omega), rd_wr_same (by omega), rd_wr_same (by rw [size_wr]; omega)]
        congr 1; omega
      · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact i7 u (by omega)
    · have := i4 i hi
      rw [List.take_add_one, nc, rd_wr]
      by_cases e : i = k
      · rw [if_pos (by omega), if_pos (by simp [e])]; rfl
      · rw [if_neg (by omega), this]
        simp only [Option.toList_some, List.mem_append, List.mem_singleton, e, or_false]
  · vc
    exact ⟨sz_p, inv.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1⟩
attribute [local irreducible] pickPts Sig.Assemble.score Sig.Assemble.w1Of restC selH Best in
theorem pair_spec (T : Tied O o) {d e w mu : Vec} {A : Mat} {wt : Nat → Nat → Int} {μ : Y} (hd : d.size = 512 ∧ Bnd d 256) (hk : ks.size = 64 ∧ Bnd ks 256)
    (he : Pf.IsE e A) (hw : IsWt w wt) (hm : mu.toList = bytesOf μ) : r_pair.Does O [] [d, ks, e, w, mu] fun r out => Bnd (out 0) 256 ∧
      Bnd (out 1) 256 ∧ Best A wt (out 1) ∧ match selH o (pickPts A μ wt) with
      | none => r = 0
      | some y => r = 1 ∧ (out 0).toList = encChal y.1 ++ encChal y.2 ∧ Tern y.1.coeff ∧ Tern y.2.coeff := by
  obtain ⟨hd, bd⟩ := hd
  have sk := hk.1
  have se : e.size = 12288 := he.1
  have sw : w.size = 2048 := hw.1.1
  have sm : mu.size = 64 := by rw [size_of_toList hm, E2E.PF.bytesOf_length]
  vc_start
  vc_call rcands_spec O ⟨size_zeros, Bnd.zeros (by decide)⟩ hk he hw
  obtain ⟨p1, p2, p3, p4, p5⟩ := h_r_cands
  vc_call distinct_spec O p1 p2
  have ek : ok = bit (pickPts A μ wt).Nodup := h_j_distinct.trans (bit_same (pts_nodup μ p3).symm)
  have at' := fun t ht => pts_at μ p3 (t := t) ht
  have ln := pts_len μ p3
  have g1 : ok = 1 → selH o (pickPts A μ wt) = firstPair [] (restC o (pickPts A μ wt) 0) := fun h => by
    unfold selH restC; rw [selOf, if_pos (bit_eq_one.1 (ek ▸ h))]; rfl
  have g0 : ok ≠ 1 → selH o (pickPts A μ wt) = none := fun h => by
    unfold selH; rw [selOf, if_neg fun c => h (ek.trans (bit_pos c))]
  have g2 : restC o (pickPts A μ wt) 32 = [] := by unfold restC; rw [List.drop_of_length_le (by omega)]; rfl
  clear h_j_distinct ek p3
  generalize selH o (pickPts A μ wt) = G at *
  generalize pickPts A μ wt = pts at *
  vc
  vc_for got ≤ 1 ∧ n ≤ t ∧ Bnd d 256 ∧ Bnd seen 256 ∧ (got = 0 → ok = 1 → ∃ S, n = S.length ∧ Seen seen S ∧ G = firstPair S (restC o pts t)) ∧
    (got = 1 → ∃ y, G = some y ∧ d.toList = encChal y.1 ++ encChal y.2 ∧ Tern y.1.coeff ∧ Tern y.2.coeff)
  · exact ⟨by omega, by omega, bd, Bnd.zeros (by decide), fun _ h => ⟨[], rfl, nofun, g1 h⟩, nofun⟩
  · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv
    vc_split
    · obtain ⟨S, s1, s2, s3⟩ := i5 hc.2 hc.1
      have g00 := hc.2
      vc_step 2
      have ht := sib_tern O ct.toList
      vc_call narrow.spec O _ _ _ sz_x h_ball ht
      have lq : (slice p (1024 * t) 1024).toList.length = 1024 := by rw [length_toList', size_slice (by omega)]
      have lp : (mu.toList ++ (slice p (1024 * t) 1024).toList).length ≠ 64 := by rw [List.length_append, hm, E2E.PF.bytesOf_length]; omega
      rw [Pf.stream_48, T.H _ lp, hm] at xof_ct
      rw [restC_step (at' t hi_t)] at s3
      generalize o.H (bytesOf μ ++ (slice p (1024 * t) 1024).toList) = y at xof_ct s3
      have ec : Pf.sib O ct.toList = o.E.chal y := by rw [xof_ct, T.sib, take_cut]; rfl
      rw [ec] at ht h_narrow
      have ed : x.toList = encChal (o.E.chal y) := h_narrow.toList
      have bx : Bnd x 256 := h_narrow.bnd (by decide) fun _ _ => enc_lt (by decide)
      generalize o.E.chal y = z at *
      vc_call filter_spec O ed ht
      vc_split
      · rw [if_pos (bit_eq_one.1 (h_j_filter ▸ hc)), firstPair] at s3
        vc_call mate_spec O sz_seen s2 s1 (by omega) ed ht
        obtain ⟨m1, m2⟩ := h_j_mate
        rw [m2] at s3
        vc_split
        · have lu : u < S.length := by omega
          rw [List.getElem?_eq_getElem lu] at s3
          have su : (slice seen (256 * u) 256).size = 256 := size_slice (by omega)
          vc
          refine ⟨by omega, by omega, (i3.splice i4.slice).splice bx, i4.splice bx, nofun, fun _ => ⟨_, s3, ?_, (s2 u lu).2, ht⟩⟩
          rw [toList_split (n := 256) (m := 256) (by rw [size_splice, size_splice, sz_d]), slice_splice_out (by omega),
            slice_splice_same su (by omega), slice_splice_same sz_x (by rw [size_splice]; omega), (s2 u lu).1, ed]
        · rw [List.getElem?_eq_none (by omega)] at s3
          vc!
          refine ⟨i1, by omega, i3, i4.splice bx, fun _ _ => ⟨S ++ [z], by rw [List.length_append, ← s1]; rfl, fun v hv => ?_, s3⟩, i6⟩
          by_cases ev : v < S.length
          · rw [List.getElem_append_left ev, slice_splice_out (by omega)]; exact s2 v ev
          · have e : 256 * v = 256 * n := by rw [List.length_append, List.length_singleton] at hv; omega
            rw [List.getElem_append_right (by omega), e, slice_splice_same sz_x (by omega)]
            simp only [List.getElem_singleton]
            exact ⟨ed, ht⟩
      · rw [if_neg fun a => hc (h_j_filter.trans (bit_pos a))] at s3
        vc
        exact ⟨i1, by omega, i3, i4, fun _ _ => ⟨S, s1, s2, s3⟩, i6⟩
    · vc
      exact ⟨i1, by omega, i3, i4, fun a b => absurd ⟨b, a⟩ hc, i6⟩
  · vc
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv
    refine ⟨i3, p4, p5, ?_⟩
    by_cases c : got = 1
    · obtain ⟨y, e1, e2⟩ := i6 c
      rw [e1]; exact ⟨c, e2⟩
    · have z : got = 0 := by omega
      by_cases k : ok = 1
      · obtain ⟨S, -, -, e⟩ := i5 z k
        rw [e, g2, firstPair]; exact z
      · rw [g0 k]; exact z
end Threshold.RPf
