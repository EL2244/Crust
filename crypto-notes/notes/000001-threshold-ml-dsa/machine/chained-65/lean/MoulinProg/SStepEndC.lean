import MoulinProg.SStepEndB
/-! The store after a sealed message. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
namespace Step
variable {W : Num → Com} {U : Setup} {o : Ops} {P : SP} {rid : Y} {st v : Nat} {r : Res} {pub₀ sec₀ pub sec hd kt res to pub' sec' : Vec}

theorem send_end (hp : Pub eng W U P pub₀ sec₀) (hl : Live U P pub₀ sec₀) (hk : Keyed U P rid pub₀ sec₀) (hu : Unready pub₀)
    (hs : st = 2 ∨ st = 3) (ht : st = 2 → Tables U P sec₀) (h : Outcome W U o P rid st r v pub₀ sec₀ pub sec hd kt res to)
    {P' : SP} {m : Inner} {keys : List Bytes} {file : Option File} (kin : Kin P P') (hth : Has hd 544 (bytesOf P'.th))
    (part : if st = 3 ∨ Passes U P st then PostPart W U o (emit o U P' m keys file).2.1 rid file hd (pxOf pub) (sxOf sec) kt
      else RunPart U o (emit o U P' m keys file).2.1 rid hd (ksOf sec₀) (pxOf pub) (sxOf sec) res ∧ file = none)
    (s1 : pub'.size = pub.size) (s2 : sec'.size = sec.size) (b1 : Bnd pub' 256) (b2 : Bnd sec' 256) (e0 : rd pub' 0 = if Passes U P st then 3 else st)
    (e1 : ktOf pub' = kt) (e2 : ∀ n, 7168 ≤ n → n < 104704 + word hd 272 → rd pub' n = rd pub n) (e3 : rd pub' 6569 = P.round + 1)
    (e4 : word pub' 6864 = rd res 2 ∧ word pub' 6872 = rd res 3)
    (e5 : ∀ n, 1 ≤ n → n < 608 → n ≠ 9 → n < 304 ∨ 320 ≤ n → rd pub' (6560 + n) = rd hd n)
    (e6 : Has sec' 1256 (emit o U P' m keys file).2.1.sk ∧ (emit o U P' m keys file).2.1.sk.length = 48)
    (e7 : ∀ n, n < 1192 ∨ (1304 ≤ n ∧ n < 17696) ∨ (46368 ≤ n ∧ n < 75040 + word hd 280) → rd sec' n = rd sec n)
    (e8 : ¬ Passes U P st → ∀ n, (1192 ≤ n ∧ n < 1256) ∨ (17696 ≤ n ∧ n < 75040 + word hd 288) → rd sec' n = rd sec n) :
    State0 eng W U o (emit o U P' m keys file).2.1 pub' sec' := by
  obtain ⟨z1, z2⟩ := hp.size
  obtain ⟨y1, y2⟩ := h.size
  have ho := h.hdr.out
  have he := h.hdr.eng
  rw [size_px (by omega)] at ho
  rw [size_sx (by omega)] at he
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, rfl⟩ : ∃ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11, P' = { P with
      cs := c1, th := c2, sent := c3, key := c4, st := c5, unused := c6, ω := c7, t := c8, out := c9, wh := c10, psk := c11 } :=
    ⟨_, _, _, _, _, _, _, _, _, _, _, kin⟩
  generalize hQ : (emit o U _ m keys file).2.1 = Q at part e6 ⊢
  have t : Twin P Q := by subst hQ; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have q : Q.dead = P.dead ∧ Q.round = P.round + 1 ∧ Q.rid = P.rid ∧ Q.th = c2 ∧ Q.pk = P.pk ∧ Q.rk = P.rk ∧ Q.seeds = P.seeds ∧ Q.sv = P.sv := by
    subst hQ; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := q
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := id t
  clear hQ
  have old : ∀ n, 6561 ≤ n → n < 7104 → n ≠ 6569 → n < 6864 ∨ 6880 ≤ n → rd pub' n = rd pub₀ n := fun n _ _ _ _ => by
    have := (e5 (n - 6560) (by omega) (by omega) (by omega) (by omega)).trans (h.same _ (by omega))
    rwa [show 6560 + (n - 6560) = n by omega] at this
  have low : ∀ n, n < 1192 ∨ (1304 ≤ n ∧ n < 17696) ∨ (46368 ≤ n ∧ n < 75040) → rd sec' n = rd sec₀ n := fun n hn =>
    (e7 n (by omega)).trans (h.low.2 n (by omega))
  have sp : (pxOf pub').size = (pxOf pub).size := by rw [size_px (by omega), size_px (by omega), s1]
  have ss : (sxOf sec').size = (sxOf sec).size := by rw [size_sx (by omega), size_sx (by omega), s2]
  have ep : ∀ n, n < word hd 272 → rd (pxOf pub') n = rd (pxOf pub) n := fun n _ => by
    rw [rd_px (by omega), rd_px (by omega)]; exact e2 _ (by omega) (by omega)
  have ex : ∀ n, n < word hd 280 → rd (sxOf sec') n = rd (sxOf sec) n := fun n _ => by
    rw [rd_sx (by omega), rd_sx (by omega)]; exact e7 _ (by omega)
  have pb : Pub eng W U Q pub' sec' := by
    refine pub_move hp t (by omega) (by omega) b1 b2 ?_ ?_ (fun n hn => old n (by omega) (by omega) (by omega) (by omega))
      fun c => e1.trans (h.key.2.2 c)
    · exact hdr_move h.hdr hp.adm.sorted (size_hd (by omega)) b1.slice
        (fun n _ _ _ => (rd_hd (by omega)).trans (e5 n (by omega) (by omega) (by omega) (by omega))) sp ss b1.slice b2.slice
    · have tl : (encTask P.hd P.name).length < 6000 := by
        have n : ((P.name.map (1 :: bytesOf ·)).getD [0]).length ≤ 65 := by cases P.name <;> simp [length_bytesOf]
        have k : ((P.hd.kh.map (1 :: encKey ·)).getD [0]).length ≤ 4641 := by
          cases e : P.hd.kh with
          | none => simp
          | some k => simp [encKey, rhoBytes, tab, length_encQ, hp.adm.task.2.2.2.2.2.2 k e]
        have := hp.adm.task.2.2.2.2.2.1
        have t : (if P.hd.kind = .batch then [] else le 64 P.hd.w).length ≤ 64 := by split <;> simp [length_le]
        simp only [encTask, List.length_append, List.length_cons, List.length_nil, List.length_map, length_le] at n k ⊢
        omega
      exact hp.task.1.keep (by omega) fun k _ _ => (e2 k (by omega) (by omega)).trans (h.low.1 k (by omega))
  have lv : Live U Q pub' sec' := by
    refine ⟨⟨q1.trans hl.alive.1, (low _ (by omega)).trans hl.alive.2⟩, e3.trans q2.symm, ?_⟩
    rw [t1, t2, t6]
    exact fun x y => ⟨Wd.keep (s := 8) (hl.share x y).1 (by omega) fun k _ _ => low k (by omega),
      Wd.keep (s := 4) (hl.share x y).2 (by omega) fun k _ _ => low k (by omega)⟩
  have ur : Unready pub' := ⟨(old _ (by omega) (by omega) (by omega) (by omega)).trans hu.1,
    (old _ (by omega) (by omega) (by omega) (by omega)).trans hu.2.1,
    fun n _ _ => (e2 n (by omega) (by omega)).trans ((h.low.1 n (by omega)).trans (hu.2.2 n (by omega) (by omega)))⟩
  have hr : Has pub' 7040 (bytesOf rid) := hk.rid_eq.2.keep (by omega) fun k _ b => by
    rw [length_bytesOf] at b; exact old k (by omega) (by omega) (by omega) (by omega)
  have sk : (ksOf sec').size = (ksOf sec₀).size := by rw [size_ks (by omega), size_ks z2]
  have kd : Keyed U Q rid pub' sec' := by
    refine ⟨⟨q3.trans hk.rid_eq.1, hr⟩, ?_, ?_, fun _ => e6⟩
    · rw [q4]
      exact has_move hth (by rw [length_bytesOf]; omega) fun k b => by
        rw [length_bytesOf] at b
        rw [show 7104 + k = 6560 + (544 + k) by omega]; exact e5 _ (by omega) (by omega) (by omega) (by omega)
    · rw [t1, t2, q5]
      refine fun j x y => (pk_same sk (fun n _ _ => ?_) j).trans (hk.pk j x y)
      rw [rd_ks (by omega), rd_ks (by omega)]; exact low n (by omega)
  have hf := hold_facts h.hdr
  have hh : holdAt (hdOf pub') = holdAt hd ∧ holdLen (hdOf pub') = holdLen hd := by
    have a : rd (hdOf pub') 1 = rd hd 1 := (rd_hd (by omega)).trans (e5 1 (by omega) (by omega) (by omega) (by omega))
    have b : word (hdOf pub') 280 = word hd 280 := word_same fun k _ => (rd_hd (by omega)).trans (e5 _ (by omega) (by omega) (by omega) (by omega))
    unfold holdAt holdLen; rw [a, b]; exact ⟨rfl, rfl⟩
  have h8 : 8192 ≤ word hd 280 ∧ holdAt hd + holdLen hd ≤ word hd 280 := by
    by_cases c : (U.par P.hd).kind = .batch
    · have := hf.2.2 c; omega
    · have := hf.2.1 c; unfold kitAt at this; omega
  have sent : ∀ {z : Bytes}, Has (sxOf sec) 0 z → z.length ≤ 8192 → Has (sxOf sec') 0 z := fun a b => a.keep ss fun k _ _ => ex k (by omega)
  refine .inr ⟨pb, .inr ?_⟩
  by_cases c : st = 3 ∨ Passes U P st
  · rw [if_pos c] at part
    obtain ⟨cs, a1, a2, a3, a4, -⟩ := part
    refine .inr (.inl ⟨e0.trans ?_, lv, ur, rid, cs, kd, ?_, a2, a3, by rw [hh.1]; exact a4.1.keep ss fun k _ _ => ex k (by have := a4.2; omega), by rw [hh.2]; exact a4.2⟩)
    · split
      · rfl
      · next d => exact c.resolve_right d
    · rw [e1]
      exact post_move a1 (t1 ▸ hp.adm.ok) sp ss (fun n _ => ep n (by omega)) (hd := hd) (by rw [t1, t2]; exact h.hdr) fun n _ b => ex n b
  · rw [if_neg c] at part
    obtain ⟨⟨J, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, -⟩ := part
    have np : ¬ Passes U P st := fun d => c (.inr d)
    have s2' : st = 2 := hs.resolve_right fun d => c (.inl d)
    obtain ⟨u1, u2, u3⟩ := ht s2'
    have ek : ∀ n, n < 1256 ∨ 1304 ≤ n → n < 75040 → rd sec' n = rd sec₀ n := fun n _ _ => by
      by_cases d : (1192 ≤ n ∧ n < 1256) ∨ (17696 ≤ n ∧ n < 46368)
      · exact (e8 np n (by omega)).trans (h.low.2 n (by omega))
      · exact low n (by omega)
    have ek' : ∀ n, 1312 ≤ n → n < 75040 → rd (ksOf sec') n = rd (ksOf sec₀) n := fun n _ _ => by
      rw [rd_ks (by omega), rd_ks (by omega)]; exact ek n (by omega) (by omega)
    refine .inl ⟨e0.trans ((if_neg np).trans s2'), lv, ur, rid, J, kd, a1, a2,
      keys_move a4 (has_move hr (by rw [size_hd (by omega), length_bytesOf]; omega) fun k b => ?_) (size_ks (by omega)) b2.slice ek', a3, ?_, ?_, ?_, ?_,
      sent a6 a7, a7, e4.1.trans a8, e4.2.trans a9⟩
    · rw [length_bytesOf] at b
      rw [rd_hd (by omega), show 6560 + (480 + k) = 7040 + k by omega]
    · rw [t1, t2, q6, u1]
      exact List.map_congr_left fun j _ => by rw [rk_same sk (fun n _ _ => ek' n (by omega) (by omega)) j]
    · rw [t1, t2, q7, u2]
      refine List.map_congr_left fun j hj => cut_same sk.symm fun k _ => (ek' _ (by omega) ?_).symm
      split at hj
      · next d => have := pairs_le hp.adm.ok d.1; have := List.mem_range.1 hj; omega
      · cases hj
    · rw [t1, q8]
      exact fun x => ⟨(u3 x).1.keep (by omega) fun k _ b => ek k (by rw [(u3 x).2] at b; omega) (by rw [(u3 x).2] at b; omega), (u3 x).2⟩
    · exact eng.frame _ _ _ _ _ _ _ hd _ _ _ _ (by rw [t1, t2]; exact h.hdr) a5 sp ss ep fun n _ b => by
        rw [rd_sx (by omega), rd_sx (by omega)]; exact e8 np _ (by omega)
end Step
end Threshold.JPf
