import MoulinProg.SStepEndD
/-! The end of a step with a sealed message. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
namespace Step
variable {W : Num → Com} {U : Setup} {o : Ops} {P : SP} {rid : Y} {s v : Nat} {r : Res} {pub₀ sec₀ pub sec hd kt res to sec' : Vec}

theorem emit_facts (P : SP) (m : Inner) (keys : List Bytes) (fo : Option File) : ∃ a b c, (emit o U P m keys).1 = .sealed a b c ∧
    (emit o U P m keys fo).1 = .sealed a b c ∧ (emit o U P m keys fo).2.2 = fo ∧ (emit o U P m keys fo).2.1 = (emit o U P m keys).2.1 ∧
    (emit o U P m keys fo).2.1.p = P.p := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩
/-- The reply of a step that sends a sealed message, on the final store. -/
theorem end_send {s₀ : Store} {P' : SP} {m : Inner} {keys : List Bytes} {fo : Option File} {fs pubR pubF secF : Vec} {file n x : Nat}
    (M : Mid W U P rid s pub₀ sec₀) (h : Outcome W U o P rid s r v pub₀ sec₀ pub sec hd kt res to) (kin : Kin P P')
    (hf : file ≤ 1 ∧ (file = 1 ↔ fo.isSome)) (mv : Moved hd sec sec' fs file)
    (hx : ∀ y, fo = some y → kt.toList = keyBytes y.key ∧ y.name = P'.th ∧ FileOk W P.p y ∧ Has (sxOf sec) (word hd 288 + 200000) (fileSec W P.p y))
    (hn : n = 8813 * file + (outOf (emit o U P' m keys).1).length) (a1 : Has pubR (x + 8813 * file) (outOf (emit o U P' m keys).1))
    (a2 : file = 1 → Has pubR x (bytesOf P'.th ++ kt.toList ++ cut hd.toList 336 13)) (h5 : rd pubF 0 ≠ 5)
    (st : State eng W U o (emit o U P' m keys fo).2.1 pubF secF) :
    Acts W (Rep eng W U o) .step s₀ (emit o U P' m keys fo) [.reveal [1], .reveal (outOf (emit o U P' m keys).1), .commit (pubF.toList, secF.toList),
      .reply (slice pubR x n).toList (slice fs 0 (31424 * file)).toList] := by
  obtain ⟨z1, z2⟩ := M.hp.size
  obtain ⟨y1, y2⟩ := h.size
  have pp : P'.p = P.p := by have k : P' = _ := kin; rw [k]
  obtain ⟨a, b, c, e1, e2, e3, -, e4⟩ := emit_facts (o := o) (U := U) P' m keys fo
  rw [e1] at hn a1 ⊢
  rw [pp] at e4
  generalize emit o U P' m keys fo = r' at e2 e3 e4 st ⊢
  clear e1
  have sh : shown .step r'.1 = [[1], outOf (.sealed a b c)] := by rw [e2]; rfl
  have eo : outOf r'.1 = outOf (.sealed a b c) := by rw [e2]
  generalize outOf (.sealed a b c) = z at hn a1 sh eo ⊢
  refine acts_of [[1], z] (by rw [sh]; exact List.prefix_rfl) ?_ (fun y c => by rw [e4]; exact (hx y (e3.symm.trans c)).2.2.1) st
    (by rw [e2]; nofun) fun pk c => absurd c (not_born h5 pk)
  rw [e3, e4, eo]
  cases fo with
  | none =>
    obtain rfl : file = 0 := by have := hf.2; simp at this; omega
    rw [Nat.mul_zero, Nat.add_zero] at a1
    rw [hn, Nat.mul_zero, Nat.zero_add, slice_zero, a1.slice]
    all_goals rfl
  | some y =>
    obtain rfl : file = 1 := hf.2.2 rfl
    obtain ⟨b1, b2, b3, b4⟩ := hx y rfl
    have l := (fileSec_bytes b3).2
    have g : (Moulin.head W (Fin.ofNat _ P.p.1) ++ [P.p.2.val]).length = 13 := by simp [Moulin.head]
    have hh : cut hd.toList 336 13 = Moulin.head W (Fin.ofNat _ P.p.1) ++ [P.p.2.val] := by
      have := (has_move (b := hd) (y := 336) M.hp.head (by rw [g, h.hdr.size]; omega) fun k hk => by
        rw [g] at hk
        rw [h.same _ (by omega), show 8736 + (336 + k) = 9072 + k by omega]).2
      rwa [g] at this
    have e : bytesOf P'.th ++ kt.toList ++ cut hd.toList 336 13 = filePub W P.p y := by
      rw [hh, b1, ← b2, filePub, keyBytes]; simp only [List.append_assoc]
    have lf : (filePub W P.p y).length = 8813 := by
      rw [← e, hh, List.length_append, List.length_append, length_bytesOf, length_toList', h.key.1, g]
    have a3 := a2 rfl
    rw [e] at a3
    rw [Nat.mul_one] at hn a1
    have a5 := (has_append.2 ⟨a3, by rw [lf]; exact a1⟩).slice
    rw [List.length_append, lf, ← hn] at a5
    have b5 := b4.1
    rw [size_sx (by omega), l] at b5
    have a6 := (has_move (b := sec) (y := 285672 + word hd 288) b4 (by omega) fun k _ => by
      rw [rd_sx (by omega), show 85672 + (word hd 288 + 200000 + k) = 285672 + word hd 288 + k by omega]).slice
    rw [l] at a6
    rw [a5, mv.2.2.1 rfl, Nat.mul_one, slice_all (size_slice (by omega)), a6]
    all_goals rfl

/-- The end of a step that sends a message: pubS and secS after the message, pubF and secF after the erasure at the commit point. -/
theorem finish {s₀ : Store} {P' : SP} {m : Inner} {keys : List Bytes} {fo : Option File} {fs pubS secS pubF secF : Vec} {file n x passes : Nat}
    (M : Mid W U P rid s pub₀ sec₀) (h : Outcome W U o P rid s (emit o U P' m keys fo) 1 pub₀ sec₀ pub sec hd kt res to) (kin : Kin P P')
    (hth : Has hd 544 (bytesOf P'.th)) (hf : file ≤ 1 ∧ (file = 1 ↔ fo.isSome))
    (part : if Spec.Leaves U P then Over U (emit o U P' m keys fo).2.1 ∧ fo = none
      else if s = 3 ∨ Passes U P s then PostPart W U o (emit o U P' m keys fo).2.1 rid fo hd (pxOf pub) (sxOf sec) kt
      else RunPart U o (emit o U P' m keys fo).2.1 rid hd (ksOf sec₀) (pxOf pub) (sxOf sec) res ∧ fo = none)
    (mv : Moved hd sec sec' fs file) (sz : sec'.size = sec₀.size) (eo : x = 108800 + word hd 272) (hp : passes = bit (Passes U P s))
    (S : n = 8813 * file + (outOf (emit o U P' m keys).1).length ∧ pubS.size = pub.size ∧ secS.size = sec'.size ∧ Bnd pubS 256 ∧ Bnd secS 256 ∧
      Has pubS (108800 + word hd 272 + 8813 * file) (outOf (emit o U P' m keys).1) ∧
      (file = 1 → Has pubS (108800 + word hd 272) (bytesOf P'.th ++ kt.toList ++ cut hd.toList 336 13)) ∧
      ktOf pubS = kt ∧ rd pubS 0 = rd pub 0 ∧ (∀ n, 9344 ≤ n → n < 108800 + word hd 272 → rd pubS n = rd pub n) ∧
      rd pubS 8745 = P'.round + 1 ∧ word pubS 9040 = rd res 2 ∧ word pubS 9048 = rd res 3 ∧
      (∀ n, 1 ≤ n → n < 608 → n ≠ 9 → n < 304 ∨ 320 ≤ n → rd pubS (8736 + n) = rd hd n) ∧
      Has secS 1640 (emit o U P' m keys).2.1.sk ∧ (emit o U P' m keys).2.1.sk.length = 64 ∧
      ∀ n, n < 1640 ∨ (1704 ≤ n ∧ n < 85672 + word hd 288) ∨ 85672 + word hd 288 + (32640 + rd res 1) ≤ n → rd secS n = rd sec' n)
    (short : s = 3 → rd res 1 ≤ 225000)
    (zF : pubF.size = pub₀.size ∧ secF.size = sec₀.size)
    (k : Bnd pubF 256 ∧ Bnd secF 256 ∧ rd pubF 0 = (if passes = 1 then 3 else rd pubS 0) ∧ (∀ n, 1 ≤ n → rd pubF n = rd pubS n) ∧
      (∀ n, n < 1576 ∨ (1640 ≤ n ∧ n < 18088) ∨ (46760 ≤ n ∧ n < 85672 + word hd 280) → rd secF n = rd secS n) ∧ (passes ≠ 1 → secF = secS) ∧
      (passes = 1 → Nil secF 1576 1640 ∧ Nil secF 18088 46760 ∧ ∀ n, 85672 + word hd 280 ≤ n → rd secF n = 0)) :
    (rd to 3 = 1 → ∀ z : Vec, (∀ n, rd z n = 0) → Acts W (Rep eng W U o) .step s₀ (emit o U P' m keys fo) [.reveal [1], .reveal (outOf (emit o U P' m keys).1),
      .commit ((wr pubF 0 6).toList, z.toList), .reply (slice pubF x n).toList (slice fs 0 (31424 * file)).toList]) ∧
    (¬ rd to 3 = 1 → Acts W (Rep eng W U o) .step s₀ (emit o U P' m keys fo) [.reveal [1], .reveal (outOf (emit o U P' m keys).1),
      .commit (pubF.toList, secF.toList), .reply (slice pubF x n).toList (slice fs 0 (31424 * file)).toList]) := by
  obtain ⟨hn, s1, s2, c1, c2, a1, a2, e1, e0, e2, e3, e4, e4', e5, e6, e6', e7⟩ := S
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k
  obtain ⟨z1, z2⟩ := M.hp.size
  obtain ⟨y1, y2⟩ := h.size
  obtain ⟨y3, y4⟩ := zF
  subst eo
  have kr : P'.round = P.round := by have k : P' = _ := kin; rw [k]
  have pp : P'.p = P.p := by have k : P' = _ := kin; rw [k]
  obtain ⟨-, -, -, -, -, -, ee, ep⟩ := emit_facts (o := o) (U := U) P' m keys fo
  have hx : ∀ y, fo = some y → kt.toList = keyBytes y.key ∧ y.name = P'.th ∧ FileOk W P.p y ∧
      Has (sxOf sec) (word hd 288 + 200000) (fileSec W P.p y) := fun y e => by
    split at part
    · rw [part.2] at e; cases e
    · split at part
      · obtain ⟨cs, -, -, -, -, a⟩ := part
        have := a y e
        rw [ep, pp] at this
        exact this
      · rw [part.2] at e; cases e
  have lv := h.peers.2.2.2.2.2
  have sp : pubF.size = pubS.size := by omega
  have b1 := a1.keep sp fun k _ _ => k4 k (by omega)
  have b2 := fun c => (a2 c).keep sp fun k _ _ => k4 k (by omega)
  clear a1 a2
  refine ⟨fun hc z z0 => ?_, fun hc => ?_⟩
  · rw [if_pos (bit_eq_one.1 (lv.symm.trans hc))] at part
    have e : rd (wr pubF 0 6) 0 = 6 := rd_wr_same (by omega)
    exact end_send (pubF := wr pubF 0 6) M h kin hf mv hx hn b1 b2 (by rw [e]; decide) ⟨.inl ⟨by rw [size_wr]; omega, .inr e, part.1⟩, .ended (.inr e) z0⟩
  · rw [if_neg fun c => hc (lv.trans (bit_pos c))] at part
    have e : ∀ _ : Unit, rd pubF 0 = if Passes U P s then 3 else s := fun _ => by
      rw [k3, hp, e0, h.low.1 0 (by decide), M.h0]
      by_cases c : Passes U P s
      · rw [bit_pos c, if_pos rfl, if_pos c]
      · rw [bit_neg c, if_neg (by decide), if_neg c]
    have h5 : rd pubF 0 ≠ 5 := by
      by_cases c : Passes U P s
      · rw [e (), if_pos c]; decide
      · rw [e (), if_neg c]; have := M.hs; omega
    have he := h.hdr.eng
    have w := words_same h
    have wF : word pubF 9016 = word pub₀ 9016 ∧ word pubF 9024 = word pub₀ 9024 :=
      ⟨Eq.trans (word_same fun k _ => (k4 _ (by omega)).trans (by
          rw [show 9016 + k = 8736 + (280 + k) by omega]; exact e5 _ (by omega) (by omega) (by omega) (by omega))) w.1,
       Eq.trans (word_same fun k _ => (k4 _ (by omega)).trans (by
          rw [show 9024 + k = 8736 + (288 + k) by omega]; exact e5 _ (by omega) (by omega) (by omega) (by omega))) w.2⟩
    have up : ∀ n, n < 1640 ∨ (1704 ≤ n ∧ n < 85672 + word hd 288) ∨ (s = 3 ∧ 375672 + word hd 288 ≤ n) → rd secS n = rd sec n := fun n hn =>
      (e7 n (hn.imp_right (Or.imp_right fun x => by have := short x.1; omega))).trans (mv.2.1 n (by omega))
    have cl : Clean pubF secF := by
      have m0 := M.h0
      have a := M.hc.kem (by have := M.hs; omega)
      by_cases c : Passes U P s
      · obtain ⟨n1, n2, n3⟩ := k7 (hp.trans (bit_pos c))
        have s3 := (e ()).trans (if_pos c)
        refine ⟨fun _ => ⟨fun n x y => ?_, fun n x y => n2 n (by omega) y⟩, fun _ => ⟨n1, fun n x y => n2 n x (by omega), ?_⟩, fun d => by omega⟩
        · rw [k5 n (by omega), up n (by omega), h.low.2 n (by omega)]; exact a.1 n x y
        · rw [wF.1, wF.2, ← w.1, ← w.2]; exact ⟨fun n x _ => n3 n x, fun n x => n3 n (by omega)⟩
      · have s3 := (e ()).trans (if_neg c)
        rw [k6 (by rw [hp, bit_neg c]; decide)]
        rcases M.hs with d | d
        · refine ⟨fun _ => ⟨fun n x y => ?_, fun n x y => ?_⟩, fun _ => by omega, fun _ => by omega⟩
          · rw [up n (by omega), h.low.2 n (by omega)]; exact a.1 n x y
          · rw [up n (by omega), h.low.2 n (by omega)]; exact a.2 n x y
        · subst d
          exact M.hc.keep (.inl m0) (.inl s3) wF fun n hn => (up n (by simp only [true_and]; omega)).trans (judged M.hp h n (by omega))
    refine end_send M h kin hf mv hx hn b1 b2 h5 ⟨?_, cl⟩
    clear hn b1 b2 hx k3 cl
    refine send_end M.hp M.hl M.hk M.hu M.hs M.ht h kin hth part (by omega) (by omega) k1 k2 (e ())
      ((slice_congr sp fun j _ => k4 _ (by omega)).trans e1) (fun n a b => (k4 n (by omega)).trans (e2 n a b))
      ((k4 _ (by decide)).trans (e3.trans (by rw [kr]))) ⟨(word_same fun k _ => k4 _ (by omega)).trans e4, (word_same fun k _ => k4 _ (by omega)).trans e4'⟩
      (fun n a b c d => (k4 _ (by omega)).trans (e5 n a b c d)) ?_ (fun n hn => (k5 n (by omega)).trans ((e7 n (by omega)).trans (mv.2.1 n (by omega))))
      fun c n hn => ?_
    · rw [ee]
      exact ⟨e6.keep (by omega) fun k _ b => k5 k (by rw [e6'] at b; omega), e6'⟩
    · rw [k6 (by rw [hp, bit_neg c]; decide)]
      exact (e7 n (by omega)).trans (mv.2.1 n (by omega))
end Step
end Threshold.JPf
