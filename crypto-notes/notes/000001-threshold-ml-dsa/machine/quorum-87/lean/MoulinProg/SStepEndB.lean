import MoulinProg.SStepEndA
/-! The store after the step that turns a batch ready, and after a message. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
namespace Step
variable {W : Num → Com} {U : Setup} {o : Ops} {P : SP} {rid : Y} {st v : Nat} {r : Res} {pub₀ sec₀ pub sec hd kt res to pub' sec' : Vec}

theorem task_short (a : Adm W U P) (hb : P.hd.kind = .batch) : (encTask P.hd P.name).length ≤ 6400 := by
  have l : (U.par P.hd).places.length ≤ 128 := sorted_le _ 128 a.sorted fun j hj => by
    simp only [Par.places, Setup.par, hb, List.mem_append, List.mem_map, reduceCtorEq, if_false] at hj
    rcases hj with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> exact x.isLt
  have w : P.hd.W.length ≤ P.hd.S.length := by unfold E2E.Head.W; split <;> simp [Nat.min_le_right]
  simp only [Par.places, Setup.par, hb, reduceCtorEq, if_false, List.length_append, List.length_map, List.length_drop] at l
  have n : ((P.name.map (1 :: bytesOf ·)).getD [0]).length ≤ 65 := by cases P.name <;> simp [length_bytesOf]
  have k : ((P.hd.kh.map (1 :: encKey ·)).getD [0]).length ≤ 6177 := by
    cases e : P.hd.kh with
    | none => simp
    | some k => simp [encKey, rhoBytes, tab, length_encQ, a.task.2.2.2.2.2.2 k e]
  simp only [encTask, hb, if_true, List.length_append, List.length_cons, List.length_nil, List.length_map, length_le] at n k ⊢
  omega

theorem ready_end (hp : Pub eng W U P pub₀ sec₀) (hl : Live U P pub₀ sec₀) (hk : Keyed U P rid pub₀ sec₀) (hu : Unready pub₀)
    (hq : Quiet U P st) (hi : P.i ∈ (U.par P.hd).S) (hz : P.phases = []) (h : Outcome W U o P rid st r v pub₀ sec₀ pub sec hd kt res to) (hv : v ≤ 1)
    {pub₁ : Vec} (tb : Tabled P.hd.K pub₁ pub') (s1 : pub'.size = pub.size) (e0 : rd pub' 0 = 4) (e1 : ∀ n, 1 ≤ n → n < 8736 → rd pub' n = rd pub n)
    (e2 : ∀ n, n < 608 → rd pub' (8736 + n) = rd hd n) (e3 : ∀ n, 9344 ≤ n → rd pub₁ n = rd pub n) :
    r.1 = .quiet ∧ r.2.2 = none ∧ State0 eng W U o r.2.1 pub' (wr sec 1568 v) := by
  obtain ⟨z1, z2⟩ := hp.size
  obtain ⟨y1, y2⟩ := h.size
  have b1 := tb.size.2
  have e4 : ∀ n, 9344 ≤ n → n < 17408 ∨ 18560 ≤ n → rd pub' n = rd pub n := fun n a b => (tb.rest n b).trans (e3 n a)
  have ho := h.hdr.out
  rw [size_px (by omega)] at ho
  have hb := hq.2.1
  have hK := K_le hp.adm.ok hb
  have old : ∀ n, n < 544 → rd pub' (8736 + n) = rd pub₀ (8736 + n) := fun n hn => (e2 n (by omega)).trans (h.same n hn)
  have bs : Bnd (wr sec 1568 v) 256 := h.bnd.2.wr (by omega)
  have es : ∀ n, n ≠ 1568 → rd (wr sec 1568 v) n = rd sec n := fun n hn => rd_wr_ne hn
  have tl := task_short hp.adm hb
  have pb : ∀ Q, Twin P Q → Pub eng W U Q pub' (wr sec 1568 v) := fun Q t => by
    refine pub_move hp t (by omega) (by rw [size_wr]; omega) b1 bs ?_ ?_ (fun n hn => ?_) fun _ => ?_
    · refine hdr_move h.hdr hp.adm.sorted (size_hd (by omega)) b1.slice (fun n _ _ _ => (rd_hd (by omega)).trans (e2 n (by omega))) ?_ ?_
        b1.slice bs.slice
      · rw [size_px (by omega), size_px (by omega), s1]
      · rw [size_sx (by rw [size_wr]; omega), size_sx (by omega), size_wr]
    · exact hp.task.1.keep (by omega) fun k _ _ => (e4 k (by omega) (by omega)).trans (h.low.1 k (by omega))
    · have := old (n - 8736) (by omega)
      rwa [show 8736 + (n - 8736) = n by omega] at this
    · refine slice_congr (by omega) fun j hj => ?_
      by_cases c : j < 8735
      · exact (e1 _ (by omega) (by omega)).trans (h.low.1 _ (by omega))
      · rw [show 1 + j = 8736 + 0 by omega]; exact old 0 (by omega)
  have hc : rd pub' 8747 = 0 := (old 11 (by omega)).trans hu.1
  have hi0 : ∀ n, n < 24 → rd pub' (18560 + n) = 0 := fun n hn =>
    (e4 _ (by omega) (by omega)).trans ((h.low.1 _ (by omega)).trans (hu.2.2 _ (by omega) (by omega)))
  have hx : ∀ a, a < 256 → rd pub₁ (108800 + a) = rd (pxOf pub) a := fun a ha => (e3 _ (by omega)).trans (rd_px (by omega) a).symm
  have hw : ∀ n, 30752 ≤ n → n < 292896 → rd pub' (108800 + n) = rd (pxOf pub) n := fun n _ _ =>
    (e4 _ (by omega) (by omega)).trans (rd_px (by omega) n).symm
  by_cases c : v = 0
  · obtain ⟨⟨a1, a2, -⟩, a3⟩ := h.stop c
    obtain ⟨a4, w, a5⟩ := a3 hq
    have hK' : P.hd.K ≤ 32 := hK
    have a6 : W4 pub' (108800 + 30752) (2048 * P.hd.K) w :=
      w4_iff.2 (wd_moved (u := 108800) (w4_iff.1 a5) (by omega) fun n h1 h2 => hw n h1 (by omega))
    refine ⟨a1, a2, .inr ?_⟩
    rw [a4]
    exact ⟨pb _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr (.inr (.inr ⟨e0, hb, ⟨hi, hq.2.2⟩, .inr ⟨rfl, (rd_wr_same (by omega)).trans c,
      readyPub_intro U (P := { P with dead := true }) ⟨hb, hK⟩ tb ⟨hc, hi0⟩
        ⟨w, a6⟩⟩⟩))⟩
  · obtain ⟨th, a1, a2⟩ := h.ready (by omega) hq
    obtain ⟨P', cs, k, rfl, al, a3, a4⟩ := id a2
    have rd' := ready_intro o U (pub := pub') (sec := wr sec 1568 v) ⟨hb, hK⟩ hz a2 tb ⟨hc, hi0⟩ (by omega) hx hw
      ⟨by rw [size_wr, size_sx (by omega)]; omega, fun n _ => (es _ (by omega)).trans (rd_sx (by omega) n).symm⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, rfl⟩ : ∃ c1 c2 c3 c4 c5 c6 c7 c8, P' = { P with
        cs := c1, th := c2, sent := c3, key := c4, st := c5, wh := c6, unused := c7, psk := c8 } := ⟨_, _, _, _, _, _, _, _, al⟩
    cases a3
    refine ⟨rfl, rfl, .inr ⟨pb _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr (.inr (.inr ⟨e0, hb, ⟨hi, hq.2.2⟩, .inl ⟨⟨⟨hl.alive.1, ?_⟩, (old 9 (by omega)).trans hl.round,
      fun x y => ?_⟩, rid, ⟨⟨hk.rid_eq.1, ?_⟩, ?_, fun j x y => ?_, fun x => ⟨?_, (hk.sk x).2⟩⟩, rd'⟩⟩))⟩⟩
    · exact (rd_wr_same (by omega)).trans (by omega)
    · exact ⟨Wd.keep (s := 8) (hl.share x y).1 (by rw [size_wr]; omega) fun k _ _ => (es k (by omega)).trans (h.low.2 k (by omega)),
        Wd.keep (s := 4) (hl.share x y).2 (by rw [size_wr]; omega) fun k _ _ => (es k (by omega)).trans (h.low.2 k (by omega))⟩
    · refine hk.rid_eq.2.keep (by omega) fun k _ b => ?_
      rw [length_bytesOf] at b
      have := old (k - 8736) (by omega)
      rwa [show 8736 + (k - 8736) = k by omega] at this
    · exact has_move a1 (by rw [length_bytesOf]; omega) fun k b => by
        rw [length_bytesOf] at b
        rw [show 9280 + k = 8736 + (544 + k) by omega]; exact e2 _ (by omega)
    · refine (pk_same (by rw [size_ks (by rw [size_wr]; omega), size_ks z2]) (fun n _ _ => ?_) j).trans (hk.pk j x y)
      rw [rd_ks (by omega), rd_ks (by omega)]; exact (es n (by omega)).trans (h.low.2 n (by omega))
    · exact (hk.sk x).1.keep (by rw [size_wr]; omega) fun k _ b => by
        rw [(hk.sk x).2] at b; exact (es k (by omega)).trans (h.low.2 k (by omega))

theorem words_same (h : Outcome W U o P rid st r v pub₀ sec₀ pub sec hd kt res to) :
    word hd 280 = word pub₀ 9016 ∧ word hd 288 = word pub₀ 9024 :=
  ⟨word_same fun k _ => (h.same _ (by omega)).trans (by rw [show 8736 + (280 + k) = 9016 + k by omega]),
   word_same fun k _ => (h.same _ (by omega)).trans (by rw [show 8736 + (288 + k) = 9024 + k by omega])⟩
/-- In state 3 the erased ranges outlast the tests. -/
theorem judged (hp : Pub eng W U P pub₀ sec₀) (h : Outcome W U o P rid 3 r v pub₀ sec₀ pub sec hd kt res to) (n : Nat)
    (hn : n < 85672 ∨ (85672 + word pub₀ 9016 ≤ n ∧ n < 85672 + word pub₀ 9024) ∨ 375672 + word pub₀ 9024 ≤ n) : rd sec n = rd sec₀ n := by
  have w := words_same h
  have z := hp.size.2
  have y := h.size.2
  have e := h.hdr.eng
  by_cases c : n < 85672
  · exact h.low.2 n c
  · have := h.spare rfl (n - 85672) (by omega) (by omega)
    rwa [rd_sx (by omega), rd_sx z, show 85672 + (n - 85672) = n by omega] at this
theorem ready_clean (hp : Pub eng W U P pub₀ sec₀) (hc : Clean pub₀ sec₀) (h0 : rd pub₀ 0 = 3)
    (h : Outcome W U o P rid 3 r v pub₀ sec₀ pub sec hd kt res to) (e0 : rd pub' 0 = 4) (e2 : ∀ n, n < 608 → rd pub' (8736 + n) = rd hd n) :
    Clean pub' (wr sec 1568 v) := by
  have w := words_same h
  refine hc.keep (.inl h0) (.inr e0) ⟨Eq.trans (word_same fun k _ => ?_) w.1, Eq.trans (word_same fun k _ => ?_) w.2⟩ fun n hn =>
    (rd_wr_ne (by omega)).trans (judged hp h n (by omega))
  · rw [show 9016 + k = 8736 + (280 + k) by omega]; exact e2 _ (by omega)
  · rw [show 9024 + k = 8736 + (288 + k) by omega]; exact e2 _ (by omega)

/-- What a run before its outputs holds beside the state of its engine. -/
def Tables (U : Setup) (P : SP) (sec : Vec) : Prop :=
  P.rk = (partners (U.par P.hd) P.i).map (fun j => (j, rkAt (ksOf sec) j)) ∧
  P.seeds = (if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then List.range (nPairs (U.par P.hd)) else []).map (seedAt (ksOf sec)) ∧
  (P.hd.kind = .keygen → Has sec 1576 P.sv ∧ P.sv.length = 64)
theorem pairs_le {R : Par} (ok : R.Ok) (h : R.kind = .batch) : nPairs R ≤ 64 := by
  have := K_le ok h
  unfold nPairs
  split
  · next c =>
    have k := ok.K_ok h
    have p := ok.P_ok c
    have : R.task.k = R.K / 4 := by
      unfold Par.task
      rw [dif_pos ⟨ok.f_pos, p.1, p.2.1, ok.S_len, by omega⟩]
    simp only [Index.Task.Kc, Index.Task.Ka, Index.Task.K, this]
    omega
  · omega
end Step
end Threshold.JPf
