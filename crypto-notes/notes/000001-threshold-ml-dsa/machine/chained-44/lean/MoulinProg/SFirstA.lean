import MoulinProg.SFirstA1
/-! rid, th and the pair keys. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
open Seal First

def cxBytes (cx : Nat ⊕ Y) : Bytes := cx.elim (fun d => 0 :: Moulin.le 64 d) (1 :: bytesOf ·)
theorem j_ids.spec {o : Ops} (T : Tied O o) (U : Setup) (t : E2E.Head) (name : Option Y) (i : Place) (nonce : Y) (hd cx tk inp : Vec) (c : Nat)
    (h : Params (U.par t) i hd) (hs : (U.par t).places.Pairwise (· < ·)) (hn : Has hd 416 (bytesOf nonce)) (hc : cx = Lang.zeros 65)
    (hk : tk.toList = encTask t name) (w : TaskOk t) (bi : Bnd inp 256) (hc' : c ≤ 256)
    (hi : inp.size = 128 * (U.par t).places.length + 1088 * c) :
    j_ids.Does O [c] [hd, cx, tk, inp] fun r out =>
      let n := (U.par t).places.length; let p := (U.par t).places.idxOf i
      let nl := tab n fun k => yAt inp.toList (64 * k); let rc := tab n fun k => yAt inp.toList (64 * n + 1088 * c + 64 * k)
      let rid := pubH o (.rid t name nl)
      r = bit (yAt inp.toList (64 * n + 1088 * c + 64 * p) =
          (o.ro (.key [] (.rcpt (.cts (tab c fun k => cut inp.toList (64 * n + 1088 * k) 1088)) []))).y ∧ yAt inp.toList (64 * p) = nonce) ∧
      (out 0).size = 608 ∧ Bnd (out 0) 256 ∧ (∀ k, k < 480 → rd (out 0) k = rd hd k) ∧ Has (out 0) 480 (bytesOf rid) ∧
      Has (out 0) 544 (bytesOf (pubH o (.first rid nl rc))) ∧ (out 1).size = 65 ∧
      (out 1).toList = cxBytes (if t.kind = .keygen then .inl t.desc else .inr (pubH o (.task t name))) := by
  have pl := places_le hs
  have e7 : rd hd 7 + rd hd 8 = (U.par t).places.length := by rw [h.par.2.2.2.2.2.2.1, h.par.2.2.2.2.2.2.2.1, Par.places, List.length_append]
  have e10 : rd hd 10 = (U.par t).places.idxOf i := h.par.2.2.2.2.2.2.2.2
  have pos : (U.par t).places.idxOf i < (U.par t).places.length := List.idxOf_lt_length_of_mem h.me
  have sh := h.size
  have bh := h.bnd
  have stk : 12 ≤ tk.size := by rw [size_of_toList hk, encTask]; simp only [List.length_append, List.length_cons, List.length_nil, length_le]; omega
  have kk : t.kind = .keygen ↔ rd hd 1 = 1 := by
    rw [h.par.1, kindOf, show (U.par t).kind = t.kind from rfl]
    cases t.kind
    · simp
    · dsimp only; split <;> simp
    · simp
  have hno : (slice hd 416 64).toList = bytesOf nonce := by
    have := hn.slice
    rwa [show (bytesOf nonce).length = 64 by simp [bytesOf]] at this
  have e8 : (slice tk 4 8).toList = Moulin.le 8 t.desc := by
    rw [toList_slice, hk, encTask]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
    exact List.take_left' (length_le ..)
  obtain ⟨L, hL⟩ : ∃ L, L = (U.par t).places.length := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (U.par t).places.idxOf i := ⟨_, rfl⟩
  subst hc
  dsimp only
  rw [← hL] at pl e7 pos hi ⊢
  rw [← hp] at e10 pos ⊢
  vc_start
  vc
  all_goals
    have en : n = 64 * L := by omega
    subst en
    have e0 : y_0.toList = bytesOf (o.ro (.key [] (.rcpt (.cts (tab c fun k => cut inp.toList (64 * L + 1088 * k) 1088)) []))).y := by
      rw [xof_y_0, ← Tied.y T (c := .key [] (.rcpt (.cts (tab c fun k => cut inp.toList (64 * L + 1088 * k) 1088)) [])) ⟨rfl, rfl, fun z hz => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
        have := List.mem_range.1 hk
        show Octs 1088 (cut _ _ _)
        rw [cut, ← toList_slice]
        exact octs_of (size_slice (by omega)) bi.slice⟩ rfl, show (wr (Lang.zeros 3) 0 84).toList = [84, 0, 0] by decide, rows_cut]
      congr 1
    have e1 : y.toList = bytesOf (pubH o (.rid t name (tab L fun k => yAt inp.toList (64 * k)))) := by
      rw [xof_y, pubH, ← Tied.y T (c := .pub (.rid t name (tab L fun k => yAt inp.toList (64 * k)))) w rfl,
        show (wr (wr (Lang.zeros 3) 0 84) 0 64).toList = [64, 0, 0] by decide, hk, rows_y bi (by omega)]
      refine congrArg (fun z => stream O .cshake z 64) ?_
      simp [input, encPub, le2]
    have e2 : hd'.toList = bytesOf (pubH o (.first (pubH o (.rid t name (tab L fun k => yAt inp.toList (64 * k))))
        (tab L fun k => yAt inp.toList (64 * k)) (tab L fun k => yAt inp.toList (64 * L + 1088 * c + 64 * k)))) := by
      rw [xof_hd', e1, pubH.eq_def o (.first _ _ _), ← Tied.y T (c := .pub (.first _ _ _))
        (by simp [Wf, tab]) rfl, show (wr (wr (wr (Lang.zeros 3) 0 84) 0 64) 0 65).toList = [65, 0, 0] by decide, rows_y bi (by omega),
        rows_y bi (by omega)]
      refine congrArg (fun z => stream O .cshake z 64) ?_
      simp [input, encPub, le2, pubH]
    refine ⟨?_, by simp [sh], (bh.splice bnd_y).splice bnd_hd', fun k hk => by rw [rd_splice_out (.inl (by omega)), rd_splice_out (.inl hk)],
      Has.of_slice' (n := 64) (by simp; omega) (by rw [slice_splice_out (by omega), slice_splice_same sz_y (by omega), e1]),
      Has.of_slice' (n := 64) (by simp; omega) (by rw [slice_splice_same sz_hd' (by simp; omega), e2]), by simp, ?_⟩
    · rw [hok, h_same_0, h_same, band]
      exact bit_congr (and_congr (same_y e0 (slice_y bi (by omega))) (same_y hno (slice_y bi (by omega))))
  · rw [if_pos (kk.2 hc), toList_splice (by simp; omega), sz_cx', e8, cxBytes, Sum.elim_inl, le64 w.2.2.2.1, toList_zeros]
    simp
  · rw [if_neg fun e => hc (kk.1 e), toList_splice (by simp; omega), sz_cx', xof_cx', cxBytes, Sum.elim_inr, pubH,
      ← Tied.y T (c := .pub (.task t name)) w rfl, show (wr (wr (wr (wr (Lang.zeros 3) 0 84) 0 64) 0 65) 0 68).toList = [68, 0, 0] by decide, hk,
      show (wr (Lang.zeros 65) 0 1).toList.take 1 = [1] by decide, show (wr (Lang.zeros 65) 0 1).toList.drop (1 + 64) = [] by decide]
    simp [input, encPub, le2]
theorem j_pairs.spec {o : Ops} (T : Tied O o) (R : Par) (i : Place) (c : Nat ⊕ Y) (dk : Bytes) (cts : List (Place × Bytes × Bytes))
    (ks hd ek cx mine got ft : Vec) (h : Params R i hd) (hs : R.places.Pairwise (· < ·)) (hk : ks.size = 67872 ∧ Bnd ks 256)
    (he : ek.size = 1184 ∧ Bnd ek 256) (hc : cx.size = 65 ∧ cx.toList = cxBytes c ∧ ∀ d, c = .inl d → d < 2 ^ 64)
    (hd' : dk = (slice ks 0 1152).toList ++ ek.toList ++ Kem.H ek.toList ++ (slice ks 1152 32).toList)
    (ht : ft.size = 2 ∧ rd ft 0 + rd ft 1 ≤ R.places.length ∧ cts.map (·.1) = (span R (rd ft 0) (rd ft 1)).filter (· ≠ i))
    (hm : mine.size = 1088 * cts.length ∧ got.size = 1088 * cts.length ∧ Bnd mine 256 ∧ Bnd got 256)
    (hx : ∀ (n : Nat) x, cts[n]? = some x → x.2.1.length = 1088 ∧ x.2.2.length = 32 ∧ Has mine (1088 * n) x.2.1 ∧ Has ks (38176 + 32 * x.1.val) x.2.2) :
    j_pairs.Does O [] [ks, hd, ek, cx, mine, got, ft] fun _ out => (out 0).size = 67872 ∧ Bnd (out 0) 256 ∧
      (∀ k, k < 1312 ∨ 17696 ≤ k → rd (out 0) k = rd ks k) ∧ (∀ j, j ∉ cts.map (·.1) → pkAt (out 0) j = pkAt ks j) ∧
      ∀ (n : Nat) x, cts[n]? = some x → let g := cut got.toList (1088 * n) 1088
        pkAt (out 0) x.1 = pairKey o x.2.2 (bytesOf (K.dec dk g)) i x.1 c (if i < x.1 then x.2.1 else g) (if i < x.1 then g else x.2.1) := by
  have pl := places_le hs
  obtain ⟨sk, bk⟩ := hk
  obtain ⟨se, be⟩ := he
  obtain ⟨sc, ec, wc⟩ := hc
  obtain ⟨sf, hf, ef⟩ := ht
  obtain ⟨sm, sg, bm, bg⟩ := hm
  have sh := h.size
  have bh := h.bnd
  have me : rd hd 2 = i.val := h.par.2.1
  obtain ⟨a, ea⟩ : ∃ a, a = rd ft 0 := ⟨_, rfl⟩
  obtain ⟨n, en⟩ : ∃ n, n = rd ft 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Nat → List Place, G = fun k => (span R a k).filter (· ≠ i) := ⟨_, rfl⟩
  obtain ⟨PK, hPK⟩ : ∃ f : Nat → Place × Bytes × Bytes → Bytes, f = fun m z =>
    pairKey o z.2.2 (bytesOf (K.dec dk (cut got.toList (1088 * m) 1088))) i z.1 c (if i < z.1 then z.2.1 else cut got.toList (1088 * m) 1088)
      (if i < z.1 then cut got.toList (1088 * m) 1088 else z.2.1) := ⟨_, rfl⟩
  have eG : cts.map (·.1) = G n := by rw [ef, hG, ea, en]
  have pre : ∀ k, k ≤ n → G k <+: cts.map (·.1) := fun k hk => by
    rw [eG, hG]; exact (List.take_prefix_take_left hk).filter _
  have nd : (cts.map (·.1)).Nodup := by
    rw [eG, hG]
    exact (hs.sublist (List.filter_sublist.trans ((List.take_sublist ..).trans (List.drop_sublist ..)))).imp fun h => Fin.ne_of_lt h
  have lG : (G n).length = cts.length := by rw [← eG, List.length_map]
  have lc : cts.length ≤ 256 := by
    rw [← lG, hG]; exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (List.length_take_le ..) (by omega))
  vc_start
  vc
  vc_for x = 1088 * (G (min k n)).length ∧ Bnd ks 256 ∧ (∀ m, m < 1312 ∨ 17696 ≤ m → rd ks m = rd ks₀ m) ∧
    (∀ j, j ∉ G (min k n) → pkAt ks j = pkAt ks₀ j) ∧ ∀ (m : Nat) z, cts[m]? = some z → m < (G (min k n)).length → pkAt ks z.1 = PK m z
  · have g0 : G (min 0 n) = [] := by rw [hG]; simp [span]
    rw [g0]
    exact ⟨rfl, bk, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ h => absurd h (by simp)⟩
  · obtain ⟨ix, bS, ifr, io, iz⟩ := inv
    vc_split
    · rw [Nat.min_eq_left (by omega)] at ix io iz
      have lt : a + k < R.places.length := by omega
      have at' : rd hd (16 + rd ft 0 + k) = (R.places[a + k]).val := by rw [Nat.add_assoc, ← ea]; exact h.at lt
      obtain ⟨J, hJ⟩ : ∃ J, J = R.places[a + k] := ⟨_, rfl⟩
      have sp : span R a (k + 1) = span R a k ++ [J] := hJ ▸ span_succ R lt
      rw [← hJ] at at'
      have jl := J.isLt
      vc_step 1
      have ej : j = J.val := hj.trans at'
      vc_split
      · have ne : J ≠ i := fun e => hc (by rw [ej, me, e])
        have g1 : G (k + 1) = G k ++ [J] := by rw [hG]; simp [sp, ne]
        obtain ⟨⟨z, hz, zj⟩, nJ, ln, old⟩ := next_at (g1 ▸ pre (k + 1) (by omega)) nd
        obtain ⟨l1, l2, m1, m2⟩ := hx _ z hz
        have s1 : slice ks 0 1152 = slice ks_0 0 1152 := slice_congr (by omega) fun j hj => ifr _ (by omega)
        have s2 : slice ks 1152 32 = slice ks_0 1152 32 := slice_congr (by omega) fun j hj => ifr _ (by omega)
        have s3 : (slice ks (38176 + 32 * j) 32).toList = z.2.2 := by
          rw [slice_congr (b := ks_0) (by omega) fun j hj => ifr _ (by omega), ej, ← zj]
          have := m2.slice
          rwa [l2] at this
        have s4 : (slice mine x 1088).toList = z.2.1 := by
          have := m1.slice
          rw [ix]; rwa [l1] at this
        have s5 : (slice got x 1088).toList = cut got.toList (1088 * (G k).length) 1088 := by rw [ix]; exact toList_slice
        have xl : x + 1088 ≤ got.size := by omega
        vc_call (KCode.kem_dec.spec O _ _ _ _ _ (by first | omega | simpa using sz_b) (size_slice (by omega)) (size_slice (by omega)) se (size_slice xl) bS.slice be bg.slice)
        have eb : b.toList = bytesOf (K.dec dk (cut got.toList (1088 * (G k).length) 1088)) := by
          rw [h_kem_dec, s1, s2, ← hd', s5]
          exact (key32_bytes (Kem.length_decaps ..) (Kem.decaps_bytes _ _)).symm
        have bb : Bnd b 256 := Pf.bnd_of_bytes eb (Pf.bytesOf_lt _)
        vc_cut y.toList = PK (G k).length z ∧ Bnd y 256
        · vc_split
          · have c' : i < z.1 := by rw [zj, Fin.lt_def]; omega
            vc_call (pairkey_run O T i J c _ _ _ _ _ _ _ _ me ej (by first | omega | simpa using sz_y) (size_slice (by omega)) bS.slice (by omega) bb sc ec wc
              (size_slice (by omega)) bm.slice (size_slice xl) bg.slice)
            vc
            refine ⟨?_, h_j_pairkey.2⟩
            rw [h_j_pairkey.1, s3, eb, s4, s5, hPK]
            dsimp only
            rw [if_pos c', if_pos c', zj]
          · have c' : ¬ i < z.1 := by rw [zj, Fin.lt_def]; omega
            vc_call (pairkey_run O T i J c _ _ _ _ _ _ _ _ me ej (by first | omega | simpa using sz_y) (size_slice (by omega)) bS.slice (by omega) bb sc ec wc
              (size_slice xl) bg.slice (size_slice (by omega)) bm.slice)
            vc
            refine ⟨?_, h_j_pairkey.2⟩
            rw [h_j_pairkey.1, s3, eb, s4, s5, hPK]
            dsimp only
            rw [if_neg c', if_neg c', zj]
        have ey : y.toList = PK (G k).length z ∧ Bnd y 256 := ‹_›
        vc
        have sy : y.size = 64 := by first | omega | (rw [size_of_toList ey.1, hPK]; simp [pairKey, xorB, Big.take, tab])
        rw [Nat.min_eq_left (show k + 1 ≤ n by omega), g1, ej]
        refine ⟨by simp; omega, bS.splice ey.2, fun m hm => by rw [rd_splice_out (by omega)]; exact ifr m hm, fun j' hj' => ?_, fun m z' hm lm => ?_⟩
        · rw [pk_other sy fun e => hj' (by simp [e])]
          exact io j' fun e => hj' (by simp [e])
        · by_cases e : m = (G k).length
          · subst e
            cases hz.symm.trans hm
            rw [zj, pk_same (by omega) sy, ey.1]
          · have lm' : m < (G k).length := by simp at lm; omega
            rw [pk_other sy fun (e : z'.1 = J) => nJ (e ▸ old m z' hm lm')]
            exact iz m z' hm lm'
      · have e : J = i := Fin.ext (by omega)
        have g1 : G (k + 1) = G k := by rw [hG]; simp [sp, e]
        vc
        rw [Nat.min_eq_left (show k + 1 ≤ n by omega), g1]
        exact ⟨ix, bS, ifr, io, iz⟩
    · vc
      rw [Nat.min_eq_right (show n ≤ k by omega)] at ix io iz
      rw [Nat.min_eq_right (show n ≤ k + 1 by omega)]
      exact ⟨ix, bS, ifr, io, iz⟩
  · vc
    obtain ⟨-, bS, ifr, io, iz⟩ := inv
    rw [Nat.min_eq_right (show n ≤ 256 by omega)] at io iz
    refine ⟨by omega, bS, ifr, fun j hj => io j (eG ▸ hj), fun m z hz => ?_⟩
    have lm : m < cts.length := (List.getElem?_eq_some_iff.1 hz).1
    rw [iz m z hz (by omega), hPK]
end Threshold.JPf
