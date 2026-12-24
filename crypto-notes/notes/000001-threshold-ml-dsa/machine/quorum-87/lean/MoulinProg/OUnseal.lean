import MoulinProg.ODid
import MoulinProg.OMask
import MoulinProg.SSeal
/-! The step unseal. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle) {o : Ops} {W : Num → Com} {U : Setup} {P : SP} {rid : Y} {pub sec hd sx ks : Vec} {e x t : Nat} {φ : RPhase}

theorem take_next {S : List Place} {i : Place} {k : Nat} (nd : S.Nodup) (hk : k < S.length) (g : S[k] ≠ i) :
    (S.take (k + 1)).filter (· ≠ i) = (S.take k).filter (· ≠ i) ++ [S[k]] ∧
      (S.filter (· ≠ i)).idxOf S[k] = ((S.take k).filter (· ≠ i)).length ∧ ((S.take k).filter (· ≠ i)).length < (S.filter (· ≠ i)).length := by
  have a : (S.take (k + 1)).filter (· ≠ i) = (S.take k).filter (· ≠ i) ++ [S[k]] := by
    rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.filter_cons_of_pos (by simpa using g)]; rfl
  have n : ((S.take (k + 1)).filter (· ≠ i)).Nodup := (nd.sublist (List.take_sublist ..)).filter _
  have b : S.filter (· ≠ i) = (S.take k).filter (· ≠ i) ++ S[k] :: (S.drop (k + 1)).filter (· ≠ i) := by
    conv => lhs; rw [← List.take_append_drop (k + 1) S]
    rw [List.filter_append, a, List.append_assoc]; rfl
  rw [a] at n
  generalize S[k] = J at *
  have m : J ∉ (S.take k).filter (· ≠ i) := fun m => (List.nodup_append.1 n).2.2 _ m _ (List.mem_singleton.2 rfl) rfl
  refine ⟨a, ?_, ?_⟩
  · rw [b, List.idxOf_append, if_neg m, List.idxOf_cons_self, Nat.zero_add]
  · rw [b, List.length_append, List.length_cons]; omega
theorem unseal_run (T : Tied O o) {v : Vec} {th : Y} {ms : Bytes} {q : Place → Bool} {L : List Place} {n : Nat} (cx : HCtx U P hd sx)
    (hh : rd hd 344 = (U.com P.hd.desc).t ∧ rd hd 347 = (U.com P.hd.desc).b ∧ (U.com P.hd.desc).T = 2 * (U.par P.hd).f + 1)
    (hr : j_hold.Does O [] [hd] fun r _ => r = n) (bp : Bnd pub 256) (bs : Bnd sec 256) (lt : t < 24) (z3 : 108800 + x + 80 ≤ pub.size) (z4 : pub.size < 2 ^ 41)
    (z6 : 85672 + n + 2048 ≤ sec.size) (z7 : sec.size < 2 ^ 41) (eth : (slice pub (28480 + 2048 * t) 64).toList = bytesOf th)
    (ea : inMask (slice pub (18904 + 256 * t) 16).toList 0 = inMask ms 16) (ew : Num.le (slice hd 272 8).toList 0 8 = x)
    (pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → pkAt (ksOf sec) j = P.pk j) (sv : v.size = 64 * (mates U P.hd P.i).length) (bv : Bnd v 256)
    (hq : q = fun j => decide (cut v.toList (64 * (mates U P.hd P.i).idxOf j) 64 = derive o (P.pk j) (.vtag j P.i th none)))
    (hL : L = (mates U P.hd P.i).filter q) : j_unseal.Shows O [t] [pub, sec, hd, v] fun l out ev =>
      ev = (maskOf L :: if Wide U P.hd P.i ms L then [(slice sec (85672 + n + 64 * t) 64).toList] else []).map .reveal ∧
      l = (maskOf L :: if Wide U P.hd P.i ms L then [(slice sec (85672 + n + 64 * t) 64).toList] else []).flatten.length ∧
      (out 0).size = pub.size ∧ Bnd (out 0) 256 ∧ (∀ z, z < 108800 + x → rd (out 0) z = rd pub z) ∧
      Has (out 0) (108800 + x) (maskOf L :: if Wide U P.hd P.i ms L then [(slice sec (85672 + n + 64 * t) 64).toList] else []).flatten := by
  obtain ⟨G, hG⟩ : ∃ G : Nat → List Place, G = fun k => ((U.par P.hd).S.take k).filter (· ≠ P.i) := ⟨_, rfl⟩
  have nd : (U.par P.hd).S.Nodup := cx.ok.S_sorted.imp fun g => Fin.ne_of_lt g
  have nG : ∀ k, ((G k).filter q).Nodup := fun k => by rw [hG]; exact ((nd.sublist (List.take_sublist ..)).filter _).filter _
  have eL : (G (U.par P.hd).S.length).filter q = L := by rw [hG, hL]; dsimp only; rw [List.take_length]; rfl
  have bk := mask_back (L := L) (eL ▸ nG _) fun j hj => cx.ok.S_old j (List.mem_filter.1 (List.mem_filter.1 (hL ▸ hj)).1).1
  obtain ⟨p2, -, -, p7, -, -, l7, -⟩ := cx.nums
  have lm : (mates U P.hd P.i).length ≤ 128 := Nat.le_trans (List.length_filter_le ..) (by omega)
  have sd := cx.par.size
  have bd := cx.par.bnd
  vc_start
  vc
  vc_for Bnd y 256 ∧ Bnd m 256 ∧ c = (G (min k (rd hd 7))).length ∧ ∀ z, z < 16 → rd m z = maskAt ((G (min k (rd hd 7))).filter q) z
  · rw [hG]
    exact ⟨Bnd.zeros (by decide), Bnd.zeros (by decide), rfl, fun z _ => rd_zeros⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    vc_split
    · have hk : k < (U.par P.hd).S.length := by omega
      obtain ⟨j1, j2⟩ := cx.holder hk
      rw [Nat.min_eq_left (by omega)] at i3 i4
      rw [show min (k + 1) (rd hd 7) = k + 1 by omega]
      vc_step 1
      vc_split
      · have ne : (U.par P.hd).S[k] ≠ P.i := fun g => by rw [g] at j1; omega
        obtain ⟨g1, g2, g3⟩ : G (k + 1) = G k ++ [(U.par P.hd).S[k]] ∧ (mates U P.hd P.i).idxOf (U.par P.hd).S[k] = (G k).length ∧
          (G k).length < (mates U P.hd P.i).length := by rw [hG]; exact take_next nd hk ne
        have mem : (U.par P.hd).S[k] ∈ (U.par P.hd).places := List.mem_append_left _ (List.getElem_mem hk)
        generalize (U.par P.hd).S[k] = J at *
        have ej : j = J.val := hj.trans j1
        have ek : (slice sec (1704 + 64 * j) 64).toList = P.pk J := by
          rw [← pk _ mem ne, pkAt, ← ej, cut, ← toList_slice, ksOf, slice_slice (by omega), Nat.zero_add]
        vc_call (Seal.vtag_run O T th J P.i none y (slice sec (1704 + 64 * j) 64) (slice pub (28480 + 2048 * t) 64) j (rd hd 2) 2
          ej p2 rfl sz_y (size_slice (by omega)) bs.slice eth)
        have bt := h_j_vtag.2
        have qe : y = slice v (64 * c) 64 ↔ q J = true := by
          rw [hq, decide_eq_true_eq, g2, ← i3, ← ek, ← h_j_vtag.1, cut, ← toList_slice, Array.toList_inj]
          exact eq_comm
        have nx : ∀ z, maskAt ((G (k + 1)).filter q) z = maskAt ((G k).filter q) z +
            if j / 2 ^ 3 = z then bit (y = slice v (64 * c) 64) * 2 ^ (j % 2 ^ 3) else 0 := fun z => by
          rw [g1, List.filter_append, ej]
          by_cases g : q J = true
          · rw [List.filter_cons_of_pos g, List.filter_nil, maskAt_snoc, bit_pos (qe.2 g), Nat.one_mul]
          · rw [List.filter_cons_of_neg g, List.filter_nil, List.append_nil, bit_neg fun x => g (qe.1 x), Nat.zero_mul, ite_self, Nat.add_zero]
        have top : rd m (j / 2 ^ 3) + bit (y = slice v (64 * c) 64) * 2 ^ (j % 2 ^ 3) < 256 := by
          have := (maskAt_bits (j / 2 ^ 3) (nG (k + 1))).1
          rwa [nx, if_pos rfl, ← i4 _ (by omega)] at this
        vc_step 1
        rw [← h_same] at nx top
        vc
        · refine ⟨bt, i2.wr top, by rw [g1, List.length_append, ← i3]; exact hc, fun z hz => ?_⟩
          rw [nx, rd_wr, ← i4 z hz]
          by_cases g : j / 2 ^ 3 = z
          · rw [if_pos g, if_pos ⟨g.symm, by omega⟩, g]
          · rw [if_neg g, if_neg fun x => g x.1.symm, Nat.add_zero]
        all_goals omega
      · vc
        have g1 : G (k + 1) = G k := by
          have g : (U.par P.hd).S[k] = P.i := Fin.ext (by have := Classical.not_not.1 hc; omega)
          rw [hG]
          dsimp only
          rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.filter_cons_of_neg (by simpa using g), List.filter_nil, List.append_nil]
        rw [g1]
        exact ⟨i1, i2, i3, i4⟩
    · vc
      rw [Nat.min_eq_right (by omega)] at i3 i4 ⊢
      exact ⟨i1, i2, i3, i4⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    rw [Nat.min_eq_right l7, p7, eL] at i4
    have em : m.toList = maskOf L := by
      rw [toList_eq_map sz_m]
      exact List.map_congr_left fun z hz => i4 z (List.mem_range.1 hz)
    have lk : (maskOf L).length = 16 := by rw [← em, length_toList', sz_m]
    vc_step 2
    have e1 : w = 108800 + x := by rw [hw, h_load64.1, ew]
    rw [← e1]
    have h1 : Has (splice pub w m) w (maskOf L) := em ▸ Has.splice (by omega)
    vc_step 2
    vc_call (broad_spec O (u := m) (a := slice pub (18904 + 256 * t) 16) (ms := ms) (L := L) cx ⟨sz_m, i2⟩ ⟨size_slice (by omega), bp.slice⟩ hh
      (em ▸ bk.2) ea)
    vc_split
    · have wd : Wide U P.hd P.i ms L := bit_eq_one.1 (h_j_broad.symm.trans hc)
      vc_call hr
      vc
      subst h_j_hold
      have sl : (slice sec (85672 + j_hold_r + 64 * t) 64).size = 64 := size_slice (by omega)
      have g := Seal.grow (t := slice sec (85672 + j_hold_r + 64 * t) 64) (y := w + 16) h1 (by omega) (by rw [size_splice]; omega)
      rw [if_pos wd, em]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, length_toList', size_splice]
      exact ⟨rfl, by omega, trivial, (bp.splice i2).splice bs.slice, fun z hz => by rw [rd_splice_out (by omega), rd_splice_out (by omega)], g⟩
    · have wd : ¬ Wide U P.hd P.i ms L := fun g => hc (h_j_broad.trans (bit_pos g))
      vc
      rw [if_neg wd, em]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, size_splice]
      exact ⟨rfl, by omega, trivial, bp.splice i2, fun z hz => by rw [rd_splice_out (by omega)], h1⟩
theorem unseal_mono {q : Lang.Proc} {xs : List Nat} {bs : List Vec} {A B : Nat → (Nat → Vec) → Events → Prop} (h : q.Shows O xs bs A)
    (g : ∀ r out ms, A r out ms → B r out ms) : q.Shows O xs bs B := fun t =>
  wp_mono (h t) (fun _ _ _ ⟨ms, c, r, h1, h2⟩ => ⟨ms, c, r, h1, g _ _ _ h2⟩) fun _ h => h
theorem Up.said (h : Up W U o P rid pub sec) {p' : Vec} {l : List Bytes} (a : p'.size = pub.size) (b : Bnd p' 256)
    (c : ∀ z, z < 108800 + word pub 9008 → rd p' z = rd pub z) (d : Has p' (108800 + word pub 9008) l.flatten) :
    Did W U o .phase (.said l, P, none) pub p' sec l.flatten.length (l.map .reveal) :=
  ⟨⟨l, rfl, List.prefix_refl _⟩, rfl, d, rfl, nofun, (c 0 (by omega)).trans h.st.four,
    word_keep fun z _ _ => c z (by omega), (h.same ⟨a, b⟩ fun z hz => .inl (c z hz)).rep⟩
theorem unseal_spec (T : Tied O o) (h : Up W U o P rid pub sec) (hφ : P.phases[t]? = some φ ∧ φ.over = false) {y : Vec} (r1 : φ.r = 1)
    (hy : y.size = 64 * (mates U P.hd P.i).length ∧ Bnd y 256) : j_unseal.Shows O [t] [pub, sec, hdOf pub, y] fun l out ms =>
      Did W U o .phase (opening o U P φ fun j => cut y.toList (64 * (mates U P.hd P.i).idxOf j) 64) pub (out 0) sec l ms := by
  have cx : HCtx U P (hdOf pub) (sxOf sec) := h.st.hctx P.phases P.unused P.pk
  have sz := h.st.sizes
  have hr := hold_run O cx sz
  have hh := h.st.heads
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, -⟩ := sz
  obtain ⟨-, cs, k0, -, -, -, sh, -⟩ := h.ready.batch
  have bp := h.st.base.bnd.1
  have bs := h.st.base.bnd.2
  have ss := h.st.base.size.2
  have lt : t < 24 := (sh.place z1 ⟨h.st.base.size.1, bp⟩ hφ.1).2.1
  obtain ⟨m1, m2, m3⟩ := ((sh.phases.2 t φ hφ.1).live hφ.2).2.2.2.2.2 r1
  obtain ⟨k1, k2, k3⟩ := h.ready.sums.2 t φ hφ.1 hφ.2 r1
  have oe := batch_places_of h.ready
  have eth : (slice pub (28480 + 2048 * t) 64).toList = bytesOf φ.th1 := by
    have := m3.slice
    rwa [E2E.PF.bytesOf_length, show data t + 1600 = 28480 + 2048 * t by unfold data; omega] at this
  have ea : inMask (slice pub (18904 + 256 * t) 16).toList 0 = inMask φ.ms 16 := by
    rw [← mask_slice m2 (z := 16) (by omega), show entry t + 200 + 16 = 18904 + 256 * t by unfold entry; omega]
  have es : (slice sec (85672 + (outEnd (U.par P.hd) - 110592) + 64 * t) 64).toList = sumKey o P φ.th1 none (RO.bound U P.hd P.i φ.ms) := by
    have := k2.slice
    rwa [k1, k3, show 85672 + outEnd (U.par P.hd) - 110592 + 64 * t = 85672 + (outEnd (U.par P.hd) - 110592) + 64 * t by omega] at this
  have ew : Num.le (slice (hdOf pub) 272 8).toList 0 8 = word pub 9008 := word_slice.trans (word_hdOf (by omega))
  refine unseal_mono O (unseal_run O T cx hh hr bp bs lt (by omega) z4 (by omega) z7 eth ea ew h.keyed.pk hy.1 hy.2 rfl rfl) fun l out ev g => ?_
  rw [es] at g
  obtain ⟨rfl, rfl, g1, g2, g3, g4⟩ := g
  unfold Moulin.Spec.opening
  dsimp only
  rw [if_neg (not_not_intro r1)]
  exact h.said g1 g2 g3 g4
end Threshold.JPf
