import SpongeProg.Facts
import MoulinProg.SFirstA
/-! The new pair keys. -/
namespace Threshold.JPf.Ora
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Num Threshold.Code Classical
open Threshold.Moulin hiding encI
open Threshold.Moulin.Spec hiding call hello first
open Threshold.JCode hiding j_makee j_caps j_open j_keygene j_batche j_leavee j_joine j_pairs j_rekey j_firste
open Threshold.Moulin.Ora Threshold.JCode.Ora
open Seal First
variable [Kit] (O : Oracle)

theorem j_pairs.spec {o : Ops} (T : Tied O o) (hN : Near O) (R : Par) (i : Place) (c : Nat ⊕ Y) (dk : Bytes) (cts : List (Place × Bytes × Bytes))
    (ks hd ek cx mine got ft : Vec) (h : Params R i hd) (hs : R.places.Pairwise (· < ·)) (hk : ks.size = 75048 ∧ Bnd ks 256)
    (he : ek.size = 1184 ∧ Bnd ek 256) (hc : cx.size = 65 ∧ cx.toList = cxBytes c ∧ ∀ d, c = .inl d → d < 2 ^ 64)
    (hd' : dk = (slice ks 0 1152).toList ++ ek.toList ++ Kem.Ora.H Kit.O ek.toList ++ (slice ks 1152 32).toList)
    (ht : ft.size = 2 ∧ rd ft 0 + rd ft 1 ≤ R.places.length ∧ cts.map (·.1) = (span R (rd ft 0) (rd ft 1)).filter (· ≠ i))
    (hm : mine.size = 1088 * cts.length ∧ got.size = 1088 * cts.length ∧ Bnd mine 256 ∧ Bnd got 256)
    (hx : ∀ (n : Nat) x, cts[n]? = some x → x.2.1.length = 1088 ∧ x.2.2.length = 32 ∧ Has mine (1088 * n) x.2.1 ∧ Has ks (38184 + 32 * x.1.val) x.2.2) :
    j_pairs.Does O [] [ks, hd, ek, cx, mine, got, ft] fun _ out => (out 0).size = 75048 ∧ Bnd (out 0) 256 ∧
      (∀ k, k < 1320 ∨ 17704 ≤ k → rd (out 0) k = rd ks k) ∧ (∀ j, j ∉ cts.map (·.1) → pkAt (out 0) j = pkAt ks j) ∧
      ∀ (n : Nat) x, cts[n]? = some x → let g := cut got.toList (1088 * n) 1088
        pkAt (out 0) x.1 = pairKey o x.2.2 (bytesOf (decK dk g)) i x.1 c (if i < x.1 then x.2.1 else g) (if i < x.1 then g else x.2.1) := by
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
    pairKey o z.2.2 (bytesOf (decK dk (cut got.toList (1088 * m) 1088))) i z.1 c (if i < z.1 then z.2.1 else cut got.toList (1088 * m) 1088)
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
  vc_for x = 1088 * (G (min k n)).length ∧ Bnd ks 256 ∧ (∀ m, m < 1320 ∨ 17704 ≤ m → rd ks m = rd ks₀ m) ∧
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
        have s3 : (slice ks (38184 + 32 * j) 32).toList = z.2.2 := by
          rw [slice_congr (b := ks_0) (by omega) fun j hj => ifr _ (by omega), ej, ← zj]
          have := m2.slice
          rwa [l2] at this
        have s4 : (slice mine x 1088).toList = z.2.1 := by
          have := m1.slice
          rw [ix]; rwa [l1] at this
        have s5 : (slice got x 1088).toList = cut got.toList (1088 * (G k).length) 1088 := by rw [ix]; exact toList_slice
        have xl : x + 1088 ≤ got.size := by omega
        vc_call (KCode.Ora.kem_dec.spec O _ _ _ _ _ (by first | omega | simpa using sz_b) (size_slice (by omega)) (size_slice (by omega)) se (size_slice xl) bS.slice be bg.slice)
        have eb : b.toList = bytesOf (decK dk (cut got.toList (1088 * (G k).length) 1088)) := by
          rw [h_kem_dec, dec_near hN (size_slice (by omega)) (size_slice (by omega)) se (size_slice xl) bS.slice bS.slice be bg.slice, s1, s2, ← hd', s5]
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
end Threshold.JPf.Ora
