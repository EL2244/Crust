import CoordinatorProg.RBase
import CoordinatorProg.RPickA
/-! The challenges. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
theorem pk_seed (L : Lists s D cb) (c0 : (D.C 0).isSome) : (val D 0 0).length = 10 ∧ Wd 8 (slice cb 0 80) 0 10 ((val D 0 0).getD · 0) := by
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 c0
  obtain ⟨a1, a2⟩ := L.2.2 0 (by decide)
  have z := L.1
  refine ⟨by rw [val, e]; exact a1 c e 0, ?_⟩
  exact (a2 0 (Nat.zero_le _)).slice (u := 0) (l := 80) (Nat.le_refl _) (Nat.le_refl 80) (by omega)
theorem spot_spec (T : Tied O o) (F : Fix o s pub) (L : Lists s D cb) (c0 : (D.C 0).isSome) {y w A : Vec} (hy : y.size = 64) (hw : w.size = 2048)
    (hA : IsA A (o.E.xa s.k.ρ)) (hj : j < s.n) : r_spot.Does O [j] [y, w, A, pub, cb] fun _ out =>
      (out 0).toList = bytesOf (o.H (gPt (val D 0 0) j)) ∧ IsWt (out 1) (wtOf o s D j) := by
  obtain ⟨l, v⟩ := pk_seed L c0
  have sc := L.1
  have sp := F.size
  have n3 := F.hd.ok
  have sA : A.size = 14336 := Pf.Hats.size hA
  vc_start
  vc_call ld_spec O Md.P (a := Lang.zeros 10) size_zeros v L.2.1.slice (by decide)
  vc_call six_spec O (b := Lang.zeros 52) ⟨size_zeros, Bnd.zeros (by decide)⟩ (show 255 < 256 by decide) l h_j_ld
  vc_step 2
  have ey : y.toList = bytesOf (o.H (gPt (val D 0 0) j)) := by
    rw [xof_y, h_j_six.2.2 j (by omega), Pf.stream_64, T.H _ (by rw [six_eq l]; simp [tab])]; rfl
  vc_call shifted_spec O hw hA ⟨size_slice (by omega), (F.w j hj).1, (F.w j hj).2⟩ ey
  vc
  exact ⟨ey, h_j_shifted⟩
theorem pk_rho (F : Fix o s pub) : (slice pub 8192 32).toList = rhoBytes s.k.ρ ∧ (slice pub 256 64).toList = bytesOf (s.mu o) ∧ rd pub 5 = s.n := by
  refine ⟨?_, ?_, (F.rd (by decide)).trans F.hd.nums.2.2.2.2.2.1⟩
  · rw [← slice_slice (o := 8192) (n := 2592) (p := 0) (by omega), toList_slice_zero, F.pk, Key.pk_eq,
      List.take_left' (by simp [rhoBytes, tab])]
  · rw [← F.hd.ys.2.2.2, slice_slice (by omega)]
theorem pk_flat {α : Type} (z : α) : ∀ (L : List (α × α)) (g : Nat), (flatP L).getD g z = ((L[g / 2]?).map fun y => if g % 2 = 0 then y.1 else y.2).getD z
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: _, 1 => rfl
  | y :: L, g + 2 => by
    rw [show (g + 2) / 2 = g / 2 + 1 by omega, show (g + 2) % 2 = g % 2 by omega, List.getElem?_cons_succ, ← pk_flat z L g]; rfl
theorem pk_zero {y : Nat} (hs : y + 256 ≤ a.size) (z : ∀ n, n < 256 → rd a (y + n) = 0) :
    (slice a y 256).toList = encChal 0 ∧ Tern (0 : Sig.NP Int).coeff := by
  have c : ∀ n, (0 : Sig.NP Int).coeff n = 0 := fun _ => Sig.NP.zero_f _
  refine ⟨toList_of_rd (by rw [size_slice hs, length_encChal]) fun n hn => ?_, fun n _ => ?_⟩
  · rw [size_slice hs] at hn
    rw [rd_slice_lt hn, z n hn, encChal, getD_tab _ hn, c]; rfl
  · rw [c]; decide
attribute [local irreducible] selH Best wShift pickPts in
theorem rpick_spec (T : Tied O o) (F : Fix o s pub) (L : Lists s D cb) (c0 : (D.C 0).isSome) (P : Picks D pc) (hk : ks.size = 192 ∧ Bnd ks 256)
    (G : St s D st) : r_pick.Does O [] [pc, ks, st, pub, cb] fun _ out =>
      Picks (pick o s D) (out 0) ∧ Offs o s (pick o s D) (out 1) ∧ St s (pick o s D) (out 2) := by
  obtain ⟨eρ, eμ, e5⟩ := pk_rho F
  have sc := L.1
  have sp := F.size
  have n3 := F.hd.ok
  have s1 := P.1
  have s2 := G.size
  obtain ⟨sk, bk⟩ := hk
  unfold Out.pick
  rw [pickSeed_eq]
  generalize hos : List.map _ (List.zipIdx _) = os
  have lo : os.length = s.n := by rw [← hos]; simp [tab]
  have ro : ∀ j, j < s.n → os[j]? = some (selH o (pickPts (o.E.xa s.k.ρ) (s.mu o) (wtOf o s D j))) := fun j hj => by
    rw [← hos]; simp [hj, tab, wtOf]
  clear hos
  vc_start
  vc_step 1
  rw [eρ, T.xa] at h_expandA
  vc_call fun x h => offsets.spec O x _ _ h h_expandA
  vc_step 1
  vc_for Bnd d 256 ∧ Bnd ks 256 ∧ (∀ z, 512 * min j s.n ≤ z → rd d z = 0) ∧ ok = bit (∀ t, t < j → os[t]? ≠ some none) ∧
    ∀ t, t < j → t < s.n → Best (o.E.xa s.k.ρ) (wtOf o s D t) (slice ks (64 * t) 64) ∧ ∀ y, os[t]? = some (some y) →
      (slice d (512 * t) 512).toList = encChal y.1 ++ encChal y.2 ∧ Tern y.1.coeff ∧ Tern y.2.coeff
  · exact ⟨Bnd.zeros (by decide), bk, fun _ _ => rd_zeros, (bit_pos fun _ h => by omega).symm, fun _ h => by omega⟩
  · obtain ⟨i1, i2, i3, i4, i5⟩ := inv
    vc_split
    · have hj : j < s.n := by omega
      have r1 := ro j hj
      vc_call spot_spec O T F L c0 sz_y sz_w h_expandA hj
      vc_call pair_spec O T (d := slice d (512 * j) 512) (ks := slice ks (64 * j) 64) ⟨size_slice (by omega), i1.slice⟩ ⟨size_slice (by omega), i2.slice⟩
        h_offsets h_r_spot.2 eμ
      obtain ⟨q1, q2, q3, hp⟩ := h_r_pair
      generalize selH o _ = ev at r1 hp
      have eg : got = bit (ev ≠ none) := by
        cases ev with
        | none => exact hp.trans (bit_neg fun g => g rfl).symm
        | some z => exact hp.1.trans (bit_pos nofun).symm
      vc
      refine ⟨i1.splice q1, i2.splice q2, fun z hz => (rd_splice_out (by omega)).trans (i3 z (by omega)), ?_, fun t h1 h2 => ?_⟩
      · rw [hok, i4, eg, mk_and]
        refine bit_congr ?_
        rw [Nat.forall_lt_succ_right, r1]
        exact and_congr_right fun _ => ⟨fun g z => g (Option.some.inj z), fun g z => g (congrArg some z)⟩
      · by_cases et : t = j
        · subst et
          rw [slice_splice_same sz_ks' (by omega), slice_splice_same sz_d' (by omega)]
          refine ⟨q3, fun y g => ?_⟩
          rw [r1] at g
          cases Option.some.inj g
          exact hp.2
        · rw [slice_splice_out (by omega), slice_splice_out (by omega)]
          exact i5 t (by omega) h2
    · vc
      have no : os[j]? = none := List.getElem?_eq_none (by omega)
      refine ⟨i1, i2, fun z hz => i3 z (by omega), i4.trans (bit_congr ?_), fun t h1 h2 => i5 t (by omega) h2⟩
      rw [Nat.forall_lt_succ_right, no]
      exact ⟨fun g => ⟨g, nofun⟩, And.left⟩
  · obtain ⟨i1, i2, i3, i4, i5⟩ := inv
    have ek : ok = bit (os.mapM id).isSome := i4.trans (bit_congr (by
      rw [mapM_some]
      exact ⟨fun g x hx e => by obtain ⟨t, ht⟩ := List.getElem?_of_mem hx; exact g t (by have := (List.getElem?_eq_some_iff.1 ht).1; omega) (e ▸ ht),
        fun g t _ e => g _ (List.mem_of_getElem? e) rfl⟩))
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := G.nums
    cases em : os.mapM id with
    | none =>
      rw [em] at ek
      vc_split
      · exact absurd (hc.symm.trans ek) (by decide)
      vc
      refine ⟨P, ⟨sz_ks, i2, fun _ t ht => (i5 t (by omega) ht).1⟩, by simp [s2], (G.bnd.wr (by decide)).wr (by decide), ?_, ⟨by show 7 ≤ 8; omega, by show 7 < 6 → _; omega⟩,
        fun k hk => ?_, G.known.2⟩
      · simp [rd_wr, s2, *]
      · rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact G.known.1 k hk
    | some R =>
      rw [em] at ek
      have eo := mapM_eq.1 em
      have lr : R.length = s.n := by rw [← lo, eo, List.length_map]
      have lf := length_flatP R
      vc_split
      rotate_left
      · exact absurd ek hc
      vc
      refine ⟨⟨sz_d, i1, by show (flatP R).length ≤ 6; omega, fun g hg => ?_⟩, ⟨sz_ks, i2, fun _ t ht => (i5 t (by omega) ht).1⟩, by simp [s2],
        G.bnd.wr (by omega), ?_, G.chalIx, fun k hk => ?_, G.known.2⟩
      · show _ = encChal ((flatP R).getD g 0) ∧ Tern ((flatP R).getD g 0).coeff
        rw [pk_flat]
        by_cases c : g / 2 < s.n
        · obtain ⟨z, y1⟩ : ∃ z, R[g / 2]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨y2, y3, y4⟩ := (i5 (g / 2) (by omega) c).2 z (by rw [eo, List.getElem?_map, y1]; rfl)
          rw [y1, Option.map_some, Option.getD_some]
          rw [toList_slice_add (n := 256) (m := 256)] at y2
          have y5 := List.append_inj y2 (by rw [length_toList', size_slice (by omega), length_encChal])
          split
          · exact ⟨by rw [← y5.1, show 256 * g = 512 * (g / 2) by omega], y3⟩
          · exact ⟨by rw [← y5.2, show 256 * g = 512 * (g / 2) + 256 by omega], y4⟩
        · rw [List.getElem?_eq_none (by omega)]
          exact pk_zero (by omega) fun n _ => i3 _ (by omega)
      · simp [rd_wr, s2, *]
      · rw [rd_wr_ne (by omega)]; exact G.known.1 k hk
end Threshold.RPf
