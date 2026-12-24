import MoulinProg.SKeyed
import MoulinProg.SParts
/-! Run keys, seeds and their hashes. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

def nSeeds (R : Par) (i : Place) : Nat := if R.kind = .batch ∧ i ∈ R.D then nPairs R else 0
namespace Keyed
theorem head3 {a : Vec} {l : Nat} (s : a.size = 5) (h : rd a 0 = l ∧ rd a 1 = 0 ∧ rd a 2 = 0) : (slice a 0 3).toList = [l, 0, 0] := by
  rw [toList_slice_map (by omega)]
  show [rd a 0, rd a 1, rd a 2] = _
  rw [h.1, h.2.1, h.2.2]
theorem tail2 {a : Vec} (s : a.size = 5) : (slice a 3 2).toList = [rd a 3, rd a 4] := by rw [toList_slice_map (by omega)]; rfl
theorem octs {a : Vec} {x : Nat} (h : x + 64 ≤ a.size) (b : Bnd a 256) : Octs 64 (cut a.toList x 64) := by
  rw [cut, ← toList_slice]
  exact ⟨by rw [length_toList', size_slice h], fun _ hx => b.slice.mem hx⟩
theorem y64 {a : Vec} {x : Nat} {y : Y} (h : Has a x (bytesOf y)) : (slice a x 64).toList = bytesOf y := by
  have := h.slice
  rwa [show (bytesOf y).length = 64 by simp [bytesOf]] at this
theorem cut_keep {a b : Vec} {x n : Nat} (hs : a.size = b.size) (h : ∀ k, x ≤ k → k < x + n → rd a k = rd b k) :
    cut a.toList x n = cut b.toList x n := by
  rw [cut, cut, ← toList_slice, ← toList_slice, slice_congr hs fun j hj => h _ (by omega) (by omega)]
theorem lo_val (i j : Place) : (lo i j).val = if i.val < j.val then i.val else j.val := by
  unfold lo; split <;> rename_i h
  · exact (if_pos h).symm
  · exact (if_neg h).symm
theorem hi_val (i j : Place) : (hi i j).val = if i.val < j.val then j.val else i.val := by
  unfold hi; split <;> rename_i h
  · exact (if_pos h).symm
  · exact (if_neg h).symm
variable {O} {o : Ops} (T : Tied O o) {k : Bytes} (hk : Octs 64 k) (y : Y)
include T hk
theorem run_pt (a b : Place) : stream O .cshake ([73, 0, 0] ++ (k ++ (bytesOf y ++ [a.val, b.val]))) 64 = derive o k (.run y a b) := by
  rw [derive, show (KCall.run (K := K) y a b).len = 64 from rfl, ← Tied.take T (c := .key k (.run y a b)) hk rfl (by decide)]
  congr 1
theorem seed_pt (a : Place) {c : Nat} (hc : c < 256) :
    stream O .cshake ([90, 0, 0] ++ (k ++ (bytesOf y ++ [a.val, c]))) 64 = derive o k (.seed y a c) := by
  rw [derive, show (KCall.seed (K := K) y a c).len = 64 from rfl, ← Tied.take T (c := .key k (.seed y a c)) ⟨hk, hc⟩ rfl (by decide)]
  congr 1
theorem bind_pt (a : Place) {c : Nat} (hc : c < 256) :
    stream O .cshake ([78, 0, 0] ++ (k ++ (bytesOf y ++ [a.val, c]))) 192 = (o.ro (.key k (.seedHash y a c))).take 192 := by
  rw [← Tied.take T (c := .key k (.seedHash y a c)) ⟨hk, hc⟩ rfl (by decide)]
  congr 1
theorem rk_pt (a b : Place) :
    stream O .cshake ([77, 0, 0] ++ (k ++ (bytesOf y ++ [a.val, b.val]))) 192 = (o.ro (.key k (.rkHash y a b))).take 192 := by
  rw [← Tied.take T (c := .key k (.rkHash y a b)) hk rfl (by decide)]
  congr 1
end Keyed
open Keyed

theorem runkeys_run {o : Ops} (T : Tied O o) (R : Par) (i : Place) (rid th : Y) (sv : Bytes) (ks hd z : Vec) (hz : z = ks) (hp : Params R i hd) (ok : R.Ok)
    (hs : R.places.Pairwise (· < ·)) (sk : ks.size = 67872) (bk : Bnd ks 256) (er : Has hd 480 (bytesOf rid)) (et : Has hd 544 (bytesOf th))
    (hv : cut z.toList 1192 64 = sv) :
    j_runkeys.Does O [] [ks, hd] fun _ out => (out 0).size = 67872 ∧ Bnd (out 0) 256 ∧
      (∀ k, k < 17696 ∨ 38176 ≤ k → rd (out 0) k = rd z k) ∧
      (∀ j ∈ partners R i, rkAt (out 0) j = derive o (pkAt z j) (.run rid (lo i j) (hi i j))) ∧
      ∀ c, c < nSeeds R i → seedAt (out 0) c = derive o sv (.seed th i c) := by
  have sz := hp.size
  have bh := hp.bnd
  have p2 := hp.par.2.1
  have pl := places_le hs
  have sz0 : z.size = 67872 := hz ▸ sk
  have bz : Bnd z 256 := hz ▸ bk
  have il := i.isLt
  vc_start
  vc_call j_npartners.spec O hd hp ok
  vc_call j_nseeds.spec O hd hp ok
  obtain ⟨n1, n2⟩ := h_j_npartners
  obtain ⟨c1, c2⟩ := h_j_nseeds
  vc
  vc_for rd h 0 = 73 ∧ rd h 1 = 0 ∧ rd h 2 = 0 ∧ Bnd h 256 ∧ Bnd ks 256 ∧ (∀ m, m < 17696 ∨ 34080 ≤ m → rd ks m = rd z m) ∧
    ∀ t (x : Place), t < k → t < n → R.places[t]? = some x → x ≠ i → rkAt ks x = derive o (pkAt z x) (.run rid (lo i x) (hi i x))
  · exact ⟨by simp [rd_wr], by simp [rd_wr], by simp [rd_wr], (Bnd.zeros (by decide)).wr (by decide), bk, fun _ _ => by rw [hz],
      fun _ _ a => absurd a (Nat.not_lt_zero _)⟩
  · obtain ⟨i0, i1, i2, i3, i4, i5, i6⟩ := inv
    vc_split
    · have kl : k < R.places.length := by omega
      obtain ⟨x, hx⟩ : ∃ x, x = R.places[k] := ⟨_, rfl⟩
      have ex : rd hd (16 + k) = x.val := hx ▸ hp.at kl
      have gx : R.places[k]? = some x := by rw [hx, List.getElem?_eq_getElem kl]
      have xl := x.isLt
      vc_step 1
      vc_split
      · vc_cut rd h 0 = 73 ∧ rd h 1 = 0 ∧ rd h 2 = 0 ∧ Bnd h 256 ∧ rd h 3 = (lo i x).val ∧ rd h 4 = (hi i x).val
        · rw [lo_val, hi_val]
          vc_split
          · vc
            exact ⟨by simp [rd_wr, i0], by simp [rd_wr, i1], by simp [rd_wr, i2], (i3.wr (by omega)).wr (by omega),
              by rw [if_pos (by omega)]; simp [rd_wr, sz_h, p2], by rw [if_pos (by omega)]; simp [rd_wr, sz_h, hj, ex]⟩
          · vc
            exact ⟨by simp [rd_wr, i0], by simp [rd_wr, i1], by simp [rd_wr, i2], (i3.wr (by omega)).wr (by omega),
              by rw [if_neg (by omega)]; simp [rd_wr, sz_h, hj, ex], by rw [if_neg (by omega)]; simp [rd_wr, sz_h, p2]⟩
        obtain ⟨j0, j1, j2, j3, j4, j5⟩ := hcut
        have ej : j = x.val := by omega
        vc
        rw [head3 sz_h ⟨j0, j1, j2⟩, tail2 sz_h, j4, j5, y64 er, toList_slice, ← cut, ej,
          cut_keep (b := z) (by omega) fun m _ _ => i5 m (by omega), run_pt T (octs (by omega) bz)] at xof_y
        refine ⟨j0, j1, j2, j3, i4.splice bnd_y, fun m hm => by rw [rd_splice_out (by omega), i5 m hm], fun t x' t1 t2 t3 t4 => ?_⟩
        by_cases e : x' = x
        · subst e
          rw [rkAt, cut, ← toList_slice, ej, slice_splice_same sz_y (by omega), xof_y]; rfl
        · have ne : x'.val ≠ x.val := fun d => e (Fin.ext d)
          have tk : t ≠ k := fun d => e (Option.some.inj ((d ▸ t3 : R.places[k]? = some x').symm.trans gx))
          rw [← i6 t x' (by omega) t2 t3 t4, rkAt, rkAt]
          exact cut_keep size_splice fun m _ _ => rd_splice_out (by omega)
      · vc
        refine ⟨i0, i1, i2, i3, i4, i5, fun t x' t1 t2 t3 t4 => i6 t x' ?_ t2 t3 t4⟩
        have tk : t ≠ k := fun d => t4 (Fin.ext (by rw [Option.some.inj (show some x' = some x from (d ▸ t3 : R.places[k]? = some x').symm.trans gx)]; omega))
        omega
    · vc
      exact ⟨i0, i1, i2, i3, i4, i5, fun t x t1 t2 t3 t4 => i6 t x (by omega) t2 t3 t4⟩
  obtain ⟨i0, i1, i2, i3, i4, i5, i6⟩ := inv
  have rk : ∀ j ∈ partners R i, rkAt ks j = derive o (pkAt z j) (.run rid (lo i j) (hi i j)) := fun j hj => by
    rw [n2, List.mem_filter] at hj
    obtain ⟨t, -, t2, t3⟩ := mem_span.1 hj.1
    exact i6 t j (by omega) (by omega) t3 (of_decide_eq_true hj.2)
  vc
  vc_for rd h 0 = 90 ∧ rd h 1 = 0 ∧ rd h 2 = 0 ∧ rd h 3 = i.val ∧ Bnd h 256 ∧ Bnd ks 256 ∧ (∀ m, m < 17696 ∨ 38176 ≤ m → rd ks m = rd z m) ∧
    (∀ j ∈ partners R i, rkAt ks j = derive o (pkAt z j) (.run rid (lo i j) (hi i j))) ∧
    ∀ u, u < t → u < c → seedAt ks u = derive o sv (.seed th i u)
  · exact ⟨by simp [rd_wr, sz_h], by simp [rd_wr, i1], by simp [rd_wr, i2], by simp [rd_wr, sz_h, p2], (i3.wr (by decide)).wr (by omega), i4,
      fun m hm => i5 m (by omega), rk, fun _ a => absurd a (Nat.not_lt_zero _)⟩
  · obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7, j8⟩ := inv
    vc_split
    · vc
      rw [head3 (l := 90) (by simp [sz_h]) (by simp [rd_wr, j0, j1, j2]), tail2 (by simp [sz_h]), y64 et, toList_slice, ← cut,
        cut_keep (b := z) (by omega) fun m _ _ => j6 m (by omega), hv, rd_wr_ne (by decide), rd_wr_same (by omega), j3,
        seed_pt T (hv ▸ octs (by omega) bz) _ _ (by omega)] at xof_y
      refine ⟨by simp [rd_wr, j0], by simp [rd_wr, j1], by simp [rd_wr, j2], by simp [rd_wr, j3], j4.wr (by omega), j5.splice bnd_y,
        fun m hm => by rw [rd_splice_out (by omega), j6 m hm], fun j hj => ?_, fun u u1 u2 => ?_⟩
      · have := j.isLt
        rw [← j7 j hj, rkAt, rkAt]
        exact cut_keep size_splice fun m _ _ => rd_splice_out (by omega)
      · by_cases e : u = t
        · subst e
          rw [seedAt, cut, ← toList_slice, slice_splice_same sz_y (by omega), xof_y]
        · rw [← j8 u (by omega) u2, seedAt, seedAt]
          exact cut_keep size_splice fun m _ _ => rd_splice_out (by omega)
    · vc
      exact ⟨j0, j1, j2, j3, j4, j5, j6, j7, fun u u1 u2 => j8 u (by omega) u2⟩
  · vc
    obtain ⟨-, -, -, -, -, j5, j6, j7, j8⟩ := inv
    exact ⟨sz_ks, j5, j6, j7, fun u hu => j8 u (by unfold nSeeds at hu; omega) (by unfold nSeeds at hu; omega)⟩
theorem j_runkeys.spec {o : Ops} (T : Tied O o) (R : Par) (i : Place) (rid th : Y) (sv : Bytes) (ks hd : Vec) (h : Params R i hd) (ok : R.Ok)
    (hs : R.places.Pairwise (· < ·)) (hk : ks.size = 67872 ∧ Bnd ks 256) (hr : Has hd 480 (bytesOf rid)) (ht : Has hd 544 (bytesOf th))
    (hv : Has ks 1192 sv ∧ sv.length = 64) :
    j_runkeys.Does O [] [ks, hd] fun _ out => (out 0).size = 67872 ∧ Bnd (out 0) 256 ∧
      (∀ k, k < 17696 ∨ 38176 ≤ k → rd (out 0) k = rd ks k) ∧
      (∀ j ∈ partners R i, rkAt (out 0) j = derive o (pkAt ks j) (.run rid (lo i j) (hi i j))) ∧
      ∀ c, c < nSeeds R i → seedAt (out 0) c = derive o sv (.seed th i c) :=
  runkeys_run O T R i rid th sv ks hd ks rfl h ok hs hk.1 hk.2 hr ht (hv.2 ▸ hv.1.2)
end Threshold.JPf
