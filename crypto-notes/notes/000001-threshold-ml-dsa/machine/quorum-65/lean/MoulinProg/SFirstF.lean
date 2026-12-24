import MoulinProg.SFirstA
import MoulinProg.SFirstE
import MoulinProg.SStartCode
import Kem.Facts
import MoulinProg.SCasesA
/-! The parts of the entry first. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
variable {o : Ops} {W : Num → Com} {U : Setup} {P : SP} {pub sec : Vec}

theorem cut_congr {a b : Vec} {x n : Nat} (hs : a.size = b.size) (h : ∀ k, x ≤ k → k < x + n → rd a k = rd b k) : cut a.toList x n = cut b.toList x n := by
  rw [cut, cut, ← toList_slice, ← toList_slice, slice_congr hs fun j hj => h _ (by omega) (by omega)]
theorem newKeys_of {inp : Bytes} {ks k1 k2 k3 got : Vec} (hh : Hello U P pub sec) (ek : ks = ksOf sec) (zs : 75048 ≤ sec.size)
    (nd : (P.cts.map (·.1)).Nodup) (pp : ∀ j ∈ partners (U.par P.hd) P.i, j ∈ (U.par P.hd).places) (ns : nSeeds (U.par P.hd) P.i ≤ 64)
    (hg : ∀ n, n < P.cts.length → cut got.toList (1088 * n) 1088 = gotOf U P inp n)
    (a : k1.size = 75048 ∧ Bnd k1 256 ∧ (∀ k, k < 1320 ∨ 17704 ≤ k → rd k1 k = rd ks k) ∧ (∀ j, j ∉ P.cts.map (·.1) → pkAt k1 j = pkAt ks j) ∧
      ∀ (n : Nat) x, P.cts[n]? = some x → pkAt k1 x.1 = newKey o P x (cut got.toList (1088 * n) 1088))
    (b : k2.size = 75048 ∧ Bnd k2 256 ∧ (∀ k, k < 17704 ∨ 38184 ≤ k → rd k2 k = rd k1 k) ∧
      (∀ j ∈ partners (U.par P.hd) P.i, rkAt k2 j = derive o (pkAt k1 j) (.run (ridOf o U P inp) (lo P.i j) (hi P.i j))) ∧
      ∀ c, c < nSeeds (U.par P.hd) P.i → seedAt k2 c = derive o P.sv (.seed (th1 o U P inp) P.i c))
    (c : k3.size = 75048 ∧ Bnd k3 256 ∧ ∀ k, k = 1184 ∨ (P.hd.kind = .keygen ∧ 1192 ≤ k ∧ k < 1256) ∨ (1320 ≤ k ∧ k < 38184) ∨ 46376 ≤ k → rd k3 k = rd k2 k)
    (z : Nil k3 0 1184 ∧ Nil k3 38184 46376) :
    NewKeys o U P inp sec k3 := by
  have s : ∀ k, k < 75048 → rd ks k = rd sec k := fun k hk => by rw [ek, ksOf, rd_slice_lt hk, Nat.zero_add]
  have pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → pkAt k1 j = newPk o U P inp j := fun j hj ne => by
    by_cases m : j ∈ P.cts.map (·.1)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
      rw [a.2.2.2.2 n x hn, newPk_at nd hn, hg n (List.getElem?_eq_some_iff.1 hn).1]
    · rw [a.2.2.2.1 j m, newPk_off m, ek]
      exact hh.pk j hj ne (hh.cts.1 ▸ m)
  have v := hh.sv.2
  refine ⟨⟨c.1, c.2.1⟩, fun k hk => by rw [c.2.2 k (by omega), b.2.2.1 k (by omega), a.2.2.1 k (by omega), s k (by omega)],
    fun u => hh.sv.1.moved (by omega) fun k hk => by
      rw [c.2.2 _ (.inr (.inl ⟨u, by omega, by omega⟩)), b.2.2.1 _ (by omega), a.2.2.1 _ (by omega), s _ (by omega)],
    fun j hj ne => ?_, fun j hj => ?_, fun n hn => ?_, z⟩
  · have := j.isLt
    rw [← pk j hj ne]
    exact cut_congr (by omega) fun k x y => by rw [c.2.2 k (by omega), b.2.2.1 k (by omega)]
  · have := j.isLt
    rw [newRk, ← pk j (pp j hj) (partner_ne hj), ← b.2.2.2.1 j hj]
    exact cut_congr (by omega) fun k x y => c.2.2 k (by omega)
  · rw [← b.2.2.2.2 n hn]
    exact cut_congr (by omega) fun k x y => c.2.2 k (by omega)

theorem kind_one {R : Par} : kindOf R = 1 ↔ R.kind = .keygen := by
  unfold kindOf; split
  · simp [*]
  · split <;> simp [*]
  · simp [*]
theorem rekey_spec (T : Tied O o) (inp : Bytes) (ks hd ek cx mine got ft : Vec) (a : Adm W U P) (hh : Hello U P pub sec) (e : ks = ksOf sec)
    (zs : 75048 ≤ sec.size) (bs : Bnd sec 256) (zp : 104704 ≤ pub.size) (bp : Bnd pub 256) (h : Params (U.par P.hd) P.i hd) (he : ek = slice pub 7168 1184)
    (hr : Has hd 480 (bytesOf (ridOf o U P inp))) (ht : Has hd 544 (bytesOf (th1 o U P inp)))
    (hc : cx.size = 65 ∧ cx.toList = cxBytes (cxOf o P))
    (hf : ft.size = 2 ∧ rd ft 0 + rd ft 1 ≤ (U.par P.hd).places.length ∧ keyPlaces (U.par P.hd) P.i = (span (U.par P.hd) (rd ft 0) (rd ft 1)).filter (· ≠ P.i))
    (hm : mine.size = 1088 * P.cts.length ∧ got.size = 1088 * P.cts.length ∧ Bnd mine 256 ∧ Bnd got 256)
    (hx : ∀ (n : Nat) x, P.cts[n]? = some x → Has mine (1088 * n) x.2.1)
    (hg : ∀ n, n < P.cts.length → cut got.toList (1088 * n) 1088 = gotOf U P inp n) :
    j_rekey.Does O [] [ks, hd, ek, cx, mine, got, ft] fun _ out => NewKeys o U P inp sec (out 0) := by
  have sk : ks.size = 75048 := by rw [e]; exact size_slice (by omega)
  have bk : Bnd ks 256 := by rw [e]; exact bs.slice
  have s : ∀ k, k < 75048 → rd ks k = rd sec k := fun k hk => by rw [e, ksOf, rd_slice_lt hk, Nat.zero_add]
  have n1 : (U.par P.hd).places.Nodup := a.sorted.imp fun h => Fin.ne_of_lt h
  have nd : (P.cts.map (·.1)).Nodup := by
    rw [hh.cts.1, hf.2.2]; exact ((n1.sublist (List.drop_sublist ..)).sublist (List.take_sublist ..)).sublist List.filter_sublist
  have pp : ∀ j ∈ partners (U.par P.hd) P.i, j ∈ (U.par P.hd).places := fun j hj => by
    have := (List.mem_filter.1 hj).1
    split at this
    · exact this
    · refine List.mem_append_left _ ?_
      unfold Par.D at this
      split at this
      · exact this
      · exact List.mem_of_mem_take this
  have ns : nSeeds (U.par P.hd) P.i ≤ 64 := by
    unfold nSeeds; split
    · next d => exact Al.nPairs_le a.ok d.1
    · omega
  have dk : P.dk = (slice ks 0 1152).toList ++ ek.toList ++ Kem.H ek.toList ++ (slice ks 1152 32).toList := by
    obtain ⟨seed, o1, o2, o3, o4⟩ := hh.dk
    have l1 := Kem.length_secret seed
    have l2 := Kem.length_ek seed
    have l3 := Kem.length_H (Kem.keyGen seed).1
    have d := Kem.dk_eq seed
    have t1 : P.dk.take 1152 = Kem.secret seed := by rw [o2, d, List.append_assoc, List.append_assoc, List.take_left' l1]
    have t2 : P.dk.drop 2368 = seed.drop 32 := by rw [o2, d, List.drop_left' (by simp; omega)]
    have l4 : (seed.drop 32).length = 32 := by rw [List.length_drop, o1.1]
    rw [t1, t2, Has.append, l1] at o4
    have u1 := (o4.1.moved (b := ks) (y := 0) (by omega) fun k hk => s _ (by omega)).slice
    have u2 := (o4.2.moved (b := ks) (y := 1152) (by omega) fun k hk => s _ (by omega)).slice
    have u3 := o3.slice
    rw [l1] at u1; rw [l4] at u2; rw [l2, ← he] at u3
    rw [u1, u2, u3, o2, d]
  have sz := h.size
  have bh := h.bnd
  have k1 := h.par.1
  have se : ek.size = 1184 := by rw [he]; exact size_slice (by omega)
  vc_start
  vc_call (j_pairs.spec O T (U.par P.hd) P.i (cxOf o P) P.dk P.cts _ _ _ _ _ _ _ h a.sorted ⟨sk, bk⟩ ⟨se, by rw [he]; exact bp.slice⟩
    ⟨hc.1, hc.2, fun d e => by unfold cxOf at e; split at e; cases e; exact a.task.2.2.2.1; cases e⟩ dk ⟨hf.1, hf.2.1, hh.cts.1.trans hf.2.2⟩ hm
    fun n x hn => ⟨(hh.cts.2 n x hn).1, (hh.cts.2 n x hn).2.1, hx n x hn, (hh.cts.2 n x hn).2.2.2.moved
      (by have := (hh.cts.2 n x hn).2.1; have := x.1.isLt; omega) fun k hk => s _ (by have := (hh.cts.2 n x hn).2.1; have := x.1.isLt; omega)⟩)
  have A := h_j_pairs
  vc_call (j_runkeys.spec O T (U.par P.hd) P.i (ridOf o U P inp) (th1 o U P inp) P.sv _ _ h a.ok a.sorted ⟨A.1, A.2.1⟩ hr ht
    ⟨hh.sv.1.moved (by have := hh.sv.2; omega) fun k hk => by have := hh.sv.2; rw [A.2.2.1 _ (by omega), s _ (by omega)], hh.sv.2⟩)
  have B := h_j_runkeys
  vc
  · refine newKeys_of hh e zs nd pp ns hg A B ⟨by simp [B.1], Bnd.splice (Bnd.splice (Bnd.splice B.2.1 (.zeros (by decide))) (.zeros (by decide))) (.zeros (by decide)),
      fun k hk => ?_⟩ ⟨fun k x y => ?_, fun k x y => ?_⟩
    rotate_left
    · rw [rd_splice_out, rd_splice_out, rd_splice_in, rd_zeros] <;> (try simp only [size_zeros, size_slice_eq, size_splice, B.1]) <;> omega
    · rw [rd_splice_out, rd_splice_in, rd_zeros] <;> (try simp only [size_zeros, size_slice_eq, size_splice, B.1]) <;> omega
    have : P.hd.kind ≠ .keygen := fun u => hc (k1.trans (kind_one.2 u))
    simp only [this, false_and, false_or] at hk
    rw [rd_splice_out, rd_splice_out, rd_splice_out] <;> simp only [size_zeros, size_slice_eq, size_splice, B.1] <;> omega
  · refine newKeys_of hh e zs nd pp ns hg A B ⟨by simp [B.1], Bnd.splice (Bnd.splice B.2.1 (.zeros (by decide))) (.zeros (by decide)), fun k hk => ?_⟩ ⟨fun k x y => ?_, fun k x y => ?_⟩
    rotate_left
    · rw [rd_splice_out, rd_splice_in, rd_zeros] <;> (try simp only [size_zeros, size_slice_eq, size_splice, B.1]) <;> omega
    · rw [rd_splice_in, rd_zeros] <;> (try simp only [size_zeros, size_slice_eq, size_splice, B.1]) <;> omega
    rw [rd_splice_out, rd_splice_out] <;> simp only [size_zeros, size_slice_eq, size_splice, B.1] <;> omega

end Threshold.JPf
