import MoulinProg.PDims3
/-! The packed batch: the program for the sizes. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {T : Task} {me x : Nat} {hd : Vec} (t1' : T.m ≤ 128) (h0 : me < T.m) (hs : hd.size = 608) (hb : Bnd hd 256) (h3 : rd hd 3 = T.f)
  (h6 : rd hd 6 = T.κ) (h5 : rd hd 5 = T.K) (h7 : rd hd 7 = T.w) (h10 : rd hd 10 = me) (h8 : rd hd 7 + rd hd 8 = T.m)
  (he : word hd 280 = x) (hx : x < 2 ^ 40)
include t1' h0 hs hb h3 h6 h5 h7 h10 h8
section
include he hx
theorem pdims_z : j_pdims.Does O [] [Lang.zeros 64, hd] fun _ out => Dims T x me (out 0) := by
  have S := pdims_le T t1' hx
  have hcut : Got T x me (Lang.zeros 64) 0 := ⟨size_zeros, nofun, fun _ _ => rd_zeros⟩
  vc_start
  vc_cut Got T x me z 1
  · vc <;> first | exact hcut.put (h3) | omega
  clear hcut_0
  vc_cut Got T x me z 2
  · vc <;> first | exact hcut.put (h6) | omega
  clear hcut_0
  vc_cut Got T x me z 3
  · vc <;> first | exact hcut.put (h5) | omega
  clear hcut_0
  vc_cut Got T x me z 4
  · vc <;> first | exact hcut.put (h7) | omega
  clear hcut_0
  vc_cut Got T x me z 5
  · vc <;> first | exact hcut.put rfl | omega
  clear hcut_0
  have r4 : rd z 4 = T.w := hcut.get 4 (by decide)
  vc_cut Got T x me z 6
  · vc <;> first | exact hcut.put (by show _ = T.m; omega) | omega
  clear hcut_0 r4
  have r1 : rd z 1 = T.f := hcut.get 1 (by decide); have r2 : rd z 2 = T.κ := hcut.get 2 (by decide)
  vc_cut Got T x me z 7
  · vc <;> first | exact hcut.put (by simp only [r1, r2]; rfl) | omega
  clear hcut_0 r1 r2
  have r2 : rd z 2 = T.κ := hcut.get 2 (by decide)
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_cdiv) (cdiv_le_z _ (by omega))
  subst h_j_cdiv
  vc_cut Got T x me z 8
  · vc <;> first | exact hcut.put (by simp only [r2]; rfl) | omega
  clear hcut_0 r2
  clear this
  vc_cut Got T x me z 9
  · vc <;> first | exact hcut.put (rfl) | omega
  clear hcut_0
  have r4 : rd z 4 = T.w := hcut.get 4 (by decide)
  have bT := nKit_le (K := T.K)
  vc_cut Got T x me z 10
  · vc <;> first | exact hcut.put (by simp only [r4]; rfl) | omega
  clear hcut_0 r4
  have r3 : rd z 59 = nKit T.K := hcut.get 59 (by decide); have r2 : rd z 2 = T.κ := hcut.get 2 (by decide)
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_cdiv) (cdiv_le_z _ (by omega))
  subst h_j_cdiv
  vc_cut Got T x me z 11
  · vc <;> first | exact hcut.put (by simp only [r3, r2]; rfl) | omega
  clear hcut_0 r3 r2 bT
  clear this
  have r0 : rd z 0 = T.m := hcut.get 0 (by decide); have r1 : rd z 1 = T.f := hcut.get 1 (by decide)
  vc_cut Got T x me z 12
  · vc <;> first | exact hcut.put (by simp only [r0, r1]; rfl) | omega
  clear hcut_0 r0 r1
  have r7 : rd z 7 = T.c := hcut.get 7 (by decide); have r3 : rd z 3 = T.K := hcut.get 3 (by decide)
  vc_cut Got T x me z 13
  · vc <;> first | exact hcut.put (by simp only [r7, r3]; rfl) | omega
  clear hcut_0 r7 r3
  have r10 : rd z 7 = T.c := hcut.get 7 (by decide); have r8 : rd z 8 = T.G := hcut.get 8 (by decide)
  vc_cut Got T x me z 14
  · vc <;> first | exact hcut.put (by simp only [r10, r8]; rfl) | omega
  clear hcut_0 r10 r8
  have r3 : rd z 3 = T.K := hcut.get 3 (by decide)
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_max) (max_le_z _ _)
  subst h_j_max
  vc_cut Got T x me z 15
  · vc <;> first | exact hcut.put (by simp only [r3]; rfl) | omega
  clear hcut_0 r3
  clear this
  have r3 : rd z 3 = T.K := hcut.get 3 (by decide); have r12 : rd z 12 = T.Ka := hcut.get 12 (by decide)
  vc_cut Got T x me z 16
  · vc <;> first | exact hcut.put (by simp only [r3, r12]; rfl) | omega
  clear hcut_0 r3 r12
  have r7 : rd z 7 = T.c := hcut.get 7 (by decide); have r3 : rd z 3 = T.K := hcut.get 3 (by decide)
  have r9 : rd z 9 = T.wd := hcut.get 9 (by decide)
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_cdiv) (cdiv_le_z _ (by omega))
  subst h_j_cdiv
  vc_cut Got T x me z 17
  · vc <;> first | exact hcut.put (by simp only [r7, r3, r9]; rfl) | omega
  clear hcut_0 r7 r3 r9
  clear this
  have r7 : rd z 7 = T.c := hcut.get 7 (by decide); have r13 : rd z 13 = T.Kc := hcut.get 13 (by decide)
  have r8 : rd z 8 = T.G := hcut.get 8 (by decide); have r9 : rd z 9 = T.wd := hcut.get 9 (by decide)
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_cdiv) (cdiv_le_z _ (by omega))
  subst h_j_cdiv
  vc_cut Got T x me z 18
  · vc <;> first | exact hcut.put (by simp only [r7, r13, r8, r9]; rfl) | omega
  clear hcut_0 r7 r13 r8 r9
  clear this
  have r10 : rd z 10 = T.b := hcut.get 10 (by decide); have r8 : rd z 8 = T.G := hcut.get 8 (by decide)
  vc_cut Got T x me z 19
  · vc <;> first | exact hcut.put (by simp only [r10, r8]; rfl) | omega
  clear hcut_0 r10 r8
  have r14 : rd z 14 = T.nmx := hcut.get 14 (by decide); have r15 : rd z 15 = T.nun := hcut.get 15 (by decide)
  have r11 : rd z 11 = T.R := hcut.get 11 (by decide); have r17 : rd z 17 = PM T := hcut.get 17 (by decide)
  have r8 : rd z 8 = T.G := hcut.get 8 (by decide); have r9 : rd z 9 = T.wd := hcut.get 9 (by decide)
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_cdiv) (cdiv_le_z _ (by omega))
  subst h_j_cdiv
  vc_cut Got T x me z 20
  · vc <;> first | exact hcut.put (by simp only [r14, r15, r11, r17, r8, r9, ← st12]; rfl) | omega
  clear hcut_0 r14 r15 r11 r17 r8 r9
  clear this
  exact restB O t1' h0 hs hb h3 h6 h5 h7 h10 h8 he hx names hcut
end
/-- The same on a copy of hd with zeros at place 280. -/
theorem pdims_zero : j_pdims.Does O [] [Lang.zeros 64, splice hd 280 (Lang.zeros (slice hd 280 8).size)] fun _ out => Dims T 0 me (out 0) := by
  have z : (slice hd 280 8).size = 8 := size_slice (by omega)
  rw [z]
  have o : ∀ n, n < 280 → rd (splice hd 280 (Lang.zeros 8)) n = rd hd n := fun n h => rd_splice_out (.inl h)
  refine pdims_z O t1' h0 (size_splice.trans hs) (hb.splice (Bnd.zeros (by decide))) ((o 3 (by decide)).trans h3) ((o 6 (by decide)).trans h6)
    ((o 5 (by decide)).trans h5) ((o 7 (by decide)).trans h7) ((o 10 (by decide)).trans h10) (by rw [o 7 (by decide), o 8 (by decide), h8]) ?_ (by decide)
  have : word (splice hd 280 (Lang.zeros 8)) 280 = Num.le (List.replicate 8 0) 0 8 := le_same fun k hk => by
    rw [getD_toList, rd_splice_add (by simpa using hk) (by simp; omega), rd_zeros, Nat.zero_add, ← toList_zeros, getD_toList, rd_zeros]
  exact this
end Threshold.JPf.Pk
