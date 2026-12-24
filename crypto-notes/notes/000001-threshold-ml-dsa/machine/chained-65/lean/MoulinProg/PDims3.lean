import MoulinProg.PDims2
/-! The packed batch: the program for the sizes, middle part. -/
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
theorem restC {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 : Nat} {tr : Events} {z : Vec} (names : Names j_pdims.head)
    (hcut : Got T x me z 34) : Rest O 42 [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] z hd T x me tr := by
  have S := pdims_le T t1' hx
  unfold Rest
  have r18 : rd z 18 = T.n0 := hcut.get 18 (by decide); have r9 : rd z 9 = T.wd := hcut.get 9 (by decide)
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_cdiv) (cdiv_le_z _ (by omega))
  subst h_j_cdiv
  vc_cut Got T x me z 35
  · vc <;> first | exact hcut.put (by simp only [r18, r9]; rfl) | omega
  clear hcut_0 r18 r9
  clear this
  have r19 : rd z 19 = T.n1 := hcut.get 19 (by decide); have r9 : rd z 9 = T.wd := hcut.get 9 (by decide)
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_cdiv) (cdiv_le_z _ (by omega))
  subst h_j_cdiv
  vc_cut Got T x me z 36
  · vc <;> first | exact hcut.put (by simp only [r19, r9]; rfl) | omega
  clear hcut_0 r19 r9
  clear this
  have r20 : rd z 20 = T.n2 := hcut.get 20 (by decide); have r9 : rd z 9 = T.wd := hcut.get 9 (by decide)
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_cdiv) (cdiv_le_z _ (by omega))
  subst h_j_cdiv
  vc_cut Got T x me z 37
  · vc <;> first | exact hcut.put (by simp only [r20, r9]; rfl) | omega
  clear hcut_0 r20 r9
  clear this
  have r32 : rd z 32 = a0 T := hcut.get 32 (by decide); have r0 : rd z 0 = T.m := hcut.get 0 (by decide)
  have r6 : rd z 6 = T.fb := hcut.get 6 (by decide); have r33 : rd z 33 = a1 T := hcut.get 33 (by decide)
  have r4 : rd z 4 = T.w := hcut.get 4 (by decide); have r1 : rd z 1 = T.f := hcut.get 1 (by decide)
  have r16 : rd z 16 = nD T := hcut.get 16 (by decide); have r2 : rd z 2 = T.κ := hcut.get 2 (by decide)
  vc_cut Got T x me z 38
  · vc <;> first | exact hcut.put (by simp only [r32, r0, r6, r33, r4, r1, r16, r2]; rfl) | omega
  clear hcut_0 r32 r0 r6 r33 r4 r1 r16 r2
  have r34 : rd z 34 = a2 T := hcut.get 34 (by decide); have r4 : rd z 4 = T.w := hcut.get 4 (by decide)
  have r1 : rd z 1 = T.f := hcut.get 1 (by decide)
  vc_cut Got T x me z 39
  · vc <;> first | exact hcut.put (by simp only [r34, r4, r1]; rfl) | omega
  clear hcut_0 r34 r4 r1
  vc_step
  vc_cut Got T x me z 40
  · vc <;> first | exact hcut.put (h_load64.1.trans ((le_slice_zero (Nat.le_refl _)).trans he)) | omega
  clear hcut_0
  have r35 : rd z 35 = x := hcut.get 35 (by decide); have r25 : rd z 25 = nS T := hcut.get 25 (by decide)
  vc_cut Got T x me z 41
  · vc <;> first | exact hcut.put (by simp only [r35, r25]; rfl) | omega
  clear hcut_0 r35 r25
  have r36 : rd z 36 = xB T x := hcut.get 36 (by decide); have r27 : rd z 27 = nW T := hcut.get 27 (by decide)
  vc_cut Got T x me z 42
  · vc <;> first | exact hcut.put (by simp only [r36, r27]; rfl) | omega
  clear hcut_0 r36 r27
  exact restD O t1' h0 hs hb h3 h6 h5 h7 h10 h8 he hx names hcut
theorem restB {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 : Nat} {tr : Events} {z : Vec} (names : Names j_pdims.head)
    (hcut : Got T x me z 20) : Rest O 26 [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] z hd T x me tr := by
  have S := pdims_le T t1' hx
  unfold Rest
  vc_cut Got T x me z 21
  · vc <;> first | exact hcut.put (rfl) | omega
  clear hcut_0
  vc_cut Got T x me z 22
  · vc <;> first | exact hcut.put T.M1_eq.symm | omega
  clear hcut_0
  have r8 : rd z 8 = T.G := hcut.get 8 (by decide); have r7 : rd z 7 = T.c := hcut.get 7 (by decide)
  vc_step
  have em : max (17057 * rd z 7 + 5058 * rd z 8 + 1) 235224 = T.M :=
    congrArg (max · 235224) (show _ = 17056 * T.c + 5058 * T.G + T.c + 1 by rw [r7, r8]; clear S; generalize T.c = c; generalize T.G = g; omega)
  have bM := (T.M_le t1').2
  rw [em] at h_j_max
  subst h_j_max
  vc_step
  have := Nat.le_trans (Nat.le_of_eq h_j_cdiv) (cdiv_le_z _ (by omega))
  subst h_j_cdiv
  vc_cut Got T x me z 23
  · vc <;> first | exact hcut.put (show _ = T.M2 by unfold Task.M2 Index.m2 Index.m1; exact Eq.refl (Index.cdiv T.M 972)) | omega
  clear hcut_0 r8 r7 em bM
  clear this
  have r9 : rd z 9 = T.wd := hcut.get 9 (by decide); have r14 : rd z 14 = T.nmx := hcut.get 14 (by decide)
  have r11 : rd z 11 = T.R := hcut.get 11 (by decide); have r17 : rd z 17 = PM T := hcut.get 17 (by decide)
  vc_cut Got T x me z 24
  · vc <;> first | exact hcut.put (by simp only [r9, r14, r11, r17]; rfl) | omega
  clear hcut_0 r9 r14 r11 r17
  have r9 : rd z 9 = T.wd := hcut.get 9 (by decide); have r2 : rd z 2 = T.κ := hcut.get 2 (by decide)
  have r15 : rd z 15 = T.nun := hcut.get 15 (by decide)
  vc_cut Got T x me z 25
  · vc <;> first | exact hcut.put (by simp only [r9, r2, r15]; rfl) | omega
  clear hcut_0 r9 r2 r15
  have r28 : rd z 28 = oS T := hcut.get 28 (by decide)
  vc_cut Got T x me z 26
  · vc <;> first | exact hcut.put (by simp only [r28]; rfl) | omega
  clear hcut_0 r28
  have r29 : rd z 29 = oU T := hcut.get 29 (by decide); have r3 : rd z 3 = T.K := hcut.get 3 (by decide)
  have r22 : rd z 22 = T.M1 := hcut.get 22 (by decide); have r23 : rd z 23 = T.M2 := hcut.get 23 (by decide)
  have r60 : rd z 60 = nExt T.K T.w := hcut.get 60 (by decide)
  have bX := nExt_le (K := T.K) (w := T.w) (by omega)
  vc_cut Got T x me z 27
  · vc <;> first | exact hcut.put (by show _ = T.n1; simp only [Task.n1, r29, r3, r22, r23, r60, oU, oS]; omega) | omega
  clear hcut_0 r29 r3 r22 r23 r60 bX
  have r13 : rd z 13 = T.Kc := hcut.get 13 (by decide)
  vc_cut Got T x me z 28
  · vc <;> first | exact hcut.put (by simp only [r13]; rfl) | omega
  clear hcut_0 r13
  have r18 : rd z 18 = T.n0 := hcut.get 18 (by decide)
  vc_cut Got T x me z 29
  · vc <;> first | exact hcut.put (by simp only [r18]; rfl) | omega
  clear hcut_0 r18
  have r24 : rd z 24 = base T := hcut.get 24 (by decide); have r11 : rd z 11 = T.R := hcut.get 11 (by decide)
  have r10 : rd z 10 = T.b := hcut.get 10 (by decide); have r17 : rd z 17 = PM T := hcut.get 17 (by decide)
  vc_cut Got T x me z 30
  · vc <;> first | exact hcut.put (by simp only [r24, r11, r10, r17]; rfl) | omega
  clear hcut_0 r24 r11 r10 r17
  have r19 : rd z 19 = T.n1 := hcut.get 19 (by decide)
  vc_cut Got T x me z 31
  · vc <;> first | exact hcut.put (by simp only [r19]; rfl) | omega
  clear hcut_0 r19
  have r26 : rd z 26 = baseW T := hcut.get 26 (by decide); have r2 : rd z 2 = T.κ := hcut.get 2 (by decide)
  have r10 : rd z 10 = T.b := hcut.get 10 (by decide)
  vc_cut Got T x me z 32
  · vc <;> first | exact hcut.put (by simp only [r26, r2, r10]; rfl) | omega
  clear hcut_0 r26 r2 r10
  have r10 : rd z 10 = T.b := hcut.get 10 (by decide); have r8 : rd z 8 = T.G := hcut.get 8 (by decide)
  vc_cut Got T x me z 33
  · vc <;> first | exact hcut.put (by simp only [r10, r8]; rfl) | omega
  clear hcut_0 r10 r8
  have r10 : rd z 10 = T.b := hcut.get 10 (by decide); have r8 : rd z 8 = T.G := hcut.get 8 (by decide)
  vc_cut Got T x me z 34
  · vc <;> first | exact hcut.put (by simp only [r10, r8]; rfl) | omega
  clear hcut_0 r10 r8
  exact restC O t1' h0 hs hb h3 h6 h5 h7 h10 h8 he hx names hcut
end
end Threshold.JPf.Pk
