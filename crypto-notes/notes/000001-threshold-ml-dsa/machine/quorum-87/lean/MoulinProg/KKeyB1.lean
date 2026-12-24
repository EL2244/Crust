import MoulinProg.KKeyAux
/-! Contract: the reply to round 3 of a key generation. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {R : Par} {i : Place} {hd px A d : Vec} {sh : Val → FP} {zz : Nat → FP} (hg : R.kind = .keygen) (hh : HdrK R i hd px A) (hd' : IsD R d)
theorem kbZero {a c : Vec} {x l n : Nat} (ha : Bnd a 256) (o : Nat) (e : x = o) (el : l = 8 * n) (h1 : x + l ≤ c.size) (h2 : x + l ≤ a.size) :
    bzero.Does O [] [slice c x l] fun _ out =>
      Only a (Lang.splice a x (out 0)) [(o, o + 8 * n)] ∧ W8 (Lang.splice a x (out 0)) o n fun _ => 0 :=
  (bzero.spec O _).mono fun _ _ h => kpPut (s := 8) (p := Fields.P) ha (by
    rw [h, size_slice h1, el]
    exact ⟨size_zeros, Bnd.zeros (by decide), Wd.zeros (fun _ _ _ => rd_zeros) (by rw [size_zeros]; omega)⟩) e (by omega)
theorem keyPairs_spec {s : Vec} {f : Nat → FP} (ba : Bnd A 256) (sa : 1795208 ≤ A.size) (sa' : A.size < 2 ^ 40) (sd : d.size = 18)
    (d4 : rd d 4 = 625320) (d5 : rd d 5 = 808096) (hs : IsP s 3128 f) : j_keyPairs.Does O [6500] [A, s, d] fun _ out =>
      KFr A (out 0) (fun u => (677320 ≤ u ∧ u < 689832) ∨ (860096 ≤ u ∧ u < 872608)) ∧ W8 (out 0) 677320 1564 (fun k => f (2 * k + 1)) ∧ W8 (out 0) 860096 1564 fun k => f (2 * k) := by
  have ss : s.size = 3128 := hs.1
  have bs : Bnd s 16291530649 := IsV.bnd hs
  vc_start
  vc_for KFr A a (fun u => (677320 ≤ u ∧ u < 689832) ∨ (860096 ≤ u ∧ u < 872608)) ∧ W8 a 677320 k (fun k => f (2 * k + 1)) ∧ W8 a 860096 k fun k => f (2 * k)
  · exact ⟨.refl ba, .nil (by omega), .nil (by omega)⟩
  · obtain ⟨i0, i1, i2⟩ := inv
    have s0 := i0.1
    have hk : k < 1564 := by omega
    vc_call kkSt1 O (hs.2 _ (by omega)) i0.2.1 (677320 + 8 * k) (by omega) (by omega) (by omega)
    obtain ⟨o1, w1⟩ := h_j_st8
    have s1 := o1.1
    vc_call kkSt1 O (hs.2 _ (by omega)) o1.2.1 (860096 + 8 * k) (by omega) (by omega) (by omega)
    obtain ⟨o2, w2⟩ := h_j_st8
    vc
    exact ⟨(i0.step o1 fun _ _ _ => by omega).step o2 fun _ _ _ => by omega,
      W8.snoc (kpKeep o2 (kpKeep o1 i1 (by omega)) (by omega)) (kpKeep o2 w1 (by omega)) rfl rfl,
      W8.snoc (kpKeep o2 (kpKeep o1 i2 (by omega)) (by omega)) w2 rfl rfl⟩
  · vc
    have e : s.size / 2 ^ 1 = 1564 := by omega
    first | exact inv | (rw [e] at inv; exact inv) | (simp only [ss] at inv; exact inv)
theorem keyTrip_spec {s : Vec} {f : Nat → FP} (ba : Bnd A 256) (sa : 1795208 ≤ A.size) (sa' : A.size < 2 ^ 40) (sd : d.size = 18)
    (d4 : rd d 4 = 625320) (d5 : rd d 5 = 808096) (d11 : rd d 11 = 1332040) (hs : IsP s 22628 f) : j_keyTrip.Does O [] [A, s, d] fun _ out =>
      KFr A (out 0) (fun u => (625320 ≤ u ∧ u < 677320) ∨ (808096 ≤ u ∧ u < 860096) ∨ (1357064 ≤ u ∧ u < 1409064)) ∧
      W8 (out 0) 625320 6500 (fun k => f (3 * k + 2)) ∧ W8 (out 0) 808096 6500 (fun k => f (3 * k) + f (3 * k + 1)) ∧
      W8 (out 0) 1357064 6500 fun k => f (3 * k) + 2 * f (3 * k + 1) + 4 * f (3 * k + 2) + -2 := by
  have ss : s.size = 22628 := hs.1
  have bs : Bnd s 16291530649 := IsV.bnd hs
  have n2 : (nat 2 : FP) = 2 := by decide +kernel
  vc_start
  vc_for KFr A a (fun u => (625320 ≤ u ∧ u < 677320) ∨ (808096 ≤ u ∧ u < 860096) ∨ (1357064 ≤ u ∧ u < 1409064)) ∧
    W8 a 625320 k (fun k => f (3 * k + 2)) ∧ W8 a 808096 k (fun k => f (3 * k) + f (3 * k + 1)) ∧
    W8 a 1357064 k fun k => f (3 * k) + 2 * f (3 * k + 1) + 4 * f (3 * k + 2) + -2
  · exact ⟨.refl ba, .nil (by omega), .nil (by omega), .nil (by omega)⟩
  · obtain ⟨i0, i1, i2, i3⟩ := inv
    have s0 := i0.1
    have hk : k < 6500 := by omega
    have r0 : rd s (3 * k) = (f (3 * k)).val := hs.2 _ (by omega)
    have r1 : rd s (3 * k + 1) = (f (3 * k + 1)).val := hs.2 _ (by omega)
    have r2 : rd s (3 * k + 2) = (f (3 * k + 2)).val := hs.2 _ (by omega)
    vc_call j_add.spec (p := Fields.P) O _ _ Md.P (r0 ▸ val_lt _) (r1 ▸ val_lt _)
    obtain ⟨u1, u2⟩ := h_j_add
    rw [r0, r1, nat_val, nat_val] at u2
    vc_call j_add.spec (p := Fields.P) O _ _ Md.P (r2 ▸ val_lt _) (r2 ▸ val_lt _)
    obtain ⟨v1, v2⟩ := h_j_add
    rw [r2, nat_val] at v2
    vc_call kkSt1 O r2 i0.2.1 (625320 + 8 * k) (by omega) (by omega) (by omega)
    obtain ⟨o1, w1⟩ := h_j_st8
    have s1 := o1.1
    vc_call kkSt1 O (nat_eq u1 u2) o1.2.1 (808096 + 8 * k) (by omega) (by omega) (by omega)
    obtain ⟨o2, w2⟩ := h_j_st8
    have s2 := o2.1
    vc_call j_add.spec (p := Fields.P) O _ _ Md.P u1 (r1 ▸ val_lt _)
    obtain ⟨b1, b2⟩ := h_j_add
    rw [r1, nat_val] at b2
    vc_call j_add.spec (p := Fields.P) O _ _ Md.P v1 v1
    obtain ⟨c1, c2⟩ := h_j_add
    vc_call j_add.spec (p := Fields.P) O _ _ Md.P b1 c1
    obtain ⟨e1, e2⟩ := h_j_add
    vc_call j_sub.spec (p := Fields.P) O _ _ Md.P e1 (by decide)
    obtain ⟨g1, g2⟩ := h_j_sub
    vc_call kkSt1 O (v := f (3 * k) + 2 * f (3 * k + 1) + 4 * f (3 * k + 2) + -2) (nat_eq g1 (by rw [g2, e2, b2, c2, u2, v2, n2]; grind))
      o2.2.1 (1357064 + 8 * k) (by omega) (by omega) (by omega)
    obtain ⟨o3, w3⟩ := h_j_st8
    vc
    exact ⟨((i0.step o1 fun _ _ _ => by omega).step o2 fun _ _ _ => by omega).step o3 fun _ _ _ => by omega,
      W8.snoc (kpKeep o3 (kpKeep o2 (kpKeep o1 i1 (by omega)) (by omega)) (by omega)) (kpKeep o3 (kpKeep o2 w1 (by omega)) (by omega)) rfl rfl,
      W8.snoc (kpKeep o3 (kpKeep o2 (kpKeep o1 i2 (by omega)) (by omega)) (by omega)) (kpKeep o3 w2 (by omega)) rfl rfl,
      W8.snoc (kpKeep o3 (kpKeep o2 (kpKeep o1 i3 (by omega)) (by omega)) (by omega)) w3 rfl rfl⟩
  · vc
    exact inv
include hg hh hd'
theorem key4_spec {r : Vec} (hr : Roots r 22628 zz) (br : Bnd r 256) (hA : W8 A (oA R) 22628 fun n => sh (.inl n)) :
    j_key4.Does O [] [A, r, d] fun _ out => Only A (out 0) [(oX R, oC R)] ∧ W8 (out 0) (oZ R) 22628 zz ∧
      W8 (out 0) (oZ R + 181024) 6500 (fun _ => 0) ∧ W8 (out 0) (oN R) 3128 (fun t => bitV sh zz (19500 + t)) ∧
      W8 (out 0) (oX R) 8064 (fun n => (fac4 sh zz n).1) ∧ W8 (out 0) (oY R) 8064 (fun n => (fac4 sh zz n).2) ∧
      W8 (out 0) (oN R + 25024) 6500 (tritV sh zz) := by
  obtain ⟨n0, n1, n3, n4, n5, n6, n11, n7, sa, sa', ba⟩ := keyNums hg hh
  obtain ⟨sd, d0, d1, d3, d4, d5, d6, d11⟩ := keyD hd'
  rw [n0] at d0; rw [n1] at d1; rw [n3] at d3; rw [n4] at d4; rw [n5] at d5; rw [n6] at d6; rw [n11] at d11
  vc_start
  vc_call bits_spec O (sh := sh) (m := 22628) ba sa' sd hr br (by decide) (W8.cast hA (by omega)) (by omega) size_zeros (by decide) (by decide)
  obtain ⟨hs, o1, w1⟩ := h_j_bits
  rw [d6] at o1 w1
  have s1 := o1.1
  vc_call keyTrip_spec O o1.2.1 (by omega) (by omega) sd d4 d5 d11 hs
  obtain ⟨f1, x1, y1, t1⟩ := h_j_keyTrip
  have s1' := f1.1
  vc_call keyPairs_spec O f1.2.1 (by omega) (by omega) sd d4 d5 (IsV.slice hs (o := 19500) (m := 3128) (by omega))
  obtain ⟨f2, x2, y2⟩ := h_j_keyPairs
  have s2 := f2.1
  vc_call kkSt O (IsV.slice hs (o := 19500) (m := 3128) (by omega)) f2.2.1 1332040 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o3, w3⟩ := h_j_st
  have s3 := o3.1
  vc_call kbZero O (n := 6500) o3.2.1 1171896 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o4, w4⟩ := h_bzero
  vc
  have F : KFr A _ fun u => 625320 ≤ u ∧ u < 1413128 :=
    have F1 := (KFr.refl (S := fun u => 625320 ≤ u ∧ u < 1413128) ba).step o1 fun _ _ _ => by omega
    have F1 : KFr A _ fun u => 625320 ≤ u ∧ u < 1413128 := ⟨s1'.trans F1.1, f1.2.1, fun u hu => (f1.2.2 u (by omega)).trans (F1.2.2 u hu)⟩
    have F2 : KFr A _ fun u => 625320 ≤ u ∧ u < 1413128 := ⟨s2.trans F1.1, f2.2.1, fun u hu => (f2.2.2 u (by omega)).trans (F1.2.2 u hu)⟩
    (F2.step o3 fun _ _ _ => by omega).step o4 fun _ _ _ => by omega
  refine ⟨F.only fun n hn => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn
      omega, ?_, w4.cast (by omega), ?_, ?_, ?_, ?_⟩
  · exact W8.cast (Wd.congr (s := 8) (kpKeep o4 (kpKeep o3 (f2.w (f1.w w1 fun _ _ _ => by omega) fun _ _ _ => by omega) (by omega)) (by omega)) fun k _ => by rw [Nat.zero_add]) (by omega)
  · exact W8.cast (Wd.congr (s := 8) (kpKeep o4 w3 (by omega)) fun k _ => by rw [Nat.zero_add]) (by omega)
  · exact W8.cast (W8.cat (n := 6500) (m := 1564) (kpKeep o4 (kpKeep o3 (f2.w x1 fun _ _ _ => by omega) (by omega)) (by omega))
      (kpKeep o4 (kpKeep o3 x2 (by omega)) (by omega)) (by omega) (fun j hj => by simp only [fac4, if_pos hj, Nat.zero_add])
      fun j hj => by simp only [fac4, if_neg (show ¬ 6500 + j < 6500 by omega), Nat.add_sub_cancel_left, Nat.zero_add]) (by omega)
  · exact W8.cast (W8.cat (n := 6500) (m := 1564) (kpKeep o4 (kpKeep o3 (f2.w y1 fun _ _ _ => by omega) (by omega)) (by omega))
      (kpKeep o4 (kpKeep o3 y2 (by omega)) (by omega)) (by omega) (fun j hj => by simp only [fac4, if_pos hj, Nat.zero_add])
      fun j hj => by simp only [fac4, if_neg (show ¬ 6500 + j < 6500 by omega), Nat.add_sub_cancel_left, Nat.zero_add]) (by omega)
  · exact W8.cast (Wd.congr (s := 8) (kpKeep o4 (kpKeep o3 (f2.w t1 fun _ _ _ => by omega) (by omega)) (by omega))
      fun k _ => by simp only [tritV, Nat.zero_add]) (by omega)
end Threshold.JPf
