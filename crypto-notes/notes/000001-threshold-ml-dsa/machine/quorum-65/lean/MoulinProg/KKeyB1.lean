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
theorem keyPairs_spec {s : Vec} {f : Nat → FP} (ba : Bnd A 256) (sa : 1693128 ≤ A.size) (sa' : A.size < 2 ^ 40) (sd : d.size = 18)
    (d4 : rd d 4 = 567816) (d5 : rd d 5 = 745392) (hs : IsP s 18728 f) : j_keyPairs.Does O [0] [A, s, d] fun _ out =>
      KFr A (out 0) (fun u => 567816 ≤ u ∧ u < 922968) ∧ W8 (out 0) 567816 9364 (fun k => f (2 * k + 1)) ∧ W8 (out 0) 745392 9364 fun k => f (2 * k) := by
  have ss : s.size = 18728 := hs.1
  have bs : Bnd s 16291530649 := IsV.bnd hs
  vc_start
  vc_for KFr A a (fun u => 567816 ≤ u ∧ u < 922968) ∧ W8 a 567816 k (fun k => f (2 * k + 1)) ∧ W8 a 745392 k fun k => f (2 * k)
  · exact ⟨.refl ba, .nil (by omega), .nil (by omega)⟩
  · obtain ⟨i0, i1, i2⟩ := inv
    have s0 := i0.1
    have hk : k < 9364 := by omega
    vc_call kkSt1 O (hs.2 _ (by omega)) i0.2.1 (567816 + 8 * k) (by omega) (by omega) (by omega)
    obtain ⟨o1, w1⟩ := h_j_st8
    have s1 := o1.1
    vc_call kkSt1 O (hs.2 _ (by omega)) o1.2.1 (745392 + 8 * k) (by omega) (by omega) (by omega)
    obtain ⟨o2, w2⟩ := h_j_st8
    vc
    exact ⟨(i0.step o1 fun _ _ _ => by omega).step o2 fun _ _ _ => by omega,
      W8.snoc (kpKeep o2 (kpKeep o1 i1 (by omega)) (by omega)) (kpKeep o2 w1 (by omega)) rfl rfl,
      W8.snoc (kpKeep o2 (kpKeep o1 i2 (by omega)) (by omega)) w2 rfl rfl⟩
  · vc
    have e : s.size / 2 ^ 1 = 9364 := by omega
    first | exact inv | (rw [e] at inv; exact inv) | (simp only [ss] at inv; exact inv)
include hg hh hd'
theorem key4_spec {r : Vec} (hr : Roots r 18728 zz) (br : Bnd r 256) (hA : W8 A (oA R) 18728 fun n => sh (.inl n)) :
    j_key4.Does O [] [A, r, d] fun _ out => Only A (out 0) [(oX R, oC R)] ∧ W8 (out 0) (oZ R) 18728 zz ∧
      W8 (out 0) (oZ R + 149824) 7800 (fun _ => 0) ∧ W8 (out 0) (oN R) 3128 (fun t => bitV sh zz (15600 + t)) ∧
      W8 (out 0) (oX R) 9364 (fun n => bitV sh zz (2 * n + 1)) ∧ W8 (out 0) (oY R) 9364 fun n => bitV sh zz (2 * n) := by
  obtain ⟨n0, n1, n3, n4, n5, n6, n11, n7, sa, sa', ba⟩ := keyNums hg hh
  obtain ⟨sd, d0, d1, d3, d4, d5, d6, d11⟩ := keyD hd'
  rw [n0] at d0; rw [n1] at d1; rw [n3] at d3; rw [n4] at d4; rw [n5] at d5; rw [n6] at d6; rw [n11] at d11
  vc_start
  vc_call bits_spec O (sh := sh) (m := 18728) ba sa' sd hr br (by decide) (W8.cast hA (by omega)) (by omega) size_zeros (by decide) (by decide)
  obtain ⟨hs, o1, w1⟩ := h_j_bits
  rw [d6] at o1 w1
  have s1 := o1.1
  vc_call keyPairs_spec O o1.2.1 (by omega) (by omega) sd d4 d5 hs
  obtain ⟨f2, x2, y2⟩ := h_j_keyPairs
  have s2 := f2.1
  vc_call kkSt O (IsV.slice hs (o := 15600) (m := 3128) (by omega)) f2.2.1 1235144 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o3, w3⟩ := h_j_st
  have s3 := o3.1
  vc_call kbZero O (n := 7800) o3.2.1 1072792 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o4, w4⟩ := h_bzero
  vc
  have F : KFr A _ fun u => 567816 ≤ u ∧ u < 1316232 :=
    have F1 := (KFr.refl (S := fun u => 567816 ≤ u ∧ u < 1316232) ba).step o1 fun _ _ _ => by omega
    have F2 : KFr A _ fun u => 567816 ≤ u ∧ u < 1316232 := ⟨s2.trans F1.1, f2.2.1, fun u hu => (f2.2.2 u (by omega)).trans (F1.2.2 u hu)⟩
    (F2.step o3 fun _ _ _ => by omega).step o4 fun _ _ _ => by omega
  refine ⟨F.only fun n hn => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn
      omega, ?_, w4.cast (by omega), ?_, ?_, ?_⟩
  · exact W8.cast (Wd.congr (s := 8) (kpKeep o4 (kpKeep o3 (f2.w w1 fun _ _ _ => by omega) (by omega)) (by omega)) fun k _ => by rw [Nat.zero_add]) (by omega)
  · exact W8.cast (Wd.congr (s := 8) (kpKeep o4 w3 (by omega)) fun k _ => by rw [Nat.zero_add]) (by omega)
  · exact W8.cast (Wd.congr (s := 8) (kpKeep o4 (kpKeep o3 x2 (by omega)) (by omega)) fun k _ => by rw [Nat.zero_add]) (by omega)
  · exact W8.cast (Wd.congr (s := 8) (kpKeep o4 (kpKeep o3 y2 (by omega)) (by omega)) fun k _ => by rw [Nat.zero_add]) (by omega)
end Threshold.JPf
