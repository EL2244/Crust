import MoulinProg.KKeyAux
/-! Contract: the reply to round 4 of a key generation. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {R : Par} {i : Place} {hd px A d : Vec} {sh : Val → FP} {zz : Nat → FP} (hg : R.kind = .keygen) (hh : HdrK R i hd px A) (hd' : IsD R d)
theorem kbSum (n : Nat) (f : Nat → FP) : lsum (List.range n) f = Sig.sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lsum_range_succ, ih, Sig.sumTo_succ]
theorem kbOm : om = omL := rfl
theorem kbSlot (k : Nat) (f : Nat → FP) : slotL k f = slotV k f := by rw [slotL, slotV, kbSum, kbOm]
theorem keyS_spec {s g : Vec} (ba : Bnd A 256) (sa : 1336624 ≤ A.size) (sa' : A.size < 2 ^ 40) (sd : d.size = 18) (d4 : rd d 4 = 446768)
    (d5 : rd d 5 = 624344) (ss : s.size = 2816) (hG : Is g 5632 (pairK zz)) (hx : W8 A 446768 7800 fun n => bitV sh zz (2 * n + 1))
    (hy : W8 A 624344 7800 fun n => bitV sh zz (2 * n)) : j_keyS.Does O [] [s, A, g, d] fun _ out => IsP (out 0) 2816 (sK sh zz) := by
  have sg : g.size = 5632 := hG.1
  have lt : ∀ n, pairK zz n < 7800 := fun n => pairNo_lt _ n
  vc_start
  vc_for Fill s s₀ (fun t => (sK sh zz t).val) i
  · exact Fill.start
  · have e0 : rd g (2 * i) = pairK zz (2 * i) := hG.2 _ (by omega)
    have e1 : rd g (2 * i + 1) = pairK zz (2 * i + 1) := hG.2 _ (by omega)
    have l0 := lt (2 * i)
    have l1 := lt (2 * i + 1)
    vc_call load64.spec O _ (size_slice (by omega)) ba.slice
    have a1 := h_load64.1.trans (kl_one8 hy l0 (by omega))
    clear h_load64
    vc_call load64.spec O _ (size_slice (by omega)) ba.slice
    have a2 := h_load64.1.trans (kl_one8 hx l0 (by omega))
    clear h_load64
    vc_call j_sub.spec (p := Fields.P) O _ _ Md.P (a1 ▸ val_lt _) (a2 ▸ val_lt _)
    obtain ⟨u1, u2⟩ := h_j_sub
    rw [a1, a2, nat_val, nat_val] at u2
    vc_call load64.spec O _ (size_slice (by omega)) ba.slice
    have a3 := h_load64.1.trans (kl_one8 hy l1 (by omega))
    clear h_load64
    vc_call load64.spec O _ (size_slice (by omega)) ba.slice
    have a4 := h_load64.1.trans (kl_one8 hx l1 (by omega))
    clear h_load64
    vc_call j_sub.spec (p := Fields.P) O _ _ Md.P (a3 ▸ val_lt _) (a4 ▸ val_lt _)
    obtain ⟨v1, v2⟩ := h_j_sub
    rw [a3, a4, nat_val, nat_val] at v2
    vc_call j_add.spec (p := Fields.P) O _ _ Md.P u1 u1
    obtain ⟨b1, b2⟩ := h_j_add
    vc_call j_add.spec (p := Fields.P) O _ _ Md.P b1 u1
    obtain ⟨c1, c2⟩ := h_j_add
    vc_call j_add.spec (p := Fields.P) O _ _ Md.P c1 v1
    obtain ⟨f1, f2⟩ := h_j_add
    vc
    refine inv.wr (by omega) (nat_eq f1 ?_)
    rw [f2, c2, b2, u2, v2, sK, tritV, tritV]
    grind
  · vc
    exact inv.is sz_s
/-- The places that j_keyCross writes. -/
def Crossed (p m u : Nat) : Prop := (446768 + 8 * p ≤ u ∧ u < 446768 + 8 * (p + m * 325) ∧ ((u - 446768) / 8 - p) % m = 0) ∨
  (624344 + 8 * p ≤ u ∧ u < 624344 + 8 * (p + m * 325) ∧ ((u - 624344) / 8 - p) % m = 0)
theorem keyCross_spec {v : Vec} {f : Nat → FP} {c : FP} {p m w : Nat} (ba : Bnd A 256) (sa : 1336624 ≤ A.size) (sa' : A.size < 2 ^ 40)
    (sd : d.size = 18) (d4 : rd d 4 = 446768) (d5 : rd d 5 = 624344) (hv : IsV v 648 f) (hw : w = (sc Fields.P * c).val)
    (hm : m = 11 ∨ m = 5) (hp : p ≤ 13000) : j_keyCross.Does O [p, m, w] [A, v, d] fun _ out => KFr A (out 0) (Crossed p m) ∧
      ∀ k, k < 325 → W8 (out 0) (446768 + 8 * (p + m * k)) 1 (fun _ => c * f k) ∧
        W8 (out 0) (624344 + 8 * (p + m * k)) 1 fun _ => f ((648 - k) % 648) := by
  have sv : v.size = 648 := hv.1
  have bv : Bnd v 16291530649 := IsV.bnd hv
  have wl : w < 16291530649 := hw ▸ val_lt _
  rcases hm with hm | hm
  all_goals
    vc_start
    vc_for KFr A a (Crossed p m) ∧ ∀ j, j < k → W8 a (446768 + 8 * (p + m * j)) 1 (fun _ => c * f j) ∧
      W8 a (624344 + 8 * (p + m * j)) 1 fun _ => f ((648 - j) % 648)
    · exact ⟨.refl ba, nofun⟩
    · obtain ⟨i0, i1⟩ := inv
      have s0 := i0.1
      subst hm
      vc_call j_montp.spec O _ _ (Nat.lt_trans (bv _) (by decide)) wl
      have e1 : _ = (c * f k).val := nat_eq h_j_montp.1 ((kkCancel (h_j_montp.2.trans (by
        rw [hv.get (show k < 648 by omega), hw, nat_val, nat_val]))).trans (Lean.Grind.CommSemiring.mul_comm _ _))
      vc_call kkSt1 O e1 i0.2.1 _ rfl (by omega) (by omega)
      obtain ⟨o1, w1⟩ := h_j_st8
      have s1 := o1.1
      have e2 : rd v (if k = 0 then 0 else 648 - k) = (f ((648 - k) % 648)).val := by
        rw [show (if k = 0 then 0 else 648 - k) = (648 - k) % 648 by split <;> omega]; exact hv.2 _ (by omega)
      have e3 : (if k = 0 then 0 else 648 - k) < 648 := by split <;> omega
      vc_call kkSt1 O e2 o1.2.1 _ rfl (by omega) (by omega)
      obtain ⟨o2, w2⟩ := h_j_st8
      vc
      refine ⟨(i0.step o1 fun _ _ _ => by unfold Crossed; omega).step o2 fun _ _ _ => by unfold Crossed; omega, fun j hj => ?_⟩
      by_cases q : j = k
      · subst q
        exact ⟨W8.cast (kpKeep o2 w1 (by omega)) (by omega), w2.cast (by omega)⟩
      · obtain ⟨j1, j2⟩ := i1 j (by omega)
        exact ⟨kpKeep o2 (kpKeep o1 j1 (by omega)) (by omega), kpKeep o2 (kpKeep o1 j2 (by omega)) (by omega)⟩
    · vc
      exact inv
theorem kbConsts : 10957417641 = (sc Fields.P * (2 : FP)).val ∧ 8579552762 = (sc Fields.P * (9 : FP)).val ∧
    13624474145 = (sc Fields.P * (1 : FP)).val := by rw [sc_P]; decide +kernel
/-- The factors of the polynomials below b and below c stand. -/
def Done5 (sh : Val → FP) (zz : Nat → FP) (a : Vec) (b c : Nat) : Prop :=
  (∀ n, n < 3575 → n % 11 < b → W8 a (521680 + 8 * n) 1 (fun _ => gHalf (n % 11) * slotK sh zz (n % 11) (n / 11)) ∧
    W8 a (699256 + 8 * n) 1 fun _ => slotK sh zz (n % 11) ((648 - n / 11) % 648)) ∧
  ∀ n, n < 1625 → n % 5 < c → W8 a (550280 + 8 * n) 1 (fun _ => slotK sh zz (n % 5) (n / 5)) ∧
    W8 a (727856 + 8 * n) 1 fun _ => slotK sh zz (n % 5) ((648 - n / 5) % 648)
theorem Done5.left {a a' : Vec} {b : Nat} (h : Done5 sh zz a b b) (hb : b < 11) (F : KFr a a' (Crossed (9364 + b) 11))
    (w : ∀ k, k < 325 → W8 a' (446768 + 8 * (9364 + b + 11 * k)) 1 (fun _ => gHalf b * slotK sh zz b k) ∧
      W8 a' (624344 + 8 * (9364 + b + 11 * k)) 1 fun _ => slotK sh zz b ((648 - k) % 648)) : Done5 sh zz a' (b + 1) b := by
  refine ⟨fun n hn h' => ?_, fun n hn h' => ?_⟩
  · by_cases q : n % 11 = b
    · obtain ⟨w1, w2⟩ := w (n / 11) (by omega)
      rw [q]
      exact ⟨w1.cast (by omega), w2.cast (by omega)⟩
    · obtain ⟨w1, w2⟩ := h.1 n hn (by omega)
      exact ⟨F.w w1 fun _ _ _ => by unfold Crossed; omega, F.w w2 fun _ _ _ => by unfold Crossed; omega⟩
  · obtain ⟨w1, w2⟩ := h.2 n hn h'
    exact ⟨F.w w1 fun _ _ _ => by unfold Crossed; omega, F.w w2 fun _ _ _ => by unfold Crossed; omega⟩
theorem Done5.right {a a' : Vec} {b : Nat} (h : Done5 sh zz a (b + 1) b) (hb : b < 5) (F : KFr a a' (Crossed (12939 + b) 5))
    (w : ∀ k, k < 325 → W8 a' (446768 + 8 * (12939 + b + 5 * k)) 1 (fun _ => 1 * slotK sh zz b k) ∧
      W8 a' (624344 + 8 * (12939 + b + 5 * k)) 1 fun _ => slotK sh zz b ((648 - k) % 648)) : Done5 sh zz a' (b + 1) (b + 1) := by
  refine ⟨fun n hn h' => ?_, fun n hn h' => ?_⟩
  · obtain ⟨w1, w2⟩ := h.1 n hn h'
    exact ⟨F.w w1 fun _ _ _ => by unfold Crossed; omega, F.w w2 fun _ _ _ => by unfold Crossed; omega⟩
  · by_cases q : n % 5 = b
    · obtain ⟨w1, w2⟩ := w (n / 5) (by omega)
      rw [Lean.Grind.Semiring.one_mul] at w1
      rw [q]
      exact ⟨w1.cast (by omega), w2.cast (by omega)⟩
    · obtain ⟨w1, w2⟩ := h.2 n hn (by omega)
      exact ⟨F.w w1 fun _ _ _ => by unfold Crossed; omega, F.w w2 fun _ _ _ => by unfold Crossed; omega⟩
theorem KFr.more {a b c : Vec} {S T : Nat → Prop} (h : KFr a b S) (h' : KFr b c T) (e : ∀ n, T n → S n) : KFr a c S :=
  ⟨h'.1.trans h.1, h'.2.1, fun n hn => (h'.2.2 n fun t => hn (e n t)).trans (h.2.2 n hn)⟩
include hg hh hd'
theorem key5_spec {g : Vec} (hG : Is g 5632 (pairK zz)) (hx : W8 A (oX R) 7800 fun n => bitV sh zz (2 * n + 1))
    (hy : W8 A (oY R) 7800 fun n => bitV sh zz (2 * n)) : j_key5.Does O [] [A, g, d] fun _ out =>
      Only A (out 0) [(oZ R + 224736, oZ R + 247264), (oX R + 74912, oX R + 116512), (oY R + 74912, oY R + 116512)] ∧
      W8 (out 0) (oZ R + 224736) 2816 (sK sh zz) ∧
      W8 (out 0) (oX R + 74912) 3575 (fun n => gHalf (n % 11) * slotK sh zz (n % 11) (n / 11)) ∧
      W8 (out 0) (oY R + 74912) 3575 (fun n => slotK sh zz (n % 11) ((648 - n / 11) % 648)) ∧
      W8 (out 0) (oX R + 103512) 1625 (fun n => slotK sh zz (n % 5) (n / 5)) ∧
      W8 (out 0) (oY R + 103512) 1625 fun n => slotK sh zz (n % 5) ((648 - n / 5) % 648) := by
  obtain ⟨n0, n1, n3, n4, n5, n6, n11, n7, sa, sa', ba⟩ := keyNums hg hh
  obtain ⟨sd, d0, d1, d3, d4, d5, d6, d11⟩ := keyD hd'
  rw [n0] at d0; rw [n1] at d1; rw [n3] at d3; rw [n4] at d4; rw [n5] at d5; rw [n6] at d6; rw [n11] at d11
  rw [n4] at hx; rw [n5] at hy
  have sg : g.size = 5632 := hG.1
  obtain ⟨c2, c9, c1⟩ := kbConsts
  vc_start
  vc_call keyS_spec O ba sa sa' sd d4 d5 size_zeros hG hx hy
  have S1 : IsV s 2816 (sK sh zz) := h_j_keyS
  vc_call kkSt O S1 ba 1026656 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o1, w1⟩ := h_j_st
  generalize splice _ _ a' = a1 at o1 w1 ⊢
  have s1 := o1.1
  vc_call slottab_spec O size_zeros
  have ht := h_j_slottab
  vc_for KFr a1 a (fun u => (521680 ≤ u ∧ u < 563280) ∨ (699256 ≤ u ∧ u < 740856)) ∧ Done5 sh zz a b b
  · exact ⟨.refl o1.2.1, fun _ _ => nofun, fun _ _ => nofun⟩
  · obtain ⟨i0, i1⟩ := inv
    have s0 := i0.1
    vc_call slot1_spec O (IsV.slice S1 (o := 256 * b) (m := 256) (by omega)) sz_v ht
    have V : IsV v 648 (slotK sh zz b) := h_j_slot1.congr fun k _ => kbSlot _ _
    have ew : (if b < 5 then 10957417641 else 8579552762) = (sc Fields.P * (gHalf b : FP)).val := by unfold gHalf; split <;> assumption
    vc_call keyCross_spec O i0.2.1 (by omega) (by omega) sd d4 d5 V ew (.inl rfl) (by omega)
    obtain ⟨f2, x2⟩ := h_j_keyCross
    have s2 := f2.1
    have F2 := i0.more f2 fun _ _ => by unfold Crossed at *; omega
    have D2 := i1.left hi_b f2 x2
    vc_split
    · vc_call keyCross_spec O f2.2.1 (by omega) (by omega) sd d4 d5 V c1 (.inr rfl) (by omega)
      obtain ⟨f3, x3⟩ := h_j_keyCross
      vc
      exact ⟨F2.more f3 fun _ _ => by unfold Crossed at *; omega, D2.right (by omega) f3 x3⟩
    · vc
      exact ⟨F2, D2.1, fun n hn _ => D2.2 n hn (by omega)⟩
  · obtain ⟨i0, i1, i2⟩ := inv
    have s0 := i0.1
    vc
    refine ⟨(((KFr.refl (S := fun u => (1026656 ≤ u ∧ u < 1049184) ∨ (521680 ≤ u ∧ u < 563280) ∨ (699256 ≤ u ∧ u < 740856)) ba).step o1
      fun _ _ _ => by omega).more i0 fun _ => .inr).only fun n hn => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn
      omega, W8.cast (i0.w w1 fun _ _ _ => by omega) (by omega), ?_, ?_, ?_, ?_⟩
    · exact W8.cast (W8.one (fun n hn => (i1 n hn (by omega)).1) (by omega)) (by omega)
    · exact W8.cast (W8.one (fun n hn => (i1 n hn (by omega)).2) (by omega)) (by omega)
    · exact W8.cast (W8.one (fun n hn => (i2 n hn (by omega)).1) (by omega)) (by omega)
    · exact W8.cast (W8.one (fun n hn => (i2 n hn (by omega)).2) (by omega)) (by omega)
end Threshold.JPf
