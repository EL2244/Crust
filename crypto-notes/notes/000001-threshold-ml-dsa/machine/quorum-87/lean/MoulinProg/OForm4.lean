import MoulinProg.OForm5
import MoulinProg.OForm6
import MoulinProg.OPick
import MoulinProg.OFormD
/-! The shares of v. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {o : Ops} {U : Setup} {P : SP} {V I : List Nat} {rid : Y} {pub hd sx ks : Vec} {e d x : Nat}

theorem formv_spec {L : List (Sig.NP Int)} (c : FCtx o U P rid hd sx ks x) (h : Ent U P V I pub e)
    (hL : L.length = 2 * (nonces I).length ∧ Has pub d (L.flatMap encChal) ∧ (∀ z ∈ L, Tern z.coeff) ∧ pub.size < 2 ^ 41)
    (ha : (∀ a ∈ nonces I, Att P a sx 0) ∧ ∀ u ∈ kitsOf V I, NonceKit U P u sx 0) :
    j_formv.Does O [e, d, x] [sx, pub, hd, ks] fun _ out => Put sx (out 0) x (vOf o P V I L) := by
  obtain ⟨sk, bk⟩ := c.ks_ok
  obtain ⟨r0, r3, bs⟩ := c.room
  obtain ⟨r1, r2⟩ := c.free
  obtain ⟨h0, h1, sp, bp⟩ := h.at'
  obtain ⟨h2, -, -, s24, s28⟩ := h.set
  obtain ⟨-, n1, n4, nt, -⟩ := h.shape
  have sp' := hL.2.2.2
  have hl := hL.1
  obtain ⟨hK, eT, eU, eX, eE, -⟩ := batch_places c.ok c.batch.1
  have eK : (U.par P.hd).K = P.hd.K := rfl
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  have mp : Md 16291530649 := Md.P
  have g1 := ((w8_iff.1 c.share.2.1).sub (k := 3840) (m := 128) (by omega)).cut (Nat.le_refl _)
  obtain ⟨F, hF⟩ : ∃ F : Nat × Nat × Sig.NP Int → FP, ∀ z, F z = vShare P.out P.share.sec.p (P.st.getD · 0) z.1 z.2.1 z.2.2 := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = withKits I (kitsOf V I) L := ⟨_, rfl⟩
  have lz : Z.length = L.length := by rw [hZ, withKits, List.length_map, List.length_zipIdx]
  have zk : ∀ k (hk : k < L.length), Z[k]'(by omega) = ((nonces I).getD (k / 2) 0, 2 * (kitsOf V I).getD (k / 2) 0 + k % 2, L[k]) := fun k hk => by
    simp only [hZ, withKits, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  have eF : vOf o P V I L = ⟨Z.map F, []⟩ := by rw [funext hF, vOf, form, hZ]
  rw [eF]
  have sh := c.par.size
  vc_start
  vc_step 1
  vc_call ld_spec O Md.P (by first | exact size_zeros | exact size_slice (by rw [size_zeros]; omega)) g1 bk.slice (by decide)
  vc_for (∀ t, t < k → rd v t = ((Z[t]?.map F).getD 0).val) ∧ ∀ j, j < 128 → rd u (256 + j) = (P.share.sec.p (3840 + j)).val
  · refine ⟨fun t ht => by omega, fun j hj => ?_⟩
    rw [rd_splice_add (by rw [h_j_ld.1]; exact hj) (by rw [h_j_ld.1, size_zeros]), h_j_ld.2 j hj]
  · obtain ⟨i1, i2⟩ := inv
    have lk : k < L.length := by omega
    obtain ⟨p2, p3⟩ := chal_at hL.2.1 lk
    have p5 := hL.2.2.1 _ (List.getElem_mem lk)
    have p1 : rd pub (e + 24 + k / 2 ^ 1) = (nonces I)[k / 2 ^ 1]'(by omega) := has_at s24 (by omega)
    have p6 : rd pub (e + 28 + k / 2 ^ 1) = (kitsOf V I)[k / 2 ^ 1]'(by omega) := has_at s28 (by omega)
    have p7 : (nonces I).getD (k / 2) 0 = rd pub (e + 24 + k / 2 ^ 1) := by
      rw [p1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have p8 : (kitsOf V I).getD (k / 2) 0 = rd pub (e + 28 + k / 2 ^ 1) := by
      rw [p6, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have ak : rd pub (e + 24 + k / 2 ^ 1) < P.hd.K := p1 ▸ h.small.1 _ (List.getElem_mem _)
    have uk : rd pub (e + 28 + k / 2 ^ 1) < (U.par P.hd).T := p6 ▸ h.small.2.1 _ (List.getElem_mem _)
    have w1 : Wd 8 sx (69632 + 35904 * rd pub (e + 24 + k / 2 ^ 1)) 256 (uOf P (rd pub (e + 24 + k / 2 ^ 1))).coeff := by
      have := (ha.1 _ (p1 ▸ List.getElem_mem _ : rd pub (e + 24 + k / 2 ^ 1) ∈ nonces I)).1
      rwa [Nat.zero_add] at this
    have w2 : Wd 8 sx (kitAt (U.par P.hd) + 1968 * rd pub (e + 28 + k / 2 ^ 1)) 246 fun n => P.out.p (base (rd pub (e + 28 + k / 2 ^ 1)) + 4488 + n) := by
      have := ha.2 _ (p6 ▸ List.getElem_mem _ : rd pub (e + 28 + k / 2 ^ 1) ∈ kitsOf V I)
      rwa [NonceKit, Nat.zero_add] at this
    have w0 := w1.1
    have w3 := w1.cut (Nat.le_refl _)
    have w4 := word_at w2 (show 123 * (k % 2 ^ 1) < 246 by omega)
    have es : base (rd pub (e + 28 + k / 2 ^ 1)) + 4488 + 123 * (k % 2 ^ 1) = side (2 * rd pub (e + 28 + k / 2 ^ 1) + k % 2) := by
      rw [side, show (2 * rd pub (e + 28 + k / 2 ^ 1) + k % 2) / 2 = rd pub (e + 28 + k / 2 ^ 1) by omega]; omega
    have w5 := w2.1
    vc_call auto_spec O sz_cc p3 p5
    obtain ⟨c1, c2, c3⟩ := h_j_auto
    vc_for ∀ t, t < j → rd w t = ((vW L[k] t : Int) : FP).val
    · intro t ht; omega
    · have q1 := chal_byte p3 hi_j
      have q2 := p5 j hi_j
      vc
      intro t ht
      rw [rd_wr]; split
      · next q => rw [q.1]; exact vW_low hi_j q2 q1
      · exact inv t (by omega)
    have i3 := inv
    vc_for ∀ t, t < 256 + j → rd w t = ((vW L[k] t : Int) : FP).val
    · exact i3
    · have q1 := c3 j hi_j
      have q2 := c2 j
      vc
      intro t ht
      rw [rd_wr]; split
      · next q =>
        have key : vW L[k] (256 + j) = (((if j = 0 then 1 else 2) * rd cc j : Nat) : Int) - ((if j = 0 then 256 else 512 : Nat) : Int) := by
          rw [vW, if_neg (show ¬256 + j < 256 by omega), Nat.add_sub_cancel_left]
          by_cases z : j = 0
          · rw [if_pos (show 256 + j = 256 by omega), if_pos z, if_pos z]; rw [z] at q1 ⊢; omega
          · rw [if_neg (show ¬256 + j = 256 by omega), if_neg z, if_neg z, ← q1]; omega
        rw [q.1, ← val_nat h_j_sub.1, h_j_sub.2, key, Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_natCast,
          Lean.Grind.Ring.intCast_natCast, nat_cast, nat_cast]
      · exact inv t (by omega)
    have hw : IsV w 384 fun t => ((vW L[k] t : Int) : FP) := ⟨sz_w, inv⟩
    vc_call vup_spec O Md.P hw
    vc_call ld_spec O Md.P (by rw [size_slice (by omega)]) w3 bs.slice (by decide)
    have hu : IsV (splice u 0 u') 384 (vX P (rd pub (e + 24 + k / 2 ^ 1))) := ⟨by rw [size_splice]; omega, fun t ht => by
      show _ = (vX P _ t).val
      unfold vX; split
      · next q => rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero]; exact h_j_ld.2 t q
      · rw [rd_splice_out (by omega), ← i2 (t - 256) (by omega), show 256 + (t - 256) = t by omega]⟩
    rw [show 8 * (123 * (k % 2 ^ 1)) = 984 * (k % 2 ^ 1) by omega, es] at w4
    have w6 := valP_lt (P.out.p (side (2 * rd pub (e + 28 + k / 2 ^ 1) + k % 2)))
    vc_call kitat_spec O c.toHCtx
    subst h_j_kitat
    vc_step 1
    vc_call dot_spec O Md.P h_j_vup hu (by omega) (by decide) (by decide) (by decide) (by decide)
    have w7 : j_dot_r < 16291530649 := by rw [h_j_dot]; exact valP_lt _
    have w8 : load64_r < 16291530649 := by rw [h_load64.1, w4]; exact w6
    vc
    refine ⟨fun t ht => ?_, fun j hj => by rw [rd_splice_out (by omega)]; exact i2 j hj⟩
    rw [rd_wr]; split
    · next q =>
      rw [q.1, ← val_nat h_j_sub.1, h_j_sub.2, h_load64.1, w4, h_j_dot, nat_val, nat_val, map_at F (show k < Z.length by omega), hF, zk k (by omega),
        vShare_eq, p7, p8]
    · exact i1 t (by omega)
  · have hv : IsV (slice v 0 m) m (fun t => (Z[t]?.map F).getD 0) := ⟨size_slice (by omega), fun t ht => by rw [rd_slice_lt ht, Nat.zero_add]; exact inv.1 t ht⟩
    vc_step 1
    vc_call pack_spec O Md.P hv (by rw [size_slice (by omega)]; exact h_j_bytes.1) (by omega)
    vc
    have := put_one (x := x) bs h_j_pack (by rw [tab_len, show lenZ Fields.P m = j_bytes_r from h_j_bytes.1.symm]; omega)
    rwa [show m = Z.length by omega, tab_map] at this
end Threshold.JPf
