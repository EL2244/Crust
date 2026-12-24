import MoulinProg.OKey2A
import MoulinProg.OKeyBase
import MoulinProg.OTags
import Model.LK.Slots
/-! The key input. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem ot_lsum {R : Type} [Lean.Grind.CommRing R] (n : Nat) (f : Nat → R) : lsum (List.range n) f = Sig.sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lsum_range_succ, ih, Sig.sumTo_succ]
theorem ot_slotL {f g : Nat → FP} (k : Nat) (h : ∀ j, j < 256 → f j = g j) : slotL k f = slotL k g :=
  Sig.sumTo_congr fun j hj => by rw [h j hj]
theorem ot_laurent_add (f g : Nat → FP) (m : Nat) : laurent (fun k => f k + g k) m = laurent f m + laurent g m := by
  unfold laurent
  rw [← Lean.Grind.Semiring.left_distrib, ← ot_lsum, ← ot_lsum, ← ot_lsum, ← lsum_add]
  exact congrArg _ (lsum_congr fun k _ => Lean.Grind.Semiring.left_distrib ..)
theorem ot_laurent_congr {f g : Nat → FP} (h : ∀ k, k < 648 → f k = g k) (m : Nat) : laurent f m = laurent g m := by
  have e : (Sig.sumTo 648 fun k => om ^ (k * (648 - m)) * f k) = Sig.sumTo 648 fun k => om ^ (k * (648 - m)) * g k :=
    Sig.sumTo_congr fun k hk => by rw [h k hk]
  unfold laurent
  rw [e]
theorem ot_unslot {y z : Nat → FP} (x s : Nat → Sig.NP FP)
    (h : ∀ k, k < 648 → z k = y k + Sig.sumTo 15 fun i => 1 * slotL k (x i).coeff * slotL ((648 - k) % 648) (s i).coeff) {m : Nat} (hm : m < 256) :
    (unslot z).coeff m = (unslot y + Sig.sumTo 15 fun i => x i * (s i).conj).coeff m := by
  have e := LK.unslot_mul 15 (fun _ => 1) x s
  have e' : (Sig.sumTo 15 fun i => Sig.NP.C (1 : FP) * (x i * (s i).conj)) = Sig.sumTo 15 fun i => x i * (s i).conj :=
    Sig.sumTo_congr fun i _ => by rw [show Sig.NP.C (1 : FP) = 1 from rfl, Lean.Grind.Semiring.one_mul]
  rw [← e', ← e]
  show _ = (unslot y).coeff m + (unslot _).coeff m
  simp only [unslot, Sig.NP.coeff_ofCoeffs _ hm]
  rw [ot_laurent_congr h, ot_laurent_congr h, ot_laurent_add, ot_laurent_add]
  grind
theorem lanes_spec {a x : Vec} {f : Nat → FP} (ha : a.size = 9720) (hx : IsV x 3840 f) :
    j_lanes.Does O [] [a, x] fun _ out => (out 0).size = 15 * 648 ∧ ∀ z, z < 15 * 256 → rd (out 0) z = (f (256 * (z % 15) + z / 15)).val := by
  have sx := hx.size
  have bx := hx.bnd
  vc_start
  vc_for ∀ z, z < 15 * j → rd a z = (f (256 * (z % 15) + z / 15)).val
  · intro z hz; omega
  · vc_for ∀ z, z < 15 * j + i → rd a z = (f (256 * (z % 15) + z / 15)).val
    · exact inv
    · vc
      intro z hz
      by_cases c : z = 15 * j + i
      · rw [c, rd_wr_same (by omega), hx.get (by omega), show (15 * j + i) % 15 = i by omega, show (15 * j + i) / 15 = j by omega]
      · rw [rd_wr_ne c]; exact inv z (by omega)
    · vc
      exact inv
  · vc
    exact ⟨sz_a, inv⟩
/-- The slots of the polynomials of f, in lanes. -/
theorem ot_lanes {y : Vec} {f : Nat → FP} {o : Nat}
    (h : IsV y (15 * 648) fun z => slotL (z / 15) fun j => f (o + (256 * ((15 * j + z % 15) % 15) + (15 * j + z % 15) / 15))) :
    IsV y (15 * 648) fun z => slotL (z / 15) (polyP f o (z % 15)).coeff :=
  h.congr fun z _ => ot_slotL _ fun j hj => by
    rw [polyP, Sig.NP.coeff_ofCoeffs _ hj]
    exact congrArg f (by omega)
theorem ot_att_keep {P : SP} {b : Nat} {s s' : Vec} (h : Att P b s 0) (hs : s'.size = s.size)
    (k : ∀ z, (38912 + 35904 * b ≤ z ∧ z < 38912 + 35904 * (b + 1)) ∨ 38912 + 35904 * P.hd.K ≤ z → rd s' z = rd s z) : Att P b s' 0 :=
  ⟨Wd.keep h.1 hs fun z h1 h2 => k z (by omega), Wd.keep h.2 hs fun z h1 h2 => k z (by omega)⟩
theorem keyin_spec {U : Setup} {P : SP} {sx st : Vec} (hk : P.hd.kind = .batch ∧ P.hd.K ≤ 32) (hs : OutAt (U.par P.hd) P.out sx) (bs : Bnd sx 256)
    (ht : IsV st 3840 (P.st.getD · 0)) (hz : sx.size < 2 ^ 40) :
    j_keyin.Does O [P.hd.K] [sx, st] fun _ out => (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧ (∀ a, a < P.hd.K → Att P a (out 0) 0) ∧
      ∀ z, 38912 + 35904 * P.hd.K ≤ z → rd (out 0) z = rd sx z := by
  obtain ⟨s0, rfl⟩ : ∃ s0, s0 = sx := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = P.hd.K := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Nat → FP, G = fun z => slotL ((648 - z / 15) % 648) (polyP (P.st.getD · 0) 0 (z % 15)).coeff := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Nat → Nat, F = fun z => (sc Fields.P * G z).val := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Nat → Vec → Prop, A = fun b s => Att P b s 0 := ⟨_, rfl⟩
  have eP : outP (U.par P.hd) = 3840 + 4488 * P.hd.K := by unfold outP; rw [show (U.par P.hd).kind = .batch from hk.1]; rfl
  have eQ : outQ (U.par P.hd) = 3840 * P.hd.K := by unfold outQ; rw [show (U.par P.hd).kind = .batch from hk.1]; rfl
  rw [OutAt, if_pos (show (U.par P.hd).kind = .batch from hk.1)] at hs
  obtain ⟨o0, o1, o2, -⟩ := hs
  have eK : (U.par P.hd).K = P.hd.K := rfl
  have z2 := o2.1
  have k2 := hk.2
  have st0 := ht.size
  rw [← hn] at k2 ⊢
  vc_start
  vc_call slottab_spec O size_zeros
  vc_call lanes_spec O size_zeros ht
  vc_call slots_spec O (c := 15) (f := fun z => P.st.getD (0 + (256 * (z % 15) + z / 15)) 0)
    ⟨h_j_lanes.1, fun z hz => by rw [Nat.zero_add]; exact h_j_lanes.2 z hz⟩ size_zeros h_j_slottab (by decide)
  have hC := ot_lanes (f := (P.st.getD · 0)) h_j_slots.1
  have sb := h_j_slots.2
  have sc' := hC.size
  have bc : Bnd c 16291530649 := hC.bnd
  obtain ⟨b0, hb0⟩ : ∃ b0, b0 = b := ⟨_, rfl⟩
  vc_for Fill b b0 F (15 * k)
  · exact hb0 ▸ Fill.start
  · vc_for Fill b b0 F (15 * k + i)
    · exact inv
    · vc_call j_up.spec O (p := Fields.P) _ Md.P (bc _)
      vc
      refine inv.wr (by omega) ?_
      rw [hF, hG]
      dsimp only
      rw [← val_nat (p := Fields.P) h_j_up.1, h_j_up.2, hC.get (by omega), nat_val, show (15 * k + i) / 15 = k by omega,
        show (15 * k + i) % 15 = i by omega, show (15 * ((648 - k) % 648) + i) / 15 = (648 - k) % 648 by omega,
        show (15 * ((648 - k) % 648) + i) % 15 = i by omega]
    · vc
      exact inv
  have hS : IsV b 9720 fun z => sc Fields.P * G z := by have := inv.is sz_b; rw [hF] at this; exact this
  clear inv
  vc_for Bnd sx 256 ∧ (∀ b, b < a → A b sx) ∧ ∀ z, 38912 + 35904 * a ≤ z → rd sx z = rd s0 z
  · exact ⟨bs, fun b hb => by omega, fun _ _ => rfl⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have w : Wd 8 sx (38912 + 35904 * a) 4488 fun j => P.out.p (base a + j) := Wd.keep (o1 a (by omega)) sz_sx fun z _ _ => i3 z (by omega)
    vc_step 1
    vc_call ld_spec O Md.P (n := 3840) (f := fun j => P.out.p (base a + j)) sz_x (ot_cut (by rw [ho]; exact w) (by decide) rfl) i1.slice (by decide)
    vc_call lanes_spec O sz_v h_j_ld
    vc_call slots_spec O (c := 15) (f := fun z => P.out.p (base a + (256 * (z % 15) + z / 15))) h_j_lanes sz_y h_j_slottab (by decide)
    have hY := ot_lanes h_j_slots.1
    have sv := h_j_slots.2
    have sy := hY.size
    vc_call ld_spec O Md.P (n := 648) (f := fun j => P.out.p (base a + 3840 + j)) sz_u
      (ot_cut (s := 8) (n := 648) (by
        have := w.sub (k := 3840) (m := 648) (by decide)
        rw [ho, show 38912 + 35904 * a + 30720 = 38912 + 35904 * a + 8 * 3840 by omega]
        exact this.congr fun j _ => by rw [Nat.add_assoc]) (Nat.le_refl _) rfl) i1.slice (by decide)
    obtain ⟨X, hX⟩ : ∃ X : Nat → FP, X = fun k => P.out.p (base a + 3840 + k) + Sig.sumTo 15 fun i =>
      1 * slotL k (polyP P.out.p (base a) i).coeff * slotL ((648 - k) % 648) (polyP (P.st.getD · 0) 0 i).coeff := ⟨_, rfl⟩
    have hU := h_j_ld
    vc_for Fill u u₀ (fun k => (X k).val) k
    · exact Fill.start
    · vc_call dot1_spec O Md.P (m := 15) (u := fun i => G (15 * k + i)) (o := 15 * k) (s := 1) (hS.slice (by omega)) hY (by decide) (.inr (by omega)) (by decide)
      vc_call KeyP.addE O Md.P (inv.here.trans (hU.get hi_k)) h_j_dot1
      vc
      refine inv.wr (by omega) (h_j_add.trans (congrArg _ ?_))
      rw [hX, hG, ot_lsum]
      refine congrArg _ (Sig.sumTo_congr fun i hi => ?_)
      dsimp only
      rw [show (15 * k + i) / 15 = k by omega, show (15 * k + i) % 15 = i by omega, show (15 * k + 1 * i) / 15 = k by omega,
        show (15 * k + 1 * i) % 15 = i by omega]
      grind
    · have hX' : IsV u 648 X := inv.is sz_u
      vc_call unslots_spec O sz_r hX' h_j_slottab
      have hu : IsV r 256 (uOf P a).coeff := h_j_unslots.1.congr fun m hm => ot_unslot _ _ (fun k _ => by rw [hX]) hm
      have su := h_j_unslots.2
      vc_step 1
      vc_call st_spec O Md.P hu size_zeros (by decide)
      vc
      have kp : ∀ z, z < o ∨ o + 35904 ≤ z → rd (splice (splice sx o (zeros (slice sx o 35904).size)) (o + 30720) sx') z = rd sx z := fun z hz => by
        rw [rd_splice_out (by omega), rd_splice_out (by rw [size_zeros, size_slice (by omega)]; omega)]
      refine ⟨(i1.splice (Bnd.zeros (by decide))).splice h_j_st.2.1, fun b hb => ?_, fun z hz => (kp z (by omega)).trans (i3 z (by omega))⟩
      rw [hA] at i2 ⊢
      by_cases c : b = a
      · subst c
        refine ⟨?_, Wd.keep ?_ (by simp) fun z h1 _ => kp z (by omega)⟩
        · rw [show 0 + 69632 + 35904 * b = o + 30720 + 0 by omega]
          exact Wd.splice h_j_st.2.2 (by rw [size_splice]; omega)
        · rw [show 0 + 38912 + 35904 * P.hd.K + 15360 * b = 8192 + 8 * outP (U.par P.hd) + 4 * (3840 * b) by omega]
          exact Wd.keep (Wd.sub o2 (by omega)) sz_sx fun z _ _ => i3 z (by omega)
      · exact ot_att_keep (i2 b (by omega)) (by simp) fun z hz => kp z (by omega)
  · vc
    rw [hA] at inv
    exact ⟨by rw [size_splice]; exact sz_sx, inv.1.splice (Bnd.zeros (by decide)), fun b hb =>
      ot_att_keep (inv.2.1 b hb) size_splice fun z hz => rd_splice_out (by omega),
      fun z hz => (rd_splice_out (by omega)).trans (inv.2.2 z hz)⟩
end Threshold.JPf
