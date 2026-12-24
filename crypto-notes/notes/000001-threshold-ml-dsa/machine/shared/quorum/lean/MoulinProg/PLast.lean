import MoulinProg.PLast1
/-! The packed batch: the values of round 11. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task pop oh mU mA mR nU nA live evalC Ref CF final evalC_cst evalC_smul)
open MM.Packed.Lay
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
attribute [local irreducible] fX fY fL oh nU nA live final evalC
variable (O : Oracle)

theorem montK (u c : FP) (a b : Nat) (ha : a = u.val) (hb : b = (sc Fields.P * c).val) : j_montp.Does O [a, b] [] fun r _ => r = (c * u).val := by
  subst ha hb
  refine (j_montp.spec O _ _ (Nat.lt_trans (val_lt u) (by decide)) (val_lt _)).mono fun r _ h => ?_
  rw [← val_nat h.1, cancel (h.2.trans (by rw [nat_val, nat_val])) (by decide +kernel)]
theorem negK (u : FP) (a : Nat) (ha : a = u.val) : j_neg.Does O [a, 16291530649] [] fun r _ => r = (0 - u).val := by
  subst ha
  exact (j_neg.spec O (p := Fields.P) _ Md.P (val_lt u)).mono fun r _ h => by rw [← val_nat h.1, h.2, nat_val]; rfl
theorem dotK {w g : Vec} {ev : Ref → FP} {m o : Nat} (hw : IsV w m fun k => sc Fields.P * (2 : FP) ^ k) (hg : Regs g ev) (hm : m ≤ 128) (ho : o + m ≤ 356) :
    j_dot1.Does O [o, 1, 16291530649] [w, g] fun r _ => r = (lsum (List.range m) fun k => (2 : FP) ^ k * ev ⟨4, o + k⟩).val := by
  refine (dot1_spec O Md.P (u := fun k => 2 ^ k) hw (IsV.of_bnd hg.1 hg.2.1) (o := o) (s := 1) hm (by omega) (by omega)).mono fun r _ h => ?_
  rw [h]
  refine congrArg _ (lsum_congr fun k hk => ?_)
  have := List.mem_range.1 hk
  have b := hg.2.2.2.2 ⟨4, o + k⟩ (by simp only [Ref.before, Index.per, Bool.and_eq_true, decide_eq_true_eq]; omega)
  rw [show regOf ⟨4, o + k⟩ = o + k from Nat.zero_add _] at b
  rw [Nat.one_mul, b, nat_val]
theorem add3 (x y z : FP) : x + y + z = x + (y + z) := by grind

set_option maxHeartbeats 1600000 in
theorem pside_spec {T : Task} {eb me : Nat} {L : Packed.Layout FP EP Place T} {av : Nat → FP} {s0 sx z g h e w : Vec} {SX SL : Nat → Prop}
    {ev : Ref → FP} {s a j x : Nat} (hz : Dims T eb me z) (H : LG T eb L av s0 SX SX SL sx) (hg : Regs g ev)
    (hh : IsV h 256 fun b => evalC ev (oh 8 mU b)) (he : Par8 e) (hw : IsV w 34 fun k => sc Fields.P * (2 : FP) ^ k) (hs : s < 2)
    (b1 : a < lb T 12) (b2 : j + 123 ≤ lb T 12) (b3 : x + 246 ≤ xb T 12) (b4 : lb T 12 < 2 ^ 30 ∧ xb T 12 < 2 ^ 30)
    (V : SideIs (fX T L av) (fY T L av) (fL T L av) ev s a j x) :
    j_pside.Does O [s, a, j, x] [sx, z, g, h, e, w] fun _ out => LG T eb L av s0 (fun t => SX t ∨ (x ≤ t ∧ t < x + 246))
      (fun t => SX t ∨ (x ≤ t ∧ t < x + 246)) (fun t => SL t ∨ t = a ∨ (j ≤ t ∧ t < j + 123)) (out 0) := by
  have sz := hz.size
  have bz := hz.bnd
  obtain ⟨-, -, -, -, -, z40, -, -, -, -, -, -, z47, z48, -⟩ := hz.places
  have sg := hg.1
  have sh := hh.size
  have se := he.1
  have sw := hw.size
  have bw : Bnd w 16291530649 := hw.bnd
  have mo := mons.2.2 s hs
  have kp := V.keep
  vc_start
  vc_for ∀ t, t < i → rd l t = (evalC ev (endAt s t)).val
  · intro t ht; omega
  · vc_call (pform_spec O (φ := endAt s i) hg (table_end hs hi_i))
    have := val_lt (evalC ev (endAt s i))
    vc
    intro t ht
    rw [rd_wr]; split
    · next c => rw [c.1]; assumption
    · exact inv t (by omega)
  have hl : IsV l 7 fun t => evalC ev (endAt s t) := ⟨sz_l, inv⟩
  have bl : Bnd l 16291530649 := hl.bnd
  vc_call (poh_spec O (n := 4) hg he (by omega) size_zeros mo.1)
  have hu := h_j_poh
  vc_call (poh_spec O (n := 7) hg he (by omega) size_zeros mo.2.1)
  have hm := h_j_poh
  have bm : Bnd m 16291530649 := hm.bnd
  vc_call (pwsum_spec O hh (o := 256 * s) (by omega) (by omega))
  vc_call (addP O (evalC ev (nU s)) (evalC ev (endAt s 3)) _ _ (h_j_pwsum.trans (congrArg _ (nU_eq ev hs).symm)) (hl.get (i := 3) (by omega)))
  vc_call (subP O _ 1 _ 1 h_j_add rfl)
  have e1 := h_j_sub
  vc_call (pwsum_spec O hu (o := 512) (by omega) (by omega))
  vc_call (addP O (evalC ev (nA s)) (evalC ev (endAt s 6)) _ _ (h_j_pwsum.trans (congrArg _ (nA_eq ev s).symm)) (hl.get (i := 6) (by omega)))
  vc_call (subP O _ 15 _ 15 h_j_add rfl)
  have e2 := h_j_sub
  vc_call (montK O _ (2 ^ 27) _ _ e1 (hw.get (i := 27) (by omega)))
  have e3 := h_j_montp
  vc_call (montK O _ (2 ^ 23) _ _ e2 (hw.get (i := 23) (by omega)))
  vc_call (subP O _ _ _ _ e3 h_j_montp)
  have e4 := h_j_sub
  generalize (2 : FP) ^ 27 * (evalC ev (nU s) + evalC ev (endAt s 3) - 1) - 2 ^ 23 * (evalC ev (nA s) + evalC ev (endAt s 6) - 15) = S at kp e4
  have hw' : IsV (slice w 0 23) 23 fun k => sc Fields.P * (2 : FP) ^ k := (hw.slice (o := 0) (by omega)).congr fun k _ => by rw [Nat.zero_add]
  vc_for v = (S + lsum (List.range t) fun t => lsum (List.range 23) fun k => (2 : FP) ^ k * ev ⟨4, 100 + 153 * s + 23 * t + k⟩).val
  · rw [e4]; exact congrArg _ (Lean.Grind.Semiring.add_zero _).symm
  · vc_call (dotK O hw' hg (o := 100 + 153 * s + 23 * t) (by omega) (by omega))
    vc_call (addP O _ _ _ _ inv h_j_dot1)
    vc
    rw [h_j_add, lsum_range_succ t, add3]
  have iv := inv
  vc_call (putL O H _ a _ z40 b1 ((hl.get (i := 0) (by omega)).trans (congrArg _ V.bit.symm)))
  have H1 := h_j_pput
  vc_call (dotK O hw hg (o := 169 + 153 * s) (by omega) (by omega))
  vc_call (addP O _ _ _ _ iv h_j_dot1)
  vc_call (putL O H1 _ j _ z40 (by omega) (h_j_add.trans (congrArg _ kp.symm)))
  have H2 := h_j_pput
  vc_call (montK O (evalC ev (endAt s 1)) (2 ^ 27) _ _ (hl.get (i := 1) (by omega)) (hw.get (i := 27) (by omega)))
  vc_call (putX O H2 _ x _ z47 (by omega) (h_j_montp.trans (congrArg _ V.x0.symm)))
  have H3 := h_j_pput
  vc_call (putY O H3 _ x _ z48 (by omega) ((hl.get (i := 2) (by omega)).trans (congrArg _ V.y0.symm)))
  have H4 := h_j_pput
  vc_call (montK O (evalC ev (endAt s 4)) (2 ^ 23) _ _ (hl.get (i := 4) (by omega)) (hw.get (i := 23) (by omega)))
  vc_call (negK O _ _ h_j_montp)
  vc_call (putX O H4 _ (x + 1) _ z47 (by omega) (h_j_neg.trans (congrArg _ V.x1.symm)))
  have H5 := h_j_pput
  vc_call (putY O H5 _ (x + 1) _ z48 (by omega) ((hl.get (i := 5) (by omega)).trans (congrArg _ V.y1.symm)))
  have H6 := h_j_pput
  vc_call (pwsum_spec O hh (o := 528 + 256 * s) (by omega) (by omega))
  have e5 := h_j_pwsum.trans (congrArg _ (live_eq ev hs).symm)
  vc_for LG T eb L av s0 (fun t => SX t ∨ (x ≤ t ∧ t < x + 2 + 2 * k)) (fun t => SX t ∨ (x ≤ t ∧ t < x + 2 + 2 * k))
    (fun t => SL t ∨ t = a ∨ (j ≤ t ∧ t < j + 1 + k)) sx
  · exact H6.mono (fun t c => by grind) (fun t c => by grind) fun t c => by grind
  · obtain ⟨c1, c2, c3, c4, c5⟩ := V.cell k hi_k
    vc_call (putL O inv _ (j + 1 + k) _ z40 (by omega) (by rw [c1]; rfl))
    vc_call (putX O h_j_pput _ (x + 2 + 2 * k) _ z47 (by omega) (by rw [c2]; exact e5))
    vc_call (putY O h_j_pput _ (x + 2 + 2 * k) _ z48 (by omega) (by rw [c3]; exact hm.get (by omega)))
    vc_call (putX O h_j_pput _ (x + 3 + 2 * k) _ z47 (by omega) (by rw [c4]; rfl))
    vc_call (putY O h_j_pput _ (x + 3 + 2 * k) _ z48 (by omega) (by rw [c5]; rfl))
    vc
    exact h_j_pput.mono (fun t c => by grind) (fun t c => by grind) fun t c => by grind
  · vc
    exact inv.mono (fun t c => by grind) (fun t c => by grind) fun t c => by grind

variable {R : Par} (hp : R.pk) (hR : R.Ok) {e me : Nat} {z sx : Vec} (hz : Dims R.task e me z) (hr : Room R.task e sx) {cs : List Common}
  {a : Nat → FP} (ha : W8 sx e (nS R.task + 12) a)
include hp hR hz hr ha

set_option maxRecDepth 8000 in
theorem plast_spec (hL : Logged R.task e (R.lay cs) a (xb R.task 11) (lb R.task 11) sx) : j_plast.Does O [] [sx, z] fun _ out =>
    But (Ico (xX R.task e) (xM R.task e)) sx (out 0) ∧ Logged R.task e (R.lay cs) a (xb R.task 12) (lb R.task 12) (out 0) := by
  obtain ⟨s0, rfl⟩ : ∃ s0, s0 = sx := ⟨sx, rfl⟩
  obtain ⟨E, rfl⟩ : ∃ E, E = e := ⟨e, rfl⟩
  have sz := hz.size
  have bz := hz.bnd
  obtain ⟨-, -, -, -, -, -, -, -, z8, -⟩ := hz.get
  have g2 := R.task.sizes hz.hm
  have f1 : JPf.Pk.lb R.task 11 + 248 * R.task.G = JPf.Pk.lb R.task 12 ∧ JPf.Pk.xb R.task 11 + 492 * R.task.G = JPf.Pk.xb R.task 12 ∧
      JPf.Pk.lb R.task 12 < 2 ^ 30 ∧ JPf.Pk.xb R.task 12 < 2 ^ 30 := by simp only [JPf.Pk.lb, JPf.Pk.xb]; omega
  have lv := fun k s hk hs => side_is hp hR cs (a := a) (k := k) (s := s) hk hs
  have H0 := LG.start hr ha (by omega) (by omega) hL
  have c1 := plb_spec O hz (n := 11) (by omega)
  have c2 := pxb_spec O hz (n := 11) (by omega)
  generalize JPf.Pk.lb R.task 11 = l0 at *
  generalize JPf.Pk.xb R.task 11 = x0 at *
  vc_start
  vc_call c1
  have e0 : lb = l0 := h_j_plb.1
  vc_call c2
  have e1 : xb = x0 := h_j_pxb.1
  subst e0 e1
  vc_call (args (powers_spec O Md.P (w := Lang.zeros 34) (x := 2)) (show [2, 16291530649] = _ from rfl))
  rw [size_zeros] at h_j_powers
  have hw := h_j_powers
  vc_call (ppar_spec O size_zeros)
  have he := h_j_ppar
  vc_for LG R.task E (R.lay cs) a s0 (· < xb + 492 * k) (· < xb + 492 * k)
    (fun t => t < lb + 2 * k ∨ (lb + 2 * R.task.G ≤ t ∧ t < lb + 2 * R.task.G + 246 * k)) sx
  · exact H0.mono (fun _ c => c) (fun _ c => c) fun t c => by omega
  · have hk : k < R.task.G := by omega
    have i0 := inv
    vc_call (pregs_spec O hz inv.rm inv.av sz_g hk)
    have hg := h_j_pregs
    vc_call (poh_spec O (n := 8) hg he (by omega) sz_h mons.1)
    have hh := h_j_poh
    vc_for LG R.task E (R.lay cs) a s0 (· < xb + 492 * k + 246 * s) (· < xb + 492 * k + 246 * s)
      (fun t => t < lb + 2 * k + s ∨ (lb + 2 * R.task.G ≤ t ∧ t < lb + 2 * R.task.G + 246 * k + 123 * s)) sx
    · exact i0
    · vc_call (args (pside_spec O hz inv hg hh he hw hi_s (by omega) (by omega) (by omega) f1.2.2 (lv k s hk hi_s)) (by rw [z8]))
      vc
      exact h_j_pside.mono (fun t c => by beta_goal; omega) (fun t c => by beta_goal; omega) fun t c => by beta_goal; omega
    · vc
      exact inv.mono (fun t c => by beta_goal; omega) (fun t c => by beta_goal; omega) fun t c => by beta_goal; omega
  · vc
    exact ⟨inv.but, inv.done (by omega) (by omega) (fun t c => by omega) fun t c => by omega⟩
end Threshold.JPf.Pk
