import MoulinProg.CFacts
/-! Contracts of the library for elements of degree 12; inverse, geometric sum and mixed values. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
open Lean.Grind
attribute [local instance] Semiring.natCast
set_option exponentiation.threshold 600
variable (O : Oracle)
namespace T8
theorem md : Md 16291530649 := .inl rfl
theorem fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
theorem vlt (v : FP) : v.val < 16291530649 := val_lt v
section
variable {a b : Vec} {x y : EP}
theorem size (h : IsE XP a x) : a.size = 12 := (isE_iff.1 h).1
theorem bnd (h : IsE XP a x) : Bnd a 16291530649 := IsV.bnd h
theorem cast (h : IsE XP a x) (e : x = y) : IsE XP a y := e ▸ h
theorem pow (ha : IsE XP a x) (r : Vec) (e : Nat) (hr : r.size = 12) (he : e < 2 ^ 32) :
    j_epow.Does O [e, 16291530649] [r, a] fun _ out => IsE XP (out 0) (scE * x ^ e) := epow_spec O Md.P extOk_P (hr.trans dimP.symm) ha he
theorem by' (ha : IsE XP a x) (hb : IsE XP b (scE * y)) : j_eby.Does O [16291530649] [a, b] fun _ out => IsE XP (out 0) (x * y) :=
  eby_spec O Md.P extOk_P ha hb
theorem mont (ha : IsE XP a x) (hb : IsE XP b (scE * y)) (r : Vec) (hr : r.size = 12) :
    j_emont.Does O [16291530649] [r, a, b] fun _ out => IsE XP (out 0) (x * y) := emont_spec O Md.P extOk_P (hr.trans dimP.symm) ha hb
theorem mul (ha : IsE XP a x) (hb : IsE XP b y) (r : Vec) (hr : r.size = 12) :
    j_emul.Does O [16291530649] [r, a, b] fun _ out => IsE XP (out 0) (x * y) := emul_spec O Md.P extOk_P (hr.trans dimP.symm) ha hb
theorem add (ha : IsE XP a x) (hb : IsE XP b y) : j_vadd.Does O [16291530649] [a, b] fun _ out => IsE XP (out 0) (x + y) :=
  (vadd_spec O Md.P ha hb).mono fun _ _ h => IsE.add Md.P extOk_P h
theorem sub (ha : IsE XP a x) (hb : IsE XP b y) : j_vsub.Does O [16291530649] [a, b] fun _ out => IsE XP (out 0) (x - y) :=
  (vsub_spec O Md.P ha hb).mono fun _ _ h => IsE.sub Md.P extOk_P h
theorem scale {c : Nat} {w : FP} (ha : IsE XP a x) (hc : c = (sc Fields.P * w).val) :
    j_vscale.Does O [c, 16291530649] [a] fun _ out => IsE XP (out 0) (XP.emb w * x) :=
  (vscale_spec O Md.P ha hc).mono fun _ _ h => IsE.smul Md.P extOk_P h
theorem one_sc : 1 = (sc Fields.P * (sc Fields.P)⁻¹).val := by
  have n := sc_ne Md.P
  rw [show sc Fields.P * (sc Fields.P)⁻¹ = 1 by grind]; rfl
theorem sc_sc : XP.emb (sc Fields.P)⁻¹ * scE = 1 := by
  have n := sc_ne Md.P
  rw [scE, ← XP.hom.mul, show (sc Fields.P)⁻¹ * sc Fields.P = 1 by grind, XP.hom.one]
theorem down (ha : IsE XP a (scE * x)) : j_vscale.Does O [1, 16291530649] [a] fun _ out => IsE XP (out 0) x :=
  (scale O ha one_sc).mono fun _ _ h => cast h (by have := sc_sc; grind)
theorem axpy {c : Nat} {w : FP} (ha : IsE XP a x) (hb : IsE XP b y) (hc : c = (sc Fields.P * w).val) :
    j_axpy.Does O [c, 16291530649] [a, b] fun _ out => IsE XP (out 0) (x + XP.emb w * y) :=
  (axpy_spec O Md.P ha hb hc).mono fun _ _ h => IsE.add Md.P extOk_P (h.congr fun k hk => by rw [XP.coord_smul _ _ _ hk])
theorem zero : IsE XP (zeros 12) 0 := isE_iff.2 ⟨size_zeros, fun k hk => by rw [rd_zeros, XP.coord_zero k (by rw [dimP]; exact hk)]; rfl⟩
theorem coord_one {k : Nat} (hk : k < 12) : XP.coord 1 k = if k = 0 then 1 else 0 := by
  have : XP.ofCoords (fun k => if k = 0 then 1 else 0) = 1 := by
    simp only [Ext.ofCoords, dimP, show List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] from rfl, lsum_cons, lsum_nil, Nat.reduceEqDiff, ↓reduceIte,
      XP.hom.one, XP.hom.zero]
    grind
  rw [← this, XP.coord_ofCoords _ _ (by rw [dimP]; exact hk)]
theorem succ {r : Nat} (ha : IsE XP a x) (hr : r < 16291530649) (e : (nat r : FP) = nat (rd a 0) + nat 1) : IsE XP (wr a 0 r) (x + 1) := by
  obtain ⟨s, v⟩ := isE_iff.1 ha
  refine isE_iff.2 ⟨by rw [size_wr, s], fun k hk => ?_⟩
  rw [XP.coord_add _ _ _ (by rw [dimP]; exact hk), coord_one hk, rd_wr]
  by_cases c : k = 0
  · subst c
    rw [if_pos (by omega), if_pos rfl, ← val_nat (p := Fields.P) hr, e, v 0 hk, nat_val]; rfl
  · rw [if_neg (by omega), if_neg c, Semiring.add_zero, v k hk]
end
theorem combw {r g : Vec} {x γ : EP} {n : Nat} {f : Nat → FP} {sx : Vec} {o : Nat} (hr : IsE XP r x) (hg : IsE XP g γ) (h : W8 sx o n f)
    (bs : Bnd sx 256) (o' l e : Nat) (hn : n < 2 ^ 32) (ho : o' = o) (hl : l = 8 * n) (he : e < 2 ^ 32) :
    j_combw.Does O [e, 8, 16291530649] [r, g, slice sx o' l] fun _ out =>
      IsE XP (out 0) (x + lsum (List.range n) fun t => γ ^ (e + t + 1) * XP.emb (f t)) := by
  subst ho hl
  have k := Wd.slice (p := Fields.P) h (u := o') (l := 8 * n) (Nat.le_refl _) (Nat.le_refl _) h.1
  rw [Nat.sub_self] at k
  exact combw_spec O Md.P extOk_P hr hg (.inl rfl) (size_slice h.1) k bs.slice he hn
theorem put_row {tl s : Vec} {o r v : Nat} (hs : s.size = 12) (h : 24 * r + o + 12 ≤ tl.size) :
    slice (splice tl (24 * r + o) s) (24 * v + o) 12 = if v = r then s else slice tl (24 * v + o) 12 := by
  split
  · next e => rw [e]; exact slice_splice_same hs h
  · exact slice_splice_out (by omega)
theorem same {a b : Vec} {o : Nat} {x : EP} (h : IsE XP (slice a o 12) x) (s : b.size = a.size) (e : ∀ k, k < 12 → rd b (o + k) = rd a (o + k)) :
    IsE XP (slice b o 12) x := slice_congr s e ▸ h
end T8

theorem _root_.Threshold.JCode.j_invE.size : j_invE.data.size = 13 := by decide
theorem invE_bits : ∀ i, i < 416 → rd j_invE.data (i / 2 ^ 5) / 2 ^ (31 - i % 2 ^ 5) % 2 ^ 1 = (16291530649 ^ 12 - 2) / 2 ^ (416 - (i + 1)) % 2 := by
  decide +kernel
theorem half_step (N j : Nat) : N / 2 ^ j = 2 * (N / 2 ^ (j + 1)) + N / 2 ^ j % 2 := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
theorem inv_pow {x : EP} (hx : x ≠ 0) : x ^ (16291530649 ^ 12 - 2) = x⁻¹ := by
  have h := pow_card_sub_one hx
  rw [spec_fields.1.2.2, show Fields.P ^ 12 - 1 = 16291530649 ^ 12 - 2 + 1 by decide +kernel, Semiring.pow_succ] at h
  generalize x ^ (16291530649 ^ 12 - 2) = y at h ⊢
  grind
theorem einv_spec {r a : Vec} {x : EP} (hr : r.size = 12) (ha : IsE XP a x) (hx : x ≠ 0) : j_einv.Does O [] [r, a] fun _ out => IsE XP (out 0) (scE * x⁻¹) := by
  have sa := T8.size ha
  have iv := inv_pow hx
  have z : (16291530649 ^ 12 - 2) / 2 ^ (416 - 0) = 0 := by decide +kernel
  have bits := invE_bits
  generalize 16291530649 ^ 12 - 2 = N at iv z bits
  vc_start
  vc_call T8.pow O ha
  have B := h_j_epow
  vc_call T8.pow O ha
  vc_for IsE XP r (scE * x ^ (N / 2 ^ (416 - i)))
  · rw [z]; exact h_j_epow
  · have e := half_step N (416 - (i + 1))
    rw [show 416 - (i + 1) + 1 = 416 - i by omega, ← bits i hi_i] at e
    vc_step 1
    vc_call T8.by' O inv inv
    vc_split
    · vc_call T8.by' O h_j_eby B
      vc
      refine T8.cast h_j_eby ?_
      rw [e, hc, Semiring.pow_add, Nat.two_mul, Semiring.pow_add]; grind
    · vc
      refine T8.cast h_j_eby ?_
      rw [show N / 2 ^ (416 - (i + 1)) = N / 2 ^ (416 - i) + N / 2 ^ (416 - i) by omega, Semiring.pow_add]; grind
  · vc
    rw [Nat.sub_self, Nat.pow_zero, Nat.div_one, iv] at inv
    exact inv

theorem pw2 (s y : EP) (m : Nat) : s * y ^ m * y ^ m = s * y ^ (m + m) := by rw [Semiring.pow_add]; grind
theorem pw3 (s y : EP) (m : Nat) : s * y ^ m * y ^ m * y ^ 1 = s * y ^ (m + m + 1) := by rw [Semiring.pow_add y (m + m) 1, Semiring.pow_add]; grind
theorem geo_add (x : EP) (m n : Nat) : lsum (List.range (m + n)) (fun h => x ^ (h + 1)) =
    lsum (List.range m) (fun h => x ^ (h + 1)) + lsum (List.range n) (fun h => x ^ (h + 1)) * x ^ m := by
  induction n with
  | zero => simp [Semiring.zero_mul, Semiring.add_zero]
  | succ n ih => rw [← Nat.add_assoc, lsum_range_succ, lsum_range_succ, ih, Nat.add_assoc, Semiring.pow_add]; grind
theorem geo_succ (x : EP) (m : Nat) : lsum (List.range (m + 1)) (fun h => x ^ (h + 1)) = (lsum (List.range m) (fun h => x ^ (h + 1)) + 1) * x := by
  rw [Nat.add_comm m 1, geo_add]
  simp only [List.range_one, lsum_cons, lsum_nil]; grind
theorem geo_spec {s a : Vec} {y : EP} {n : Nat} (hs : s.size = 12) (ha : IsE XP a y) (hn : n < 2 ^ 32) :
    j_cgeo.Does O [n] [s, a] fun _ out => IsE XP (out 0) (lsum (List.range n) fun h => y ^ (h + 1)) := by
  have sa := T8.size ha
  have hp := T8.md
  have fp := T8.fp
  vc_start
  vc_call T8.pow O ha
  have B := h_j_epow
  vc_call T8.pow O ha
  vc_step 1
  vc_for IsE XP s (lsum (List.range (n / 2 ^ (32 - i))) fun h => y ^ (h + 1)) ∧ IsE XP w (scE * y ^ (n / 2 ^ (32 - i)))
  · rw [show n / 2 ^ (32 - 0) = 0 from Nat.div_eq_of_lt hn, hs]; exact ⟨T8.zero, h_j_epow⟩
  · have e := half_step n (31 - i)
    rw [show 31 - i + 1 = 32 - i by omega] at e
    rw [show 32 - (i + 1) = 31 - i by omega]
    generalize n / 2 ^ (32 - i) = m at inv e
    vc_call T8.mont O inv.1 inv.2
    vc_call T8.add O inv.1 h_j_emont
    have S := T8.cast h_j_vadd (geo_add y m m).symm
    have bS := T8.bnd S
    vc_step 1
    vc_call T8.by' O inv.2 inv.2
    have V := h_j_eby
    vc_split
    · vc_step 2
      have S' := T8.succ S h_j_add.1 h_j_add.2
      vc_call T8.by' O S' B
      have S2 := h_j_eby
      vc_call T8.by' O V B
      vc
      rw [show n / 2 ^ (31 - i) = m + m + 1 by omega, geo_succ]
      exact ⟨T8.cast S2 (by grind), T8.cast h_j_eby (pw3 _ _ _)⟩
    · vc
      rw [show n / 2 ^ (31 - i) = m + m by omega]
      exact ⟨S, T8.cast V (pw2 _ _ _)⟩
  · vc
    rw [Nat.sub_self, Nat.pow_zero, Nat.div_one] at inv
    exact inv.1
end Threshold.JPf
