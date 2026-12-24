import Refine.Rime87.Proof.Keycheck.Turn
import Refine.Rime87.Proof.Keycheck.Psi
/-! # keycheck.rs: one turn of LogMgf -/
namespace Rime.Mldsa87.MaskedForm.Tie.Mgf
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime.Mldsa87.MaskedForm.Tie.Kern

theorem add64 {x y : I64} {a b : ℤ} (hx : x.val = a) (hy : y.val = b) (h : (a + b).natAbs ≤ 2 ^ 62) :
    x + y ⦃ z => z.val = a + b ⦄ := by
  subst hx hy; exact I64.add_spec (by scalar_tac) (by scalar_tac)
theorem sub64 {x y : I64} {a b : ℤ} (hx : x.val = a) (hy : y.val = b) (h : (a - b).natAbs ≤ 2 ^ 62) :
    x - y ⦃ z => z.val = a - b ⦄ := by
  subst hx hy; exact I64.sub_spec (by scalar_tac) (by scalar_tac)
theorem mul64 {x y : I64} {a b : ℤ} (hx : x.val = a) (hy : y.val = b) (h0 : 0 ≤ a * b) (h1 : a * b ≤ 2 ^ 62) :
    x * y ⦃ z => z.val = a * b ⦄ := by
  subst hx hy; exact I64.mul_spec (by scalar_tac) (by scalar_tac)
theorem k64 (k : Usize) (h : k.val ≤ 60) : lift (UScalar.hcast .I64 k) ⦃ y => y.val = k.val ⦄ :=
  UScalar.hcast_inBounds_spec .I64 k (by scalar_tac)
theorem k128 (k : Usize) (h : k.val ≤ 60) : lift (UScalar.hcast .I128 k) ⦃ y => y.val = k.val ⦄ :=
  UScalar.hcast_inBounds_spec .I128 k (by scalar_tac)
theorem rest257 {y : I128} (h0 : 0 ≤ y.val) (h1 : y.val ≤ 60) : 257#i128 - y ⦃ z => z.val = 257 - y.val ⦄ :=
  I128.sub_spec (by scalar_tac) (by scalar_tac)
theorem cut_table : ∀ i < 59, at' keycheck.CUT i = cut (i + 2) ∧ 0 ≤ cut (i + 2) ∧ cut (i + 2) ≤ 738 := by
  unfold keycheck.CUT; decide +kernel
theorem held_size (x : ℤ) : (held x).natAbs ≤ 2 ^ 27 := by unfold held; omega
theorem doubled {a : Array I64 128#usize} {e : Array I32 512#usize} {v : Vector ℤ 128} (h : ∀ m : Fin 128, m ≠ 0 → at' a m = v[m])
    (hz : Zeros e) (hl : Laid a 128 e) : Doubled e (turnF v) ∧ Small (2 ^ 27) (turnF v) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · show at' e k = _ ∧ at' e (256 + k) = _
    have := k.2
    rw [turnF_eq v _ h]
    split_ifs with p q
    · rcases p with p | p <;> rw [p]
      · exact ⟨hz.1, hz.2.2.1⟩
      · exact ⟨hz.2.1, hz.2.2.2⟩
    · exact ⟨(hl k (by omega) q).1, (hl k (by omega) q).2.2.1⟩
    · have := hl (256 - k) (by omega) (by omega)
      rw [show 256 - (256 - k.val) = k.val by omega, show 512 - (256 - k.val) = 256 + k.val by omega] at this
      exact ⟨this.2.1, by rw [neg_neg]; exact this.2.2.2⟩
  · rw [turnF_eq v _ h]
    split_ifs
    · simp
    · exact held_size _
    · rw [Int.natAbs_neg]; exact held_size _

theorem over_spec (x : U64) : keycheck.over_255 x ⦃ r => r.val = x.val / 255 ⦄ := by
  have : x.val < 2 ^ 64 := x.hBounds
  unfold keycheck.over_255
  simp only [lift, bind_tc_ok]
  have c : (UScalar.cast .U128 x).val = x.val := by simp
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  have e : z.val = x.val / 255 := by rw [hz, hy, c, Nat.shiftRight_eq_div_pow]; omega
  rw [UScalar.cast_val_eq, e]; exact Nat.mod_eq_of_lt (by simp; omega)
theorem step_spec (a : Array I64 128#usize) (e : Array I32 512#usize) (k : Usize) (v : Vector ℤ 128) (b : ℤ) (o : Bool)
    (h : ∀ m : Fin 128, m ≠ 0 → at' a m = v[m]) (ha : ∀ m, 1 ≤ m → m < 128 → (at' a m).natAbs ≤ 2 ^ 50) (he : Zeros e)
    (k0 : 2 ≤ k.val) (k1 : k.val ≤ 60) : keycheck.mgf_step a e k ⦃ r => Zeros r.2.2 ∧
      (∀ m : Fin 128, m ≠ 0 → at' r.2.1 m = (mgfStep (v, b, o) k.val).1[m]) ∧ (∀ m, 1 ≤ m → m < 128 → (at' r.2.1 m).natAbs ≤ 2 ^ 50) ∧
      (mgfStep (v, b, o) k.val).2.1 = b + r.1.1.val ∧ r.1.1.val.natAbs ≤ 2 ^ 40 ∧
      ((mgfStep (v, b, o) k.val).2.2 = true ↔ o = true ∧ 0 ≤ r.1.2.val) ⦄ := by
  unfold keycheck.mgf_step
  refine spec_bind (mirror_spec a e ha he) ?_
  rintro ⟨out, e1⟩ ⟨hz, hl, ho⟩
  dsimp only at hz hl ho ⊢
  obtain ⟨hd, hf⟩ := doubled h hz hl
  refine spec_bind (correlation_spec e1 _ hd hf le_rfl 0#usize (by decide)) fun en ⟨hE, E1⟩ => ?_
  replace hE : en.val = times (turnF v) (conj (turnF v)) 0 := hE
  have E0 : 0 ≤ en.val := hE ▸ times_conj_zero _
  refine spec_bind (IScalar.hcast_inBounds_spec .U64 en (by scalar_tac)) fun i hi => ?_
  refine spec_bind (over_spec i) fun i1 h1 => ?_
  replace h1 : i1.val = en.val.toNat / 255 := by rw [h1, ← hi]; rfl
  refine spec_bind (isqrt_spec i1 (by omega)) fun i2 h2 => ?_
  have s1 : i2.val < 2 ^ 28 := by rw [h2, Nat.sqrt_lt]; omega
  refine spec_bind (UScalar.hcast_inBounds_spec .I64 i2 (by scalar_tac)) fun i3 h3 => ?_
  refine spec_bind (mul64 (a := 2) rfl h3 (by omega) (by omega)) fun i4 h4 => ?_
  refine spec_bind (Usize.sub_spec (by simpa using k0)) fun i5 h5 => ?_
  replace h5 : i5.val + 2 = k.val := by scalar_tac
  refine spec_bind (index_at _ i5 (by show _ < 59; omega)) fun i6 h6 => ?_
  obtain ⟨t0, t1, t2⟩ := cut_table i5.val (by omega)
  rw [h5] at t0 t1 t2; rw [t0] at h6
  have c0 : 0 ≤ 2 * (i2.val : ℤ) * cut k.val := mul_nonneg (by omega) t1
  have c1 : 2 * (i2.val : ℤ) * cut k.val ≤ 2 ^ 29 * 738 := mul_le_mul (by omega) t2 t1 (by omega)
  refine spec_bind (mul64 h4 h6 c0 (by omega)) fun i7 h7 => ?_
  refine spec_bind (I64.ShiftRight_IScalar_spec i7 8#i32 (by decide) (by decide)) fun c ⟨hc, _⟩ => ?_
  replace hc : c.val = 2 * (i2.val : ℤ) * cut k.val / 2 ^ 8 := by rw [hc, h7, Scalar.shr_eq]; rfl
  refine spec_bind (k64 k k1) fun i8 h8 => ?_
  refine spec_bind (sub64 (b := 1) h8 rfl (by omega)) fun i9 h9 => ?_
  have d0 : 0 ≤ ((k.val : ℤ) - 1) * c.val := mul_nonneg (by omega) (by omega)
  have d1 : ((k.val : ℤ) - 1) * c.val ≤ 59 * 2 ^ 31 := mul_le_mul (by omega) (by omega) (by omega) (by omega)
  refine spec_bind (mul64 h9 rfl d0 (by omega)) fun i10 h10 => ?_
  refine spec_bind (excess_spec e1 c (fun m m0 m1 => (hl m m0 m1).1 ▸ held_size _) (by omega) (by omega)) fun i11 ⟨h11, x0, x1⟩ => ?_
  refine spec_bind (mul64 (a := 2) rfl rfl (by omega) (by omega)) fun i12 h12 => ?_
  refine spec_bind (add64 h10 h12 (by omega)) fun u hu => ?_
  refine spec_bind Psi.one_spec fun i13 h13 => spec_bind (mul64 (a := 8) rfl h13 (by omega) (by omega)) fun i14 h14 => ?_
  refine spec_bind (least_spec u i14) fun i15 h15 => ?_
  rw [h14] at h15
  refine spec_bind (psi_spec i15 (by omega) (by omega)) fun i16 ⟨h16, p0, p1⟩ => ?_
  refine spec_bind (Psi.mul (a := 2) rfl rfl (by omega) (by omega)) fun i17 h17 => ?_
  refine spec_bind (IScalar.ShiftLeft_IScalar_spec _ _ (by decide) (by decide)) fun i18 h18 => ?_
  replace h18 : i18.val = 2 ^ 40 := h18.1.trans (by decide)
  refine spec_bind (k128 k k1) fun i19 h19 => ?_
  refine spec_bind (rest257 (by omega) (by omega)) fun i20 h20 => ?_
  replace h20 : i20.val = 257 - (k.val : ℤ) := by rw [h20, h19]
  refine spec_bind (I128.div_spec (by omega) (by omega)) fun i21 h21 => ?_
  rw [h18, h20, Int.tdiv_eq_ediv_of_nonneg (by norm_num)] at h21
  have q0 : 0 ≤ i21.val := h21 ▸ Int.ediv_nonneg (by norm_num) (by omega)
  have q1 : i21.val < 2 ^ 33 - 1 := h21 ▸ Int.ediv_lt_of_lt_mul (by omega) (by omega)
  refine spec_bind (Psi.add (b := 1) rfl rfl (by omega) (by omega)) fun i22 h22 => ?_
  have r0 : 0 ≤ 2 * i16.val * (i21.val + 1) := mul_nonneg (by omega) (by omega)
  have r1 : 2 * i16.val * (i21.val + 1) ≤ 2 ^ 38 * (2 ^ 33 - 1) := mul_le_mul (by omega) (by omega) (by omega) (by omega)
  refine spec_bind (Psi.mul h17 h22 r0 (by omega)) fun i23 h23 => spec_bind (Psi.shr h23 _ 40 rfl (by omega)) fun i24 h24 => ?_
  refine spec_bind (Psi.add (b := 1) h24 rfl (by omega) (by omega)) fun sc hs => ?_
  have s0 : 0 ≤ sc.val ∧ sc.val ≤ 2 ^ 31 := by omega
  refine spec_bind (grow_spec e1 _ hd hf sc (by omega) a) fun a1 hg => ?_
  refine spec_bind (k64 k k1) fun i25 h25 => ?_
  refine spec_bind (sub64 (b := 1) h25 rfl (by omega)) fun i26 h26 => ?_
  refine spec_bind (Pₘ := fun y => y.val = en.val) ((spec_ok _).2 (cast128 en)) fun i27 h27 => ?_
  have w0 : 0 ≤ sc.val * en.val := mul_nonneg s0.1 E0
  have w1 : sc.val * en.val ≤ 2 ^ 31 * 2 ^ 62 := mul_le_mul s0.2 (by omega) E0 (by omega)
  refine spec_bind (Psi.mul rfl h27 w0 (by omega)) fun i28 h28 => spec_bind (Psi.shr h28 _ 60 rfl (by omega)) fun i29 h29 => ?_
  refine spec_bind (Pₘ := fun y => y.val = i29.val) ((spec_ok _).2 (cast_down i29 (by omega))) fun i30 h30 => ?_
  rw [h29] at h30
  refine spec_bind (add64 (b := 1) h30 rfl (by omega)) fun i31 h31 => ?_
  have y0 : 0 ≤ ((k.val : ℤ) - 1) * (sc.val * en.val / 2 ^ 60 + 1) := mul_nonneg (by omega) (by omega)
  have y1 : ((k.val : ℤ) - 1) * (sc.val * en.val / 2 ^ 60 + 1) ≤ 59 * 2 ^ 34 := mul_le_mul (by omega) (by omega) (by omega) (by omega)
  refine spec_bind (mul64 h26 h31 y0 (by omega)) fun i32 h32 => ?_
  refine spec_bind Psi.one_spec fun i33 h33 => spec_bind (mul64 (a := 8) rfl h33 (by omega) (by omega)) fun i34 h34 => ?_
  refine spec_bind (sub64 h34 rfl (by omega)) fun i35 h35 => ?_
  have hg' (m : Fin 128) (hm : m ≠ 0) : 1 ≤ m.val := Nat.pos_of_ne_zero fun e => hm (Fin.ext e)
  obtain ⟨g1, g2, g3⟩ := mgfStep_parts v b o k.val (at' e1) (fun m hm => by rw [(hl m (hg' m hm) m.2).1, h m hm]) hE
    (c := c.val) (by rw [hc, h2, h1]) (u := u.val) (by rw [hu, h11]) (sc := sc.val) (by rw [hs, h16, h15, h21])
  simp only [Std.lift, bind_tc_ok, spec_ok]
  refine ⟨hz, fun m hm => ?_, fun m m0 m1 => ?_, by rw [g2, h32], by omega, ?_⟩
  · rw [g1 m hm]
    exact ((hg (m.castLE (by decide)) (hg' m hm) m.2).1).trans (by rw [← (hd (m.castLE (by decide))).1]; rfl)
  · exact (hg ⟨m, by omega⟩ m0 m1).2.trans (by norm_num)
  · rw [g3, or_nonneg, ho, h35]
    refine and_congr_right fun _ => and_congr ⟨fun p m m0 m1 => ?_, fun p m hm => h m hm ▸ p m (hg' m hm) m.2⟩ (by omega)
    have : (⟨m, m1⟩ : Fin 128) ≠ 0 := Fin.ne_of_val_ne (by show m ≠ 0; omega)
    exact (h _ this).symm ▸ p _ this
end Rime.Mldsa87.MaskedForm.Tie.Mgf
