import Refine.Glaze.Proof.Sizes
import Refine.Glaze.Proof.Normal
import Refine.Glaze.Proof.Link
import Refine.Glaze.Statement.Parts.Score
/-! # The score's programs -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

/-- The sizes of the parts of the padded score. -/
theorem padded_sizes {inverse b : ℤ} {kc : R} {x : Latent} (h0 : 0 ≤ b) (hb : b < 2 ^ 16) (i0 : 0 ≤ inverse) (i1 : inverse < 2 ^ 108)
    (hx : ranges.latent x) (hk : sq kc.toList ≤ b ^ 2) :
    (∀ i : Fin 256, |kc[i]| ≤ 2 ^ 16) ∧ (∀ i : ℕ, |x.g[i]!| ≤ 2 ^ 91) ∧
    (Nat.sqrt ((b ^ 2 - sq kc.toList).toNat * 2 ^ 160) : ℤ) ≤ 2 ^ 96 ∧ |∑ i : Fin 256, kc[i] * x.g[i.val]!| ≤ 2 ^ 115 ∧
    |rounded ((Nat.sqrt ((b ^ 2 - sq kc.toList).toNat * 2 ^ 160) : ℤ) * x.g[256]!) 80| ≤ 2 ^ 107 ∧
    |rounded (b ^ 2 * 2 ^ 32 * inverse) 79| ≤ 2 ^ 93 := by
  have b2 : b ^ 2 ≤ (2 ^ 16) ^ 2 := pow_le_pow_left₀ h0 hb.le 2
  have k : ∀ i : Fin 256, |kc[i]| ≤ 2 ^ 16 := fun i => abs_le_sq (by norm_num) (hk.trans b2) (by simp)
  have g : ∀ i : ℕ, |x.g[i]!| ≤ 2 ^ 91 := get_le_sq (by norm_num) (hx.2.2.2.trans (by norm_num))
  have s0 := sq_nonneg' kc.toList
  have r : (Nat.sqrt ((b ^ 2 - sq kc.toList).toNat * 2 ^ 160) : ℤ) ≤ 2 ^ 96 := by
    have : (b ^ 2 - sq kc.toList).toNat * 2 ^ 160 ≤ 2 ^ 96 * 2 ^ 96 := by
      have : (b ^ 2 - sq kc.toList).toNat ≤ 2 ^ 32 := by omega
      omega
    have := Nat.sqrt_le_sqrt this
    rw [Nat.sqrt_eq] at this
    exact_mod_cast this
  refine ⟨k, g, r, ?_, rounded_le (by norm_num) ?_, rounded_le (by norm_num) ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ 16 * 2 ^ 91) fun i _ => abs_mul_le (k i) (g i)).trans (by simp)
  · exact (abs_mul_le (A := 2 ^ 96) (by rwa [abs_of_nonneg (by positivity)]) (g 256)).trans (by norm_num)
  · refine (abs_mul_le (A := 2 ^ 64) (B := 2 ^ 108) ?_ (by rw [abs_of_nonneg i0]; exact i1.le)).trans (by norm_num)
    rw [abs_of_nonneg (by positivity)]; linarith

theorem padded_range {inverse b : ℤ} {kc : R} {x : Latent} (h0 : 0 ≤ b) (hb : b < 2 ^ 16) (i0 : 0 ≤ inverse) (i1 : inverse < 2 ^ 108)
    (hx : ranges.latent x) (hk : sq kc.toList ≤ b ^ 2) : |Score.padded inverse b kc x| ≤ 2 ^ 98 := by
  obtain ⟨-, -, -, d, r, h⟩ := padded_sizes h0 hb i0 i1 hx hk
  simp only [Score.padded, abs_neg]
  refine rounded_le (by norm_num) ((abs_mul_le (A := 2 ^ 116) (B := 2 ^ 108) ?_ (by rw [abs_of_nonneg i0]; exact i1.le)).trans (by norm_num))
  rw [abs_le] at d r h ⊢
  constructor <;> linarith [d.1, d.2, r.1, r.2, h.1, h.2]

theorem padded_loop_spec (kc : Ints) (x : latent.Latent) (hl : x.g.val.length = 257) (hk : ∀ i : Fin 256, |(ip kc)[i]| ≤ 2 ^ 16)
    (hg : ∀ i : ℕ, |(latentOf x).g[i]!| ≤ 2 ^ 91) :
    score.padded_loop ⟨0#usize, ring.N⟩ kc x 0#i128 0#i128 ⦃ r => r.1 = x ∧ r.2.1.val = sq (ip kc).toList ∧
      r.2.2.val = ∑ i : Fin 256, (ip kc)[i] * (latentOf x).g[i.val]! ⦄ := by
  have hN := N_val
  unfold score.padded_loop
  refine index_loop _ (fun t s => s.1.val = ∑ j ∈ Finset.range t, (kc.val[j]!).val ^ 2 ∧ |s.1.val| ≤ (t : ℤ) * 2 ^ 32 ∧
    s.2.val = ∑ j ∈ Finset.range t, (kc.val[j]!).val * (latentOf x).g[j]! ∧ |s.2.val| ≤ (t : ℤ) * 2 ^ 107) _ _ _ _ (by simp)
    ⟨rfl, by simp, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨n, dot⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < 256 := hN ▸ hi
    dsimp only at h1 h2 h3 h4
    simp only [score.padded_loop.body, e, bind_tc_ok, lift]
    have small := hk ⟨i.val, hi⟩
    rw [Fin.getElem_fin, ip_get] at small
    step with Mldsa.read_spec kc i (by simpa using hi) as ⟨u, eu⟩
    step with Mldsa.read_spec kc i (by simpa using hi) as ⟨v, ev⟩
    rw [← eu] at ev small
    rw [ev]
    have s2 := abs_mul_le small small
    have hi' : (i.val : ℤ) ≤ 255 := by omega
    have a1 := abs_le.1 s2
    have a2 := abs_le.1 h2
    have a4 := abs_le.1 h4
    have cu := cast_up u
    step as ⟨p, ep⟩
    rw [cu] at ep
    step as ⟨n', en⟩
    step with Mldsa.read_spec kc i (by simpa using hi) as ⟨w, ew⟩
    rw [← eu] at ew
    rw [ew]
    step as ⟨gi, eg⟩
    have eg' : (latentOf x).g[i.val]! = gi.val := by rw [eg]; exact ints_get _ _ (by omega)
    have s3 := abs_mul_le small (eg' ▸ hg i.val)
    step with times_spec _ gi (by rw [cu]; exact s3.trans_lt (by norm_num)) as ⟨m, em⟩
    rw [cu] at em
    have a3 := abs_le.1 s3
    step as ⟨d', ed⟩
    refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [Finset.sum_range_succ, ← h1, ← eu, en, ep, sq_eq]
    · rw [en, ep, abs_le]; push_cast; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    · rw [Finset.sum_range_succ, ← h3, ← eu, ed, em, eg']
    · rw [ed, em, abs_le]; push_cast; constructor <;> linarith [a3.1, a3.2, a4.1, a4.2]
  · rintro it it' ⟨n, dot⟩ e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h3
    simp only [score.padded_loop.body, e, bind_tc_ok]
    rw [hN] at h1 h3
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, ?_⟩
    · show n.val = _
      rw [h1, sq, Finset.sum_range, ← List.sum_ofFn]
      refine congrArg List.sum (List.ext_getElem (by rw [List.length_ofFn, List.length_map, Vector.length_toList]) fun j j1 j2 => ?_)
      rw [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList, ip_get]
    · show dot.val = _
      rw [h3, Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => by rw [Fin.getElem_fin, ip_get]

theorem padded_spec (d : params.Derived) (kc x) (hd : Scaled d) (hx : ranges.latent (latentOf x))
    (hk : sq (ip kc).toList ≤ d.b.val ^ 2) :
    score.padded d kc d.b x ⦃ θ => θ.val = Score.padded d.inverse_scale.val d.b.val (ip kc) (latentOf x) ⦄ := by
  obtain ⟨h0, hb, i0, i1⟩ := hd
  obtain ⟨k, g, rt, dt, r1, r2⟩ := padded_sizes h0 hb i0 i1 hx hk
  have fin := padded_range h0 hb i0 i1 hx hk
  have hl : x.g.val.length = 257 := by simpa [latentOf] using hx.1
  have s0 := sq_nonneg' (ip kc).toList
  have b2 : d.b.val ^ 2 ≤ (2 ^ 16) ^ 2 := pow_le_pow_left₀ h0 hb.le 2
  have hB := bits_val
  have hD := dim_val
  have hI : params.INVERSE_BITS.val = 126 := by simp [params.INVERSE_BITS]
  unfold score.padded
  step with padded_loop_spec kc x hl k g as ⟨y, n2, dot, ey, en, ed⟩
  subst ey
  simp only [lift, bind_tc_ok]
  have cb := cast_up d.b
  have := sq_eq d.b.val
  step as ⟨bb, ebb⟩
  rw [cb, ← sq_eq] at ebb
  step as ⟨room, er⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  have v6 : i6.val = (d.b.val ^ 2 - sq (ip kc).toList).toNat * 2 ^ 32 := by
    have c : (IScalar.hcast .U128 room).val = (d.b.val ^ 2 - sq (ip kc).toList).toNat := by
      rw [IScalar.hcast_val_eq, er, ebb, en, Int.emod_eq_of_lt (by omega) (by simp only [UScalarTy.numBits]; omega)]
    rw [e6, c, show i5.val = 32 by omega, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
  step as ⟨i7, e7⟩
  have v7 : (i7.val : ℤ) = Nat.sqrt ((d.b.val ^ 2 - sq (ip kc).toList).toNat * 2 ^ 160) := by
    rw [e7, v6, Nat.add_zero, Nat.mul_assoc, ← pow_add]
  have vr : (UScalar.hcast .I128 i7).val = Nat.sqrt ((d.b.val ^ 2 - sq (ip kc).toList).toNat * 2 ^ 160) := by
    rw [UScalar.hcast_val_eq, v7]
    exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  step as ⟨i8, e8⟩
  have v8 : i8.val = d.b.val ^ 2 * 2 ^ 32 := by
    have sq0 := sq_nonneg d.b.val
    rw [e8, ebb, shl_eq]
    generalize d.b.val ^ 2 = B at b2 sq0
    exact bmod128 (abs_lt.2 ⟨by omega, by omega⟩)
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  have v11 : i11.val = 79 := by omega
  step with mul_shift_spec i8 d.inverse_scale i11 (by omega) (by omega) (by rw [v8, v11]; exact r2.trans_lt (by norm_num)) as ⟨half, eh⟩
  rw [v8, v11] at eh
  step as ⟨i12, e12⟩
  step as ⟨i13, e13⟩
  have v13 : (latentOf y).g[256]! = i13.val := by
    rw [e13]; simp only [show i12.val = 256 by omega]; exact ints_get _ _ (by omega)
  step with mul_shift_spec _ i13 latent.BITS (by omega) (by omega) (by rw [vr, hB, ← v13]; exact r1.trans_lt (by norm_num)) as ⟨i14, e14⟩
  rw [vr, hB, ← v13] at e14
  rw [← e14] at r1; rw [← eh] at r2; rw [← ed] at dt
  have a1 := abs_le.1 r1
  have a2 := abs_le.1 r2
  have a3 := abs_le.1 dt
  step as ⟨i15, e15⟩
  step as ⟨sum, es⟩
  have key : Score.padded d.inverse_scale.val d.b.val (ip kc) (latentOf y) = -rounded (sum.val * d.inverse_scale.val) 126 := by
    simp only [Score.padded]; rw [es, e15, ed, e14, eh]
  rw [key, abs_neg] at fin
  step with mul_shift_spec sum d.inverse_scale params.INVERSE_BITS (by omega) (by omega)
    (by rw [hI]; exact fin.trans_lt (by norm_num)) as ⟨i16, e16⟩
  rw [hI] at e16
  rw [← e16] at fin
  have := abs_le.1 fin
  step as ⟨z, ez⟩
  rw [ez, key, e16]

theorem pads : Pads := ⟨padded_spec, fun _ _ _ h hx hk =>
  (padded_range h.1 h.2.1 h.2.2.1 h.2.2.2 hx hk).trans_lt (by norm_num)⟩

theorem inUnits_le {θ z : ℤ} (h : ranges.theta θ) (hz : |z| < 2 ^ 84) :
    |θ * 2 ^ 14 + z - 2 ^ 65| ≤ 2 ^ 115 ∧ |Score.inUnits θ z| ≤ 2 ^ 117 := by
  have h : |θ| < 2 ^ 100 := h
  have a := abs_lt.1 h
  have b := abs_lt.1 hz
  have s : |θ * 2 ^ 14 + z - 2 ^ 65| ≤ 2 ^ 115 := abs_le.2 ⟨by omega, by omega⟩
  exact ⟨s, rounded_le (by norm_num) ((abs_mul_le (B := 2 ^ 120) s (by norm_num [Score.perNat])).trans (by norm_num))⟩

theorem in_units_spec (θ z : I128) (h : ranges.theta θ.val) (hz : |z.val| < 2 ^ 84) :
    score.in_units θ z ⦃ r => r.val = Score.inUnits θ.val z.val ⦄ := by
  obtain ⟨s, u⟩ := inUnits_le h hz
  have h : |θ.val| < 2 ^ 100 := h
  have a := abs_lt.1 h
  have b := abs_lt.1 hz
  have hB := bits_val
  have hD : params.DITHER_LOG2.val = 14 := by simp [params.DITHER_LOG2]
  have hN : params.NAT_BITS.val = 80 := by simp [params.NAT_BITS]
  have hU : score.UNIT_BITS.val = 56 := by simp [score.UNIT_BITS]
  have hP : params.UNITS_PER_NAT.val = Score.perNat := by simp [params.UNITS_PER_NAT, Score.perNat]
  have fine : score.in_units.FINE ⦃ r => r.val = 94 ⦄ := by unfold score.in_units.FINE; step; omega
  unfold score.in_units
  step as ⟨i, ei⟩
  have vi : i.val = θ.val * 2 ^ 14 := by rw [ei, hD, shl_eq]; exact bmod128 (abs_lt.2 ⟨by omega, by omega⟩)
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step with fine as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  have v6 : i6.val = 2 ^ 65 := by rw [e6, show i5.val = 65 by omega, shl_eq]; exact (bmod128 (by norm_num)).trans (by norm_num)
  step as ⟨sum, es⟩
  step with fine as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  have v9 : i9.val = 118 := by omega
  have vs : sum.val = θ.val * 2 ^ 14 + z.val - 2 ^ 65 := by omega
  step with mul_shift_spec sum params.UNITS_PER_NAT i9 (by omega) (by omega)
    (by rw [vs, hP, v9]; exact u.trans_lt (by norm_num)) as ⟨r, er⟩
  rw [er, vs, hP, v9]; rfl

theorem dithered_le {θ z : ℤ} (h : ranges.theta θ) (hz : |z| < 2 ^ 84) : |roundedUp (Score.inUnits θ z) 56| ≤ 2 ^ 61 :=
  roundedUp_le (by norm_num) ((inUnits_le h hz).2.trans (by norm_num))

theorem dithers : Dithers := by
  refine ⟨fun d f i θ hd hθ => ?_, ?_⟩
  · unfold score.dithered Score.dithered
    refine Runs.map (standard_runs d hd) ?_
    rintro ⟨z, d'⟩ ⟨y, j⟩ hy ⟨e, g⟩
    have hz := (standard_le hy).1
    dsimp only at e g hz ⊢
    rw [← e] at hz ⊢
    have u := abs_le.1 (inUnits_le hθ hz).2
    have w := dithered_le hθ hz
    have hU : score.UNIT_BITS.val = 56 := by simp [score.UNIT_BITS]
    step with in_units_spec θ z hθ hz as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have v3 : i3.val = 2 ^ 55 := by rw [e3, show i2.val = 55 by omega, shl_eq]; exact (bmod128 (by norm_num)).trans (by norm_num)
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have v5 : i5.val = roundedUp (Score.inUnits θ.val z.val) 56 := by rw [e5, hU, Scalar.shr_eq, e4, e1, v3]; rfl
    step as ⟨i6, e6⟩
    exact ⟨by rw [e6, cast_down (by rw [v5]; exact w.trans_lt (by norm_num)), v5], g⟩
  · rintro θ f i hθ y hy
    obtain ⟨⟨z, j⟩, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨(dithered_le hθ (standard_le hz).1).trans_lt (by norm_num), (standard_le hz).2⟩

end Refine.Glaze
