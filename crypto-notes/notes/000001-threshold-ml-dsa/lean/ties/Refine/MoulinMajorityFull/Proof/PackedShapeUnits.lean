import Refine.MoulinMajorityFull.Proof.PackedShapeSyl
import Refine.MoulinMajorityFull.Proof.PackedShapeUnitsRow
open Moulin MoulinMajority.Check MoulinMajority.Packed
open moulin_majority_full.hadamard
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority

theorem over_256_spec : packed.units.OVER_256 ⦃ r => FpOk r ∧ fpOf r = (256 : Fp)⁻¹ ⦄ := by
  have hs : SYLVESTER.val = 256 := by unfold SYLVESTER; rfl
  unfold packed.units.OVER_256 field.Fp.residue
  simp only [P_eq, bind_tc_ok, Std.lift]
  have hc : (UScalar.cast UScalarTy.U64 SYLVESTER).val = 256 := by simp [hs]
  step*
  have e : i5.val = 16412208652801 := by simp_all
  refine ⟨by unfold FpOk; rw [e]; simp [P], ?_⟩
  unfold fpOf; rw [e]
  exact eq_inv_of_mul_eq_one_left (by decide)

theorem sub_mod_le_unitPlace (k y : ℕ) : y - y % (ceilDiv 256 k * k) ≤ unitPlace k y := by
  unfold unitPlace; simp only []; exact Nat.le_add_right_of_le (Nat.le_add_right _ _)

theorem stage_mix (y : ℕ → Fp) {p : ℕ} (hp : p < 256) :
    ((Mixer.stage (fun j => (y j).valMinAbs) 256 p : ℤ) : Fp) = Packed.mix y p := by
  unfold Mixer.stage Packed.mix
  rw [if_pos hp, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.zero_add, smul_eq_mul]
  congr 1
  unfold Mixer.syl
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.2 h)]; simp
  · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]; simp

theorem stage_bound (F : ℕ → ℤ) (hF : ∀ j, |F j| ≤ 8238285127680) (p : ℕ) :
    |Mixer.stage F 256 p| ≤ 128 * 16476570255361 := by
  unfold Mixer.stage
  calc |∑ j ∈ Finset.range 256, Mixer.syl (p % 256) j * F (256 * (p / 256) + j)|
      ≤ ∑ j ∈ Finset.range 256, |Mixer.syl (p % 256) j * F (256 * (p / 256) + j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 256, (8238285127680 : ℤ) := by
        apply Finset.sum_le_sum; intro j hj
        rw [abs_mul, Mixer.syl_abs, one_mul]
        exact hF _
    _ ≤ 128 * 16476570255361 := by simp

@[step] theorem mix_units_spec (k : Usize) (x : Slice field.Fp) (factor : field.Fp) (hk : 2 ≤ k.val) (hk' : k.val ≤ 256)
    (hx : x.val.length % (ceilDiv 256 k.val * k.val) = 0) (hb : x.val.length + 512 ≤ Usize.max)
    (hok : ∀ y ∈ x.val, FpOk y) (hf : FpOk factor) :
    packed.units.mix_units k x factor ⦃ r => r.val.length = x.val.length ∧ (∀ y ∈ r.val, FpOk y) ∧
      ∀ U p, U < x.val.length / (ceilDiv 256 k.val * k.val) → p < ceilDiv 256 k.val * k.val →
        fpAt r.val (unitPlace k.val (ceilDiv 256 k.val * k.val * U + p)) =
          if p < 256 then fpOf factor * Packed.mix (fun v => fpAt x.val (unitPlace k.val (ceilDiv 256 k.val * k.val * U + v))) p
          else fpAt x.val (unitPlace k.val (ceilDiv 256 k.val * k.val * U + p)) ⦄ := by
  have hsy : SYLVESTER.val = 256 := by unfold SYLVESTER; rfl
  have hck' := le_per_mul k.val (by omega)
  have hck := per_mul_le k.val (by omega)
  set S := ceilDiv 256 k.val * k.val with hS
  have hS0 : 0 < S := by omega
  unfold packed.units.mix_units packed.units.unit_width
  step with pk_div_ceil_spec SYLVESTER k (by omega) as ⟨c, hc⟩
  rw [hsy] at hc
  simp only [massert, show k ≥ 2#usize from (UScalar.le_equiv _ _).2 hk, if_true, bind_tc_ok]
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = S := by rw [hi1, hc]
  step as ⟨i2, hi2⟩
  have hi2z : i2 = 0#usize := (UScalar.eq_equiv _ _).2 (by rw [hi2, hi1', Slice.len_val]; simpa using hx)
  simp only [hi2z, if_true, bind_tc_ok]
  step with alloc.vec.from_elem_spec core.clone.CloneI64 0#i64 SYLVESTER rfl as ⟨v0, hv0, hv0'⟩
  simp only [secret.Secret.new, bind_tc_ok]
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have hi5' : i5.val = x.val.length / S := by rw [hi5, hi4, hc, Slice.len_val]
  have vb : ∀ a : Fp, |(a.valMinAbs : ℤ)| ≤ 8238285127680 := fun a => by
    have h := ZMod.natAbs_valMinAbs_le a
    have : (P : ℕ) / 2 = 8238285127680 := by norm_num [P]
    rw [Int.abs_eq_natAbs]; exact_mod_cast this ▸ h
  refine Turns.span_loop _ (fun U (st : Slice field.Fp × secret.Secret (alloc.vec.Vec I64)) =>
    st.1.val.length = x.val.length ∧ (∀ y ∈ st.1.val, FpOk y) ∧ (show alloc.vec.Vec I64 from st.2).val.length = 256 ∧
    (∀ U' < U, ∀ p < S, fpAt st.1.val (unitPlace k.val (S * U' + p)) = if p < 256 then
      fpOf factor * Packed.mix (fun v => fpAt x.val (unitPlace k.val (S * U' + v))) p else fpAt x.val (unitPlace k.val (S * U' + p))) ∧
    ∀ y, S * U ≤ y → fpAt st.1.val y = fpAt x.val y) _ _ _ _ (by simp)
    ⟨rfl, hok, by show v0.val.length = 256; rw [hv0, List.length_replicate, hsy], fun U' hU' => absurd hU' (by simp), fun y _ => rfl⟩ ?_ ?_
  · rintro u it it' ⟨w, row⟩ hu e ⟨h1, h2, h3, h4, h5⟩
    have hu1 : S * (u.val + 1) ≤ x.val.length := by
      have : u.val + 1 ≤ x.val.length / S := by rw [← hi5']; exact hu
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hS0).1 this
    simp only [packed.units.mix_units_loop0.body, e, bind_tc_ok]
    step with gather_spec k w c u row hk hk' hc (by rw [h1]; exact hu1) (by rw [h1]; exact hb) h2 h3 as ⟨r1, hr1⟩
    simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    step with sylvester256_spec (alloc.vec.Vec.slice r1) hr1 (fun i _ => (vb _).trans (by norm_num)) as ⟨s1, hs1⟩
    have hG : ∀ p < 256, |Mixer.stage (fun p => (fpAt w.val (unitPlace k.val (S * u.val + p))).valMinAbs) 256 p| ≤
        128 * 16476570255361 := fun p _ => stage_bound _ (fun j => vb _) p
    step with scatter_spec k w factor c u ({ slice := s1 } : alloc.vec.Vec I64) _ hk hk' hc (by rw [h1]; exact hu1)
      (by rw [h1]; exact hb) h2 hf hs1 hG as ⟨x1, q1, q2, q3, q4⟩
    have UPx : ∀ U p, p < S → unitPlace k.val (S * U + p) = S * U + (k.val * (p % ceilDiv 256 k.val) + p / ceilDiv 256 k.val) ∧
        k.val * (p % ceilDiv 256 k.val) + p / ceilDiv 256 k.val < S := fun U p hp => by
      have := unitPlace_unit (k := k.val) (by omega) U p (by rw [hS] at hp; exact hp); rw [← hS] at this; exact this
    have UPu := fun p (hp : p < S) => UPx u.val p hp
    have hge : ∀ v, S * u.val ≤ unitPlace k.val (S * u.val + v) := fun v => by
      have h1 : S * u.val ≤ (S * u.val + v) - (S * u.val + v) % S := by
        rw [Nat.mul_add_mod]; have := Nat.mod_le v S; omega
      exact h1.trans (by rw [hS]; exact sub_mod_le_unitPlace _ _)
    have hfun : (fun v => fpAt w.val (unitPlace k.val (S * u.val + v))) =
        (fun v => fpAt x.val (unitPlace k.val (S * u.val + v))) := by funext v; exact h5 _ (hge v)
    refine ⟨_, rfl, q1.trans h1, q2, hs1.1, fun U' hU' p hp => ?_, fun y hy => ?_⟩
    · by_cases eU : U' = u.val
      · subst eU
        by_cases hp2 : p < 256
        · rw [if_pos hp2, q3 p hp2, mul_comm, stage_mix _ hp2]
          rw [hfun]
        · rw [if_neg hp2, q4 _ (fun q hq e => by
            have := unitPlace_inj (k := k.val) (by omega) u.val hp (by omega) e; omega)]
          exact h5 _ ((UPu p hp).1 ▸ Nat.le_add_right _ _)
      · have hU'' : U' < u.val := by omega
        have hlt : unitPlace k.val (S * U' + p) < S * u.val := by
          rw [(UPx U' p hp).1]
          have := (UPx U' p hp).2
          have : S * (U' + 1) ≤ S * u.val := Nat.mul_le_mul_left _ hU''
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        rw [q4 _ (fun q hq e => absurd hlt (by rw [e, (UPu q (by omega)).1]; exact Nat.not_lt.2 (Nat.le_add_right _ _)))]
        exact h4 U' hU'' p hp
    · have hy' : S * u.val ≤ y := by rw [Nat.mul_add, Nat.mul_one] at hy; omega
      rw [q4 _ (fun q hq e => by
        rw [e, (UPu q (by omega)).1] at hy
        have := (UPu q (by omega)).2
        rw [Nat.mul_add, Nat.mul_one] at hy; omega)]
      exact h5 y hy'
  · rintro it it' ⟨w, row⟩ e ⟨h1, h2, h3, h4, h5⟩
    simp only [packed.units.mix_units_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, fun U p hU hp => ?_⟩
    exact h4 U (by rw [hi5']; exact hU) p hp
end Refine.MoulinMajorityFull.Packed
