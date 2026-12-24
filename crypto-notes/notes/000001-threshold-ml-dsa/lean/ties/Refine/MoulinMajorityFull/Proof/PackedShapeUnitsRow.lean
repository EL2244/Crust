import Refine.MoulinMajorityFull.Proof.CodeLoop
import Refine.MoulinMajorityFull.Proof.MixerLayer
import Refine.MoulinMajorityFull.Proof.PackedShapeLayout
import Rust.MoulinMajorityFull.Funs.PackedUnits
open Moulin MoulinMajority.Check
open moulin_majority_full.hadamard
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority Refine.MoulinMajorityFull.Circ
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)

def fpAt (l : List field.Fp) (y : ℕ) : Fp := (l.map fpOf).getD y 0

theorem unitPlace_unit {k : ℕ} (hk : 0 < k) (U p : ℕ) (hp : p < ceilDiv 256 k * k) :
    unitPlace k (ceilDiv 256 k * k * U + p) = ceilDiv 256 k * k * U + (k * (p % ceilDiv 256 k) + p / ceilDiv 256 k) ∧
      k * (p % ceilDiv 256 k) + p / ceilDiv 256 k < ceilDiv 256 k * k := by
  have hc := per_pos k hk
  have hs : p / ceilDiv 256 k < k := by rw [Nat.div_lt_iff_lt_mul hc]; linarith
  have hi : p % ceilDiv 256 k < ceilDiv 256 k := Nat.mod_lt _ hc
  refine ⟨?_, by nlinarith⟩
  unfold unitPlace
  simp only []
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  omega
theorem unitPlace_inj {k : ℕ} (hk : 0 < k) (U : ℕ) {p q : ℕ} (hp : p < ceilDiv 256 k * k) (hq : q < ceilDiv 256 k * k)
    (e : unitPlace k (ceilDiv 256 k * k * U + p) = unitPlace k (ceilDiv 256 k * k * U + q)) : p = q := by
  rw [(unitPlace_unit hk U p hp).1, (unitPlace_unit hk U q hq).1] at e
  have hc := per_pos k hk
  have a1 : p / ceilDiv 256 k < k := by rw [Nat.div_lt_iff_lt_mul hc]; linarith
  have a2 : q / ceilDiv 256 k < k := by rw [Nat.div_lt_iff_lt_mul hc]; linarith
  have e' : k * (p % ceilDiv 256 k) + p / ceilDiv 256 k = k * (q % ceilDiv 256 k) + q / ceilDiv 256 k := by omega
  have h1 : p / ceilDiv 256 k = q / ceilDiv 256 k := by
    have := congrArg (· % k) e'; simp [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at this; exact this
  have h2 : p % ceilDiv 256 k = q % ceilDiv 256 k := by
    rw [h1] at e'; exact Nat.eq_of_mul_eq_mul_left hk (by omega)
  rw [← Nat.div_add_mod p (ceilDiv 256 k), ← Nat.div_add_mod q (ceilDiv 256 k), h1, h2]

theorem gather_spec (k : Usize) (x : Slice field.Fp) (c u : Usize) (row : secret.Secret (alloc.vec.Vec I64))
    (hk : 2 ≤ k.val) (hk' : k.val ≤ 256) (hc : c.val = ceilDiv 256 k.val) (hu : ceilDiv 256 k.val * k.val * (u.val + 1) ≤ x.val.length)
    (hb : x.val.length + 512 ≤ Usize.max) (hok : ∀ y ∈ x.val, FpOk y) (hr : (show alloc.vec.Vec I64 from row).val.length = 256) :
    packed.units.mix_units_loop0_loop0 ⟨0#usize, SYLVESTER⟩ k x c row u ⦃ r =>
      Ints (show alloc.vec.Vec I64 from r).val 256 fun p =>
        (fpAt x.val (unitPlace k.val (ceilDiv 256 k.val * k.val * u.val + p))).valMinAbs ⦄ := by
  have hsy : SYLVESTER.val = 256 := by unfold SYLVESTER; rfl
  unfold packed.units.mix_units_loop0_loop0
  refine Turns.span_loop _ (fun p (v : secret.Secret (alloc.vec.Vec I64)) => (show alloc.vec.Vec I64 from v).val.length = 256 ∧
    ∀ j < p, ((show alloc.vec.Vec I64 from v).val[j]!).val =
      (fpAt x.val (unitPlace k.val (ceilDiv 256 k.val * k.val * u.val + j))).valMinAbs) _ _ _ _ (by simp) ⟨hr, by simp⟩ ?_ ?_
  · intro p it it' v hp e ⟨h1, h2⟩
    have hp' : p.val < 256 := by rw [← hsy]; exact hp
    simp only [packed.units.mix_units_loop0_loop0.body, e, bind_tc_ok]
    have hck' := le_per_mul k.val (by omega)
    have hck := per_mul_le k.val (by omega)
    obtain ⟨e1, e2⟩ := unitPlace_unit (k := k.val) (by omega) u.val p.val (by omega)
    step as ⟨i0, hi0⟩
    have hm : i0.val * u.val ≤ x.val.length := by rw [hi0, hc]; nlinarith
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with unit_place_spec k i2 hk hk' (by rw [hi2, hi1, hi0, hc]; nlinarith) as ⟨i3, hi3⟩
    have hi3' : i3.val = unitPlace k.val (ceilDiv 256 k.val * k.val * u.val + p.val) := by rw [hi3, hi2, hi1, hi0, hc]
    have hi3l : i3.val < x.val.length := by rw [hi3', e1]; nlinarith
    step as ⟨f, hf⟩
    have hfo : FpOk f := hok f (by rw [hf]; exact List.getElem_mem _)
    step with fp_centred_spec f hfo as ⟨z, hz⟩
    try simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    step as ⟨w, back, hw1, hw2⟩
    subst hw2
    refine ⟨_, rfl, by simp [h1], fun j hj => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq]
    have hpv : p.val < (show alloc.vec.Vec I64 from v).val.length := by simp only at h1 ⊢; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_set]
    by_cases ej : p.val = j
    · subst ej
      rw [if_pos rfl, if_pos hpv, Option.getD_some, hz, hf, fpAt, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [← hi3']; exact hi3l)]
      simp [hi3']
    · rw [if_neg ej, ← List.getElem!_eq_getElem?_getD]; exact h2 j (by omega)
  · intro it it' v e ⟨h1, h2⟩
    simp only [packed.units.mix_units_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => h2 i (by rw [hsy] at *; omega)⟩

theorem lift_spec : packed.units.LIFT ⦃ r => r.val = 256 * (P : ℤ) ⦄ := by
  unfold packed.units.LIFT
  simp only [P_eq, bind_tc_ok]
  step*
  have e : i1.val = 4218001985372416 := by rw [i1_post, Nat.shiftLeft_eq]; norm_num [U64.size, U64.numBits]
  rw [UScalar.hcast_val_eq, e, show IScalarTy.I64.numBits = 64 from rfl]
  simp [P, Int.bmod]

theorem fpAt_set (l : List field.Fp) {i : ℕ} (y : ℕ) (a : field.Fp) (hi : i < l.length) :
    fpAt (l.set i a) y = if y = i then fpOf a else fpAt l y := by
  unfold fpAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_set]
  by_cases h : i = y
  · subst h; simp [hi]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem lifted_cast (z : ℤ) (hz : 0 ≤ z + 256 * (P : ℤ)) : (((z + 256 * (P : ℤ)).toNat : ℕ) : Fp) = (z : Fp) := by
  rw [show (((z + 256 * (P : ℤ)).toNat : ℕ) : Fp) = ((z + 256 * (P : ℤ) : ℤ) : Fp) by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]]
  push_cast
  simp [Fp]

theorem scatter_spec (k : Usize) (x : Slice field.Fp) (factor : field.Fp) (c u : Usize)
    (row : secret.Secret (alloc.vec.Vec I64)) (G : ℕ → ℤ) (hk : 2 ≤ k.val) (hk' : k.val ≤ 256) (hc : c.val = ceilDiv 256 k.val)
    (hu : ceilDiv 256 k.val * k.val * (u.val + 1) ≤ x.val.length) (hb : x.val.length + 512 ≤ Usize.max)
    (hok : ∀ y ∈ x.val, FpOk y) (hf : FpOk factor) (hr : Ints (show alloc.vec.Vec I64 from row).val 256 G)
    (hG : ∀ p < 256, |G p| ≤ 128 * 16476570255361) :
    packed.units.mix_units_loop0_loop1 ⟨0#usize, SYLVESTER⟩ k x factor c row u ⦃ r =>
      r.val.length = x.val.length ∧ (∀ y ∈ r.val, FpOk y) ∧
      (∀ p < 256, fpAt r.val (unitPlace k.val (ceilDiv 256 k.val * k.val * u.val + p)) = (G p : Fp) * fpOf factor) ∧
      ∀ y, (∀ p < 256, y ≠ unitPlace k.val (ceilDiv 256 k.val * k.val * u.val + p)) → fpAt r.val y = fpAt x.val y ⦄ := by
  have hsy : SYLVESTER.val = 256 := by unfold SYLVESTER; rfl
  have hck' := le_per_mul k.val (by omega)
  have hck := per_mul_le k.val (by omega)
  have hu' : ceilDiv 256 k.val * k.val * u.val + ceilDiv 256 k.val * k.val ≤ x.val.length := by rw [Nat.mul_add, Nat.mul_one] at hu; exact hu
  unfold packed.units.mix_units_loop0_loop1
  refine Turns.span_loop _ (fun p (w : Slice field.Fp) => w.val.length = x.val.length ∧ (∀ y ∈ w.val, FpOk y) ∧
    (∀ q < p, fpAt w.val (unitPlace k.val (ceilDiv 256 k.val * k.val * u.val + q)) = (G q : Fp) * fpOf factor) ∧
    ∀ y, (∀ q < p, y ≠ unitPlace k.val (ceilDiv 256 k.val * k.val * u.val + q)) → fpAt w.val y = fpAt x.val y) _ _ _ _ (by simp)
    ⟨rfl, hok, fun q hq => absurd hq (by simp), fun y _ => rfl⟩ ?_ ?_
  · intro p it it' w hp e ⟨h1, h2, h3, h4⟩
    have hp' : p.val < 256 := by rw [← hsy]; exact hp
    simp only [packed.units.mix_units_loop0_loop1.body, e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    obtain ⟨e1, e2⟩ := unitPlace_unit (k := k.val) (by omega) u.val p.val (by omega)
    have hrl : p.val < (show alloc.vec.Vec I64 from row).val.length := by rw [hr.1]; exact hp'
    step as ⟨a, ha⟩
    have hav : a.val = G p.val := by
      have := hr.2 p.val hp'; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hrl] at this
      simpa [ha] using this
    have hgb := hG p.val hp'
    rw [abs_le] at hgb
    have hPm : (P : ℤ) = 16476570255361 := by norm_num [P]
    step with lift_spec as ⟨l, hl⟩
    simp only [Std.lift, bind_tc_ok]
    have hsum : (core.num.I64.wrapping_add a l).val = G p.val + 256 * (P : ℤ) := by
      rw [wadd _ _ (by rw [hav, hl, abs_lt, hPm]; constructor <;> linarith [hgb.1, hgb.2]), hav, hl]
    have hnn : 0 ≤ G p.val + 256 * (P : ℤ) := by rw [hPm]; linarith [hgb.1]
    have hcst : (IScalar.hcast .U64 (core.num.I64.wrapping_add a l)).val = (G p.val + 256 * (P : ℤ)).toNat := by
      rw [IScalar.hcast_val_eq, hsum, show UScalarTy.U64.numBits = 64 from rfl,
        Int.emod_eq_of_lt hnn (by rw [hPm]; linarith [hgb.2])]
    step with fp_reduce_spec _ as ⟨f, fok, hfv⟩
    step with fp_mul_spec f factor fok hf as ⟨f1, f1ok, hf1v⟩
    step as ⟨i4, hi4⟩
    have hm : i4.val * u.val ≤ x.val.length := by rw [hi4, hc]; omega
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step with unit_place_spec k i6 hk hk' (by rw [hi6, hi5, hi4, hc]; omega) as ⟨i7, hi7⟩
    have hi7' : i7.val = unitPlace k.val (ceilDiv 256 k.val * k.val * u.val + p.val) := by rw [hi7, hi6, hi5, hi4, hc]
    have hi7l : i7.val < w.val.length := by rw [h1, hi7', e1]; omega
    step as ⟨w', hw'⟩
    subst hw'
    have hval : fpOf f1 = (G p.val : Fp) * fpOf factor := by
      rw [hf1v, hfv, hcst, lifted_cast _ hnn]
    refine ⟨_, rfl, by simp [h1], ?_, ?_, ?_⟩
    · intro y hy; simp only [Slice.set_val_eq] at hy
      rcases List.mem_or_eq_of_mem_set hy with hy | hy
      · exact h2 y hy
      · exact hy ▸ f1ok
    · intro q hq
      simp only [Slice.set_val_eq]
      rw [fpAt_set _ _ _ hi7l]
      by_cases eq : q = p.val
      · subst eq; rw [if_pos hi7'.symm]; exact hval
      · have hne : unitPlace k.val (ceilDiv 256 k.val * k.val * u.val + q) ≠ i7.val := by
          rw [hi7']; intro h; exact eq (unitPlace_inj (by omega) u.val (by omega) (by omega) h)
        rw [if_neg hne]; exact h3 q (by omega)
    · intro y hy
      simp only [Slice.set_val_eq]
      rw [fpAt_set _ _ _ hi7l, if_neg (by rw [hi7']; exact hy p.val (by omega))]
      exact h4 y fun q hq => hy q (by omega)
  · intro it it' w e I
    simp only [packed.units.mix_units_loop0_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I.1, I.2.1, fun q hq => I.2.2.1 q (by rw [hsy]; exact hq),
      fun y hy => I.2.2.2 y fun q hq => hy q (by rw [hsy] at hq; exact hq)⟩
end Refine.MoulinMajorityFull.Packed
