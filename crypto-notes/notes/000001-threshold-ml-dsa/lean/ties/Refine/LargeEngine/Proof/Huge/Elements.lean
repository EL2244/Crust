import Refine.LargeEngine.Proof.Huge.Invert
import Refine.LargeEngine.Proof.Pointed.Elems
/-! # Elements modulo 2^128 -/
noncomputable section
namespace Refine.LargeEngine.Proof.Huge
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Classical Refine.SeedEngine Gauss

abbrev Big := Array U128 8#usize
theorem notQ : base.Ring.Huge ≠ .Q := nofun
theorem two_pt : (2 : Pt .Huge) ^ 128 = 0 := two_pow_huge notQ
/-- The point that eight words hold. -/
def el (a : Big) : Pt .Huge := ∑ c ∈ range 8, ((a.val[c]!).val : Pt .Huge) * zed .Huge ^ c
theorem el_eq (a : Big) : el a = elem .Huge fun c => ((a.val[c]!).val : ℕ) := by simp only [el, elem, coords, Int.cast_natCast]
theorem big_iff {a : Big} {y : Pt .Huge} : IsBig a y ↔ el a = y := by
  rw [el_eq]
  refine ⟨fun h => (elem_congr fun c hc => ?_).trans (elem_coord y), fun h c hc => ?_⟩
  · rw [← h c hc, nats_getD]
  · have lt : (a.val[c]!).val < 2 ^ 128 := UScalar.hBounds _
    rw [← h, coord_elem _ hc, nats_getD, Int.emod_eq_of_lt (Int.natCast_nonneg _)]
    exact_mod_cast lt
theorem el_congr {r : Big} {f : ℕ → Pt .Huge} (h : ∀ c, (0#usize : Usize).val ≤ c → c < (8#usize : Usize).val → ((r.val[c]!).val : Pt .Huge) = f c) :
    el r = ∑ c ∈ range 8, f c * zed .Huge ^ c :=
  sum_congr rfl fun c hc => by rw [h c (Nat.zero_le _) (by simpa using hc)]
theorem el_zero : el (Array.repeat 8#usize 0#u128) = 0 :=
  sum_eq_zero fun c hc => by rw [Refine.SeedEngine.Proof.Gr.repeat_at _ _ (by simpa using hc)]; simp

/-- A word of 64 bits with its sign. -/
theorem signed_val (x : U64) : ((IScalar.hcast .U128 (UScalar.hcast .I64 x)).val : ℤ) = scalar .Huge x % 2 ^ 128 := by
  have : x.val < 2 ^ 64 := UScalar.hBounds _
  rw [IScalar.hcast_val_eq, UScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  simp only [scalar, Int.bmod_def, IScalarTy.numBits, UScalarTy.numBits]
  split <;> split <;> omega
theorem cast_emod {R : Type} [CommRing R] (h : (2 : R) ^ 128 = 0) (x : ℤ) : ((x % 2 ^ 128 : ℤ) : R) = x := by
  conv_rhs => rw [← Int.emod_add_mul_ediv x (2 ^ 128)]
  rw [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, h, zero_mul, add_zero]
theorem big_el (a : Element) : huge.big a ⦃ r => el r = elem .Huge fun c => scalar .Huge a.val[c]! ⦄ := by
  unfold huge.big huge.big_loop
  refine spec_mono (fill_loop _ (fun c (v : U128) => (v.val : Pt .Huge) = (scalar .Huge a.val[c]! : ℤ)) _ _ _ (by simp) le_rfl
    (fun i it it' x _ hi e _ _ => ?_) fun it it' x e => ?_) fun r h => el_congr h.1
  · simp only [huge.big_loop.body, e, aget a i hi, aput x i _ hi, lift, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, by rw [← Int.cast_natCast, signed_val, cast_emod two_pt], rfl⟩
  · simp only [huge.big_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
theorem elem_scalars {ρ : base.Ring} {a : Element} {y : Pt ρ} (h : IsElem ρ a y) : (elem ρ fun c => scalar ρ a.val[c]!) = y :=
  (elem_congr fun _ hc => (elem_at h (hc.trans_le (coords_le ρ))).2).trans (elem_coord y)
theorem big_spec {a : Element} {y} (h : IsElem .Huge a y) : huge.big a ⦃ r => el r = y ⦄ :=
  spec_mono (big_el a) fun _ e => e.trans (elem_scalars h)
theorem constant_big {β : Type} (a : U64) (ha : a.val < 2 ^ 63) {f : Big → Result β} {Q : β → Prop} (hf : ∀ r, el r = a.val → f r ⦃ Q ⦄) :
    (do let x ← points.constant a
        let y ← huge.big x
        f y) ⦃ Q ⦄ := by
  unfold points.constant
  rw [bind_tc_ok]
  refine spec_bind (big_el _) fun r e => hf r (e.trans ?_)
  simp [elem, coords, sum_range_succ, Array.make, scalar_small _ ha, scalar_small .Huge (a := 0#u64) (by simp)]

theorem double_spec (a : Big) : huge.double a ⦃ r => el r = zed .Huge * el a ⦄ := by
  have g : ∀ (i : Usize), i.val < 8 → a.index_usize i = ok a.val[i.val]! := fun i h => aget a i h
  unfold huge.double
  simp only [g 0#usize (by simp), g 1#usize (by simp), g 2#usize (by simp), g 3#usize (by simp), g 4#usize (by simp), g 5#usize (by simp),
    g 6#usize (by simp), g 7#usize (by simp), lift, bind_tc_ok, spec_ok]
  simp only [el, sum_range_succ, sum_range_zero, Array.make, Array.from_val, List.getElem!_cons_zero, List.getElem!_cons_succ, add128 two_pt, sub128 two_pt,
    UScalar.ofNatCore_val_eq, Nat.cast_zero]
  linear_combination (-((a.val[7]!).val : Pt .Huge)) * zed_eight notQ
theorem sub_spec (a b : Big) : huge.sub a b ⦃ r => el r = el a - el b ⦄ := by
  unfold huge.sub huge.sub_loop
  refine spec_mono (fill_loop _ (fun c (v : U128) => (v.val : Pt .Huge) = (a.val[c]!).val - (b.val[c]!).val) _ _ _ (by simp) le_rfl
    (fun i it it' x _ hi e _ _ => ?_) fun it it' x e => ?_) fun r h => (el_congr h.1).trans ?_
  · simp only [huge.sub_loop.body, e, aget a i hi, aget b i hi, aput x i _ hi, lift, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, sub128 two_pt _ _, rfl⟩
  · simp only [huge.sub_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · simp only [el, sub_mul, sum_sub_distrib]
theorem add_scaled_spec (b out s : Big) (c : Usize) (hc : c.val < 8) :
    huge.mul_loop0_loop0 ⟨0#usize, 8#usize⟩ b out s c ⦃ r => el r = el out + el s * (b.val[c.val]!).val ⦄ := by
  unfold huge.mul_loop0_loop0
  refine spec_mono (fill_loop _ (fun d (v : U128) => (v.val : Pt .Huge) = (out.val[d]!).val + (s.val[d]!).val * (b.val[c.val]!).val) _ _ _
    (by simp) le_rfl (fun i it it' x _ hi e _ h => ?_) fun it it' x e => ?_) fun r h => (el_congr h.1).trans ?_
  · simp only [huge.mul_loop0_loop0.body, e, aget x i hi, aget s i hi, aget b c hc, aput x i _ hi, lift, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, by rw [add128 two_pt, mul128 two_pt, h _ (.inr le_rfl)], rfl⟩
  · simp only [huge.mul_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · simp only [el, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
theorem mul_spec (a b : Big) : huge.mul a b ⦃ r => el r = el a * el b ⦄ := by
  unfold huge.mul huge.mul_loop0
  refine index_loop _ (fun k (x : Big × Big) => el x.1 = el a * ∑ c ∈ range k, ((b.val[c]!).val : Pt .Huge) * zed .Huge ^ c ∧
    el x.2 = zed .Huge ^ k * el a) _ _ _ _ (by simp) ⟨by simp [el_zero], by simp⟩ ?_ ?_
  · rintro c it it' ⟨x, s⟩ hc e ⟨hx, hs⟩
    simp only [huge.mul_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (add_scaled_spec b x s c hc) fun x' h1 => spec_bind (double_spec s) fun s' h2 => spec.ret ⟨(x', s'), rfl, ?_, ?_⟩
    · rw [h1, hx, hs, sum_range_succ]; ring
    · rw [h2, hs]; ring
  · rintro it it' ⟨x, s⟩ e ⟨hx, -⟩
    simp only [huge.mul_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hx⟩

/-! ## From 128 bits to 64 -/
instance wideDvd : Fact (pub .Wide ∣ pub .Huge) := ⟨by simp only [pub]; norm_num⟩
/-- The reduction modulo 2^64. -/
def narrow : Pt .Huge →+* Pt .Wide :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (ZMod.castHom wideDvd.out (ZMod (pub .Wide)))) (zed .Wide) (by
    rw [← Polynomial.coe_eval₂RingHom, modulus_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; exact modulus_zed .Wide)
theorem narrow_zed : narrow (zed .Huge) = zed .Wide := AdjoinRoot.lift_root _
theorem narrow_elem (f : ℕ → ℤ) : narrow (elem .Huge f) = elem .Wide f := by
  simp only [elem, map_sum, map_mul, map_pow, map_intCast, narrow_zed, coords]
theorem narrow_ker {y : Pt .Huge} (h : narrow y = 0) : (2 : Pt .Huge) ^ 64 ∣ y := by
  rw [← elem_coord y, narrow_elem, ← elem_zero] at h
  have := elem_near (ρ := .Huge) (N := pub .Wide) (elem_inj h)
  rwa [elem_coord, elem_zero, sub_zero, show pub .Wide = 2 ^ 64 from rfl, Nat.cast_pow, Nat.cast_ofNat] at this
theorem scalar_wide (a : U64) : (scalar .Huge a : ZMod (pub .Wide)) = (scalar .Wide a : ℤ) := by
  rw [ZMod.intCast_eq_intCast_iff']
  simp only [scalar, pub]
  split <;> omega
/-- The claim on points::inverse modulo 2^64. -/
def WideInverse : Prop :=
  ∀ a x, IsElem .Wide a x → points.inverse base.Wide.Insts.Large_engineBaseBaseU64 a ⦃ r => IsElem .Wide r (Ring.inverse x) ⦄
theorem low_spec (a : Big) (low : Element) : huge.inverse_loop ⟨0#usize, 8#usize⟩ a low ⦃ r => IsElem .Wide r (narrow (el a)) ⦄ := by
  unfold huge.inverse_loop
  refine spec_mono (fill_loop _ (fun c (v : U64) => IsScalar .Wide v ((a.val[c]!).val : ℕ)) _ _ _ (by simp) le_rfl
    (fun i it it' x _ hi e _ _ => ?_) fun it it' x e => ?_) fun r h => ?_
  · simp only [huge.inverse_loop.body, e, aget a i hi, aput x i _ hi, lift, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨_, ⟨trivial, ?_⟩, rfl⟩
    rw [ZMod.intCast_eq_intCast_iff']
    simp only [scalar, pub, UScalar.cast_val_eq, UScalarTy.numBits]
    omega
  · simp only [huge.inverse_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rw [el_eq, narrow_elem]
    exact elem_of_full (ρ := .Wide) nofun (row_eight.2 fun c hc => h.1 c (Nat.zero_le _) hc)
theorem lift_inverse {x : Pt .Huge} {a : Element} (h : IsElem .Wide a (Ring.inverse (narrow x))) {y} (hy : y = elem .Huge fun c => scalar .Huge a.val[c]!) :
    y * (2 - x * y) = Ring.inverse x := by
  by_cases u : IsUnit (narrow x)
  · have e : narrow y = Ring.inverse (narrow x) := by
      rw [hy, narrow_elem, ← elem_scalars h]; exact elem_congr fun _ _ => scalar_wide _
    obtain ⟨t, ht⟩ := narrow_ker (y := x * y - 1) (by rw [map_sub, map_mul, map_one, e, Ring.mul_inverse_cancel _ u, sub_self])
    refine (Refine.SeedEngine.Proof.inverse_eq ?_).symm
    have : (x * y - 1) ^ 2 = 0 := by rw [ht, mul_pow, ← pow_mul, two_pt, zero_mul]
    linear_combination -this
  · rw [Ring.inverse_non_unit _ u] at h
    rw [Ring.inverse_non_unit _ fun q => u (q.map narrow), hy, ← elem_zero.symm.trans (elem_congr fun c hc => ?_), zero_mul]
    have := (elem_at h (c := c) hc).2
    have lt : (a.val[c]!).val < 2 ^ 64 := UScalar.hBounds _
    rw [coord_zero, ZMod.intCast_eq_intCast_iff'] at this
    simp only [scalar, pub] at this ⊢
    rw [show (a.val[c]!).val = 0 by omega]; rfl
theorem inverse_spec (W : WideInverse) (a : Big) : huge.inverse a ⦃ r => el r = Ring.inverse (el a) ⦄ := by
  unfold huge.inverse
  refine spec_bind (low_spec a _) fun l hl => spec_bind (W _ _ hl) fun i hi => spec_bind (big_el i) fun y hy =>
    constant_big 2#u64 (by simp) fun t ht => spec_bind (mul_spec a y) fun p hp => spec_bind (sub_spec t p) fun d hd =>
    spec_mono (mul_spec y d) fun r hr => ?_
  rw [hr, hd, hp, ht, ← lift_inverse hi hy]
  simp

end Refine.LargeEngine.Proof.Huge
