import Refine.SeedEngine.Proof.Gr.Mul
import Refine.SeedEngine.Statement.Gr
/-! # Inverses, weights and columns in the Galois ring -/
noncomputable section
namespace Refine.SeedEngine.Proof.Gr
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset
open Roots (set_same set_other sget)
variable {R : Type} [CommRing R] {m : ℕ} {z : R}

theorem one_words : gr.ONE.val = [1#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64] := by simp [gr.ONE, Array.make]
theorem one_at (c : ℕ) : (gr.ONE.val[c]!).val = if c = 0 then 1 else 0 := by
  by_cases h : c < 8
  · rw [one_words]; interval_cases c <;> rfl
  · rw [past _ (by simpa using h), if_neg (by omega)]
theorem one_spec (hm : 1 ≤ m) : Tail m gr.ONE.val ∧ el m z gr.ONE.val = 1 :=
  ⟨fun c hc => by rw [one_at, if_neg (by omega)], by simp only [el, one_at]; simp; omega⟩

/-- The low bits of the coordinates. -/
theorem low_spec (n : Usize) (hn : n.val = m) (hm : m ≤ 8) (a : Array U64 8#usize) : gr.inverse_loop0 ⟨0#usize, n⟩ a 0#u8 ⦃ r =>
    r.val = Nat.ofBits fun c : Fin m => (a.val[c.val]!).val.testBit 0 ⦄ := by
  unfold gr.inverse_loop0
  refine index_loop _ (fun k (x : U8) => ∀ c, x.val.testBit c = (decide (c < k) && (a.val[c]!).val.testBit 0)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro c it it' s hc nx hs
    simp only [gr.inverse_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget a c (by show _ < 8; omega)]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    refine ⟨_, rfl, fun d => ?_⟩
    have a1 : i1.val = ((a.val[c.val]!).val.testBit 0).toNat := by rw [h1, UScalar.val_and]; exact bit_val _ 0
    have a2 : i2.val = i1.val := by
      rw [h2, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by rw [a1]; exact (Bool.toNat_lt _).trans (by norm_num [UScalarTy.numBits]))
    rw [h4, UScalar.val_or, Nat.testBit_or, hs, h3, a2, a1, show U8.size = 2 ^ 8 by simp [U8.size, U8.numBits], Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft]
    rcases lt_trichotomy d c.val with l | rfl | l
    · simp [l, l.le, Nat.lt_succ_of_lt l, not_le.2 l]
    · cases (a.val[c.val]!).val.testBit 0 <;> simp; omega
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt l
      cases (a.val[c.val]!).val.testBit 0 <;> simp [add_assoc, Nat.testBit_succ]
  · rintro it it' s nx hs
    simp only [gr.inverse_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, Nat.eq_of_testBit_eq fun c => ?_⟩
    rw [hs, hn, Nat.testBit_ofBits]
    split <;> simp [*]

theorem inverse_spec {n : ℕ} (hn : n ≤ 64) {e : small.Small} (h : IsSmall e m) (a : Array U64 8#usize) :
    gr.inverse e a ⦃ r => Tail m r.val ∧ el m (genG m n) r.val = Ring.inverse (el m (genG m n) a.val) ⦄ := by
  have hb := h.1.bounds
  have hm := h.2.1
  have hz := root_gr m hn
  unfold gr.inverse gr.inverse_loop1
  refine spec_bind (low_spec _ hm hb.2.1 a) fun low hl => ?_
  refine spec_bind (inverseE_spec e low h ⟨hl ▸ Nat.ofBits_lt_two_pow _, rfl⟩) fun i hi => ?_
  refine spec_bind (lift_spec (z := genG m n) i hi.1 hb.2.1) fun o ⟨t0, p0⟩ => ?_
  step as ⟨two, h2⟩
  have e2 : el m (genG m n) two.val = 2 := by
    rw [h2, Array.set_val_eq, el_set m (by simp) (by show 0 < m; omega) _ 1 (by rw [one_at]; norm_num [one_add_one_eq_two]), (one_spec (by omega)).2]
    norm_num
  set y := el m (genG m n) a.val with hy
  have start : (IsUnit y → (2 : GR m n) ^ 2 ^ 0 ∣ y * el m (genG m n) o.val - 1) ∧ (¬ IsUnit y → el m (genG m n) o.val = 0) := by
    rcases Nat.eq_zero_or_pos n with rfl | h1
    · have : (1 : GR m 0) = 0 := by simpa using two_pow_G m (n := 0) (w := 0) le_rfl
      have := subsingleton_of_zero_eq_one this.symm
      exact ⟨fun _ => ⟨0, Subsingleton.elim ..⟩, fun _ => Subsingleton.elim ..⟩
    have ry : redG h.1 h1 y = inE m low.val := by
      rw [hy, ← along_el, redG_along, hl]; simp only [nats_at]
    have ro : redG h.1 h1 (el m (genG m n) o.val) = Ring.inverse (inE m low.val) := by rw [p0, ← hi.2]; exact redG_inG ..
    rw [unit_G h.1 h1, ry]
    refine ⟨fun u => ?_, fun u => ?_⟩
    · rw [pow_zero, pow_one]
      exact ker_G h.1 h1 (by rw [map_sub, map_mul, ry, ro, map_one, Ring.mul_inverse_cancel _ (Rings.isUnit_K u), sub_self])
    · have : i.val = 0 := inE_inj h.1 hi.1 (Nat.two_pow_pos _) (by rw [hi.2, not_not.1 u, Ring.inverse_zero]; exact (digits_zero _).symm)
      rw [p0, this, digits_zero]
  refine signed_loop _ 6 (fun k (x : Array U64 8#usize) => Tail m x.val ∧ (IsUnit y → (2 : GR m n) ^ 2 ^ k ∣ y * el m (genG m n) x.val - 1) ∧
    (¬ IsUnit y → el m (genG m n) x.val = 0)) _ _ _ _ rfl rfl ⟨t0, start⟩ ?_ ?_
  · rintro k u it it' s hu hk nx ⟨-, p, q⟩
    simp only [gr.inverse_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (mul_spec hz h _ _) fun a1 ⟨_, p1⟩ => spec_bind (sub_spec (z := genG m n) hz.two hb.2.1 _ _) fun a2 p2 =>
      spec_bind (mul_spec hz h _ _) fun a3 ⟨t3, p3⟩ => (spec_ok _).2 ⟨_, rfl, t3, fun u => ?_, fun u => ?_⟩
    · rw [p3, p2, p1, e2, pow_succ 2 k, mul_comm (2 ^ k)]
      exact newton_step (p u)
    · rw [p3, q u, zero_mul]
  · rintro it it' s nx ⟨t, p, q⟩
    simp only [gr.inverse_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, t, ?_⟩
    by_cases u : IsUnit y
    · have := p u
      rw [show 2 ^ 6 = 64 from rfl, hz.two, zero_dvd_iff, sub_eq_zero] at this
      exact (inverse_eq this).symm
    · rw [q u, Ring.inverse_non_unit _ u]

theorem phi_spec {n : ℕ} (hn : n ≤ 64) {e : small.Small} (h : IsSmall e m) (k : ℕ) (U : U32) (x a : U8) (hk : k < 2 ^ m) (hU : U.val < 2 ^ k)
    (ha : a.val < 2 ^ m) (hx : x.val < 2 ^ m) : gr.phi e U x a ⦃ r => Tail m r.val ∧ el m (genG m n) r.val = phiG m n U.val x.val a.val ⦄ := by
  have hb := h.1.bounds
  have hz := root_gr m hn
  unfold gr.phi gr.phi_loop
  refine spec_bind (signed_loop _ 32 (fun j (s : Array U64 8#usize × Array U64 8#usize) =>
      el m (genG m n) s.1.val = ∏ u ∈ range j with U.val.testBit u, (inG m n x.val - pointG m n u) ∧
      el m (genG m n) s.2.val = ∏ u ∈ range j with U.val.testBit u, (inG m n a.val - pointG m n u))
    (fun s => el m (genG m n) s.1.val = ∏ u ∈ members U.val, (inG m n x.val - pointG m n u) ∧
      el m (genG m n) s.2.val = ∏ u ∈ members U.val, (inG m n a.val - pointG m n u))
    _ _ _ rfl rfl ⟨by simpa using (one_spec (by omega)).2, by simpa using (one_spec (by omega)).2⟩ ?_ ?_) ?_
  · rintro j u it it' ⟨above, below⟩ hu hj nx ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [gr.phi_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, prod_bits]
    step as ⟨i, hi⟩
    step as ⟨i1, e1⟩
    have hbit : i1 = 1#u32 ↔ U.val.testBit j := by
      rw [UScalar.eq_equiv, e1, UScalar.val_and, hi, show (1#u32 : U32).val = 1 from rfl, bit_val]
      simp [hu]
    split
    · have hj' := hbit.1 ‹_›
      have hjk : j < k := by
        by_contra c
        rw [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at hj'
        exact absurd hj' (by simp)
      refine spec_bind (lift_spec (z := genG m n) x hx hb.2.1) fun a1 ⟨_, p1⟩ => spec_bind (cast_small u j hu hj) fun i2 e2 => ?_
      step as ⟨i3, e3⟩
      refine spec_bind (lift_spec (m := m) (z := genG m n) i3 (by omega) hb.2.1) fun a2 ⟨_, p2⟩ =>
        spec_bind (sub_spec (z := genG m n) hz.two hb.2.1 _ _) fun a3 p3 => spec_bind (mul_spec hz h _ _) fun o1 ⟨_, q1⟩ =>
        spec_bind (lift_spec (z := genG m n) a ha hb.2.1) fun a4 ⟨_, p4⟩ => spec_bind (cast_small u j hu hj) fun i4 e4 => ?_
      step as ⟨i5, e5⟩
      refine spec_bind (lift_spec (m := m) (z := genG m n) i5 (by omega) hb.2.1) fun a5 ⟨_, p5⟩ =>
        spec_bind (sub_spec (z := genG m n) hz.two hb.2.1 _ _) fun a6 p6 => spec_bind (mul_spec hz h _ _) fun u1 ⟨_, q2⟩ =>
        (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [if_pos hj', q1, h1, p3, p1, p2, e3, e2]; rfl
      · rw [if_pos hj', q2, h2, p6, p4, p5, e5, e4]; rfl
    · have : U.val.testBit j = false := by simpa [hbit] using ‹¬ i1 = 1#u32›
      exact (spec_ok _).2 ⟨_, rfl, by simpa [this] using h1, by simpa [this] using h2⟩
  · rintro it it' ⟨above, below⟩ nx hI
    simp only [gr.phi_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  · rintro ⟨above, below⟩ ⟨h1, h2⟩
    refine spec_bind (inverse_spec hn h below) fun i ⟨_, hi⟩ => spec_mono (mul_spec hz h above i) fun r ⟨t, p⟩ => ⟨t, ?_⟩
    rw [p, hi, h1, h2, phiG, prod_mul_distrib, inverse_prod]

theorem lagrange_spec {n : ℕ} (hn : n ≤ 64) {e : small.Small} (h : IsSmall e m) (k : ℕ) (U : U32) (j : Usize) (a : U8) (hk : k < 2 ^ m)
    (hU : U.val < 2 ^ k) (ha : a.val < 2 ^ m) (hj : j.val < k) (hj' : j.val < 32) :
    gr.lagrange e U j a ⦃ r => Tail m r.val ∧ el m (genG m n) r.val = weight (pointG m n) (inG m n a.val) U.val j.val ⦄ := by
  unfold gr.lagrange
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have lt : 2 ^ j.val < 2 ^ 32 := Nat.pow_lt_pow_right one_lt_two hj'
  have e1 : i1.val = 2 ^ 32 - (2 ^ j.val + 1) := by
    have : i1.val = 2 ^ 32 - 1 - i.val := h1 ▸ BitVec.toNat_not
    rw [this, hi, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by simpa only [U32.size, U32.numBits, UScalarTy.numBits] using lt)]
    omega
  have hm : members i2.val = (members U.val).erase j.val := by
    ext u
    rw [Finset.mem_erase, mem_members, mem_members]
    refine ⟨fun ⟨c, d⟩ => ?_, fun ⟨d, c, d'⟩ => ⟨c, ?_⟩⟩ <;>
      have : i2.val.testBit u = (U.val.testBit u && !decide (u = j.val)) := by
        rw [h2, UScalar.val_and, Nat.testBit_and, e1, Nat.testBit_two_pow_sub_succ lt, Nat.testBit_two_pow]
        simp [c, eq_comm]
    · simp_all
    · simp_all
  step as ⟨c, hc⟩
  have hc : c.val = j.val := by rw [hc, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  step as ⟨d, hd⟩
  refine spec_mono (phi_spec hn h k i2 a d hk (by rw [h2, UScalar.val_and]; exact Nat.and_le_left.trans_lt hU) (by omega) ha) fun r ⟨t, p⟩ => ⟨t, ?_⟩
  rw [p, phiG, weight, hm, hd, hc]; rfl

theorem double_spec (hz : Root m z) {e : small.Small} (h : IsSmall e m) (a : Array U64 8#usize) :
    gr.double e a ⦃ r => Tail m r.val ∧ el m z r.val = z * el m z a.val ⦄ := by
  have hb := h.1.bounds
  have hm := h.2.1
  unfold gr.double gr.double_loop
  refine spec_mono (fill_loop _ (fun c (v : U64) => (v.val : R) = (if c = 0 then 0 else ((a.val[c - 1]!).val : R)) -
    (a.val[m - 1]!).val * ((lowTerms m).testBit c).toNat) _ _ _ (by simp) (by show _ ≤ 8; omega) ?_ ?_) fun r ⟨p, t⟩ => ⟨fun c hc => ?_, ?_⟩
  · rintro c it it' x - hc nx - -
    simp only [gr.double_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun b : U64 => (b.val : R) = if c.val = 0 then 0 else ((a.val[c.val - 1]!).val : R)) ?_ fun b hb' => ?_
    · split
      · rename_i g
        have g : 0 < c.val := g
        step as ⟨i, hi⟩
        rw [aget a i (by show _ < 8; omega), spec_ok, if_neg (by omega), hi]
      · rename_i g
        have g : ¬ 0 < c.val := g
        rw [spec_ok, if_pos (by omega)]; simp
    step as ⟨i, hi⟩
    simp only [aget a i (by show _ < 8; omega), bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    have := low_bit h c hu hv hw
    simp only [lift, bind_tc_ok]
    step as ⟨y, hy⟩
    refine ⟨_, ?_, by rw [hy]⟩
    rw [sub64 hz.two, mul64 hz.two, hb', this, hi, hm]
  · rintro it it' x nx
    simp only [gr.double_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rw [t c (.inr (by omega)), repeat_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [el, sum_congr rfl fun c hc => by rw [p c (by simp) (by have := mem_range.1 hc; omega)]]
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    rw [sum_range_succ', el_succ, mul_add, mul_left_comm z, ← pow_succ', hz.top h.1, el, mul_sum]
    simp only [Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero _), if_true, zero_mul, add_zero, mul_neg, ← sub_eq_add_neg]
    congr 1 <;> rw [mul_sum]
    exact sum_congr rfl fun c _ => by ring

theorem columns_spec (hz : Root m z) {e : small.Small} (h : IsSmall e m) (a : Array U64 8#usize) :
    gr.columns e a ⦃ r => r.val[0]! = a ∧ (∀ d < m, el m z r.val[d]!.val = el m z a.val * z ^ d) ∧ (∀ d, 1 ≤ d → d < 8 → Tail m r.val[d]!.val) ∧
      ∀ d, m ≤ d → d < 8 → el m z r.val[d]!.val = 0 ⦄ := by
  have hb := h.1.bounds
  have hm := h.2.1
  unfold gr.columns gr.columns_loop
  have zero (d : ℕ) (hd : d < 8) : (Array.repeat 8#usize (Array.repeat 8#usize 0#u64)).val[d]! = Array.repeat 8#usize 0#u64 :=
    repeat_at _ _ hd
  refine index_loop _ (fun k (s : Array (Array U64 8#usize) 8#usize × Array U64 8#usize) => (if k = 0 then s.2 = a else s.1.val[0]! = a ∧ Tail m s.2.val) ∧
    el m z s.2.val = el m z a.val * z ^ k ∧ (∀ d < k, el m z s.1.val[d]!.val = el m z a.val * z ^ d) ∧ (∀ d, 1 ≤ d → d < 8 → Tail m s.1.val[d]!.val) ∧
    ∀ d, k ≤ d → d < 8 → s.1.val[d]! = Array.repeat 8#usize 0#u64) _ _ _ _ (by simp)
    ⟨by simp, by simp, by simp, fun d _ hd c _ => by rw [zero d hd, repeat_zero], fun d _ hd => zero d hd⟩ ?_ ?_
  · rintro d it it' ⟨out, col⟩ hd nx ⟨p0, p1, p2, p3, p4⟩
    dsimp only at p0 p1 p2 p3 p4
    have ol : out.val.length = 8 := out.property
    simp only [gr.columns_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨y, hy⟩
    refine spec_bind (double_spec hz h col) fun c1 ⟨t, p⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_, fun j hj => ?_, fun j h1 hj => ?_, fun j h1 hj => ?_⟩ <;>
      simp only [hy, Array.set_val_eq]
    · rw [if_neg (Nat.succ_ne_zero _)]
      refine ⟨?_, t⟩
      split at p0
      · rename_i g; rw [g, set_same (by omega), p0]
      · rw [set_other _ ‹_›, p0.1]
    · rw [p, p1]; ring
    · by_cases g : d.val = j
      · rw [← g, set_same (by omega), p1]
      · rw [set_other _ g, p2 j (by omega)]
    · by_cases g : d.val = j
      · rw [← g, set_same (by omega)]
        rw [if_neg (by omega)] at p0
        exact p0.2
      · rw [set_other _ g]; exact p3 j h1 hj
    · rw [set_other _ (by omega), p4 j (by omega) hj]
  · rintro it it' ⟨out, col⟩ nx ⟨p0, p1, p2, p3, p4⟩
    simp only [gr.columns_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [if_neg (by omega)] at p0
    refine (spec_ok _).2 ⟨_, rfl, p0.1, hm ▸ p2, p3, fun d h1 hd => ?_⟩
    rw [p4 d (by omega) hd]
    simp only [el, repeat_zero]; simp

theorem inG_holds : InG := by
  refine ⟨mask_spec, fun a => spec_mono (lift_words a) fun r hr => ?_, fun a b => spec_and (spec_mono (sub_words a b) fun r hr => ?_) ?_,
    fun e m h => ⟨⟨fun c hc => ?_, fun n _ => ?_⟩, fun a ha => isG_of fun n _ => lift_spec a ha h.1.bounds.2.1, fun a b => ⟨?_, ?_, ?_, ?_⟩,
      fun k U x a j hk hU ha => ⟨fun hx => isG_of fun n hn => phi_spec hn h k U x a hk hU ha hx,
        fun hj hj' => isG_of fun n hn => lagrange_spec hn h k U j a hk hU ha hj hj'⟩⟩⟩
  · refine List.ext_getElem (by simp) fun c h1 h2 => ?_
    have hc : c < 8 := by simpa using h2
    rw [← getElem!_pos (nats r.val) c h1, nats_at, hr c hc]; simp
  · refine List.ext_getElem (by simp) fun c h1 h2 => ?_
    have hc : c < 8 := by simpa using h1
    rw [← getElem!_pos (nats r.val) c h1, nats_at, hr c hc, List.getElem_zipWith, ← getElem!_pos (nats a.val) c (by simpa using hc),
      ← getElem!_pos (nats b.val) c (by simpa using hc), nats_at, nats_at]
    have := (b.val[c]!).hBounds
    rw [show core.num.U64.wrapping_sub a.val[c]! b.val[c]! = UScalar.wrapping_sub a.val[c]! b.val[c]! from rfl, UScalar.wrapping_sub_val_eq,
      Scalar.size_eq, ← Nat.add_sub_assoc this.le]
    rfl
  · refine spec_mono (spec_all (p := fun x : ℕ × ℕ => x.1 ≤ 8 ∧ x.2 ≤ 64) (0, 0) (by simp)
      fun x hx => sub_spec (z := genG x.1 x.2) (two_pow_G _ hx.2) hx.1 a b) fun r hr m hm n hn => ?_
    simp only [elG_eq]
    exact hr (m, n) ⟨hm, hn⟩
  · rw [nats_at]; exact (one_spec (z := (0 : ℤ)) (by have := h.1.bounds; omega)).1 c hc
  · rw [elG_eq]; exact (one_spec (by have := h.1.bounds; omega)).2
  · simp only [elG_eq]; exact isG_of fun n hn => mul_spec (root_gr m hn) h a b
  · simp only [elG_eq]; exact isG_of fun n hn => double_spec (root_gr m hn) h a
  · simp only [elG_eq]; exact isG_of fun n hn => inverse_spec hn h a
  · refine spec_mono (spec_all (p := (· ≤ 64)) 0 (Nat.zero_le _) fun n hn => columns_spec (root_gr m hn) h a) fun r hr =>
      ⟨(hr 0 (Nat.zero_le _)).1, fun d h1 hd => ⟨fun c hc => ?_, fun n hn => ?_⟩⟩
    · rw [nats_at]; exact (hr 0 (Nat.zero_le _)).2.2.1 d h1 hd c hc
    · simp only [elG_eq]
      split
      · exact (hr n hn).2.1 d ‹_›
      · exact (hr n hn).2.2.2 d (by omega) hd

end Refine.SeedEngine.Proof.Gr
