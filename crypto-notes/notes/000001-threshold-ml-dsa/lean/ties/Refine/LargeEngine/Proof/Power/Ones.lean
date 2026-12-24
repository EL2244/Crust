import Refine.LargeEngine.Proof.Power.Reads
import Refine.LargeEngine.Proof.Numbers
import Refine.LargeEngine.Proof.CheckRings
/-! # Calls on elements of the check ring -/
noncomputable section
namespace Refine.LargeEngine.Power
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Polys
open Refine.LargeEngine.Poly Refine.LargeEngine.Proof
open large_engine.base (Ring)
variable {Self : Type} {ty : UScalarTy} {ρ : Ring} {P : Parts Self ty}

theorem bit_is_node (k : seed_engine.k.K) : checkBit.is_node k ⦃ r => (r = true ↔ MeetsNode .Bit (elK k)) ⦄ := by
  obtain ⟨a, b, c, d, e⟩ : ∃ a b c d, k.val = [a, b, c, d] := match k.val, k.property with | [a, b, c, d], _ => ⟨a, b, c, d, rfl⟩
  have w : wide k.val = a.val + 2 ^ 64 * (b.val + 2 ^ 64 * (c.val + 2 ^ 64 * d.val)) := by simp [e, wide, nats, Nat.ofDigits]
  have ha : a.val < 2 ^ 64 := a.hBounds
  have hb : b.val < 2 ^ 64 := b.hBounds
  have hc : c.val < 2 ^ 64 := c.hBounds
  have hd : d.val < 2 ^ 64 := d.hBounds
  have meets : MeetsNode .Bit (elK k) ↔ wide k.val < 16 := by
    refine ⟨fun ⟨m, hm, u⟩ => ?_, fun h => ⟨_, h, fun u => Refine.SeedEngine.Proof.unit_K.1 u (sub_self _)⟩⟩
    have := sub_eq_zero.1 (not_not.1 (mt Refine.SeedEngine.Proof.unit_K.2 u))
    rwa [Refine.SeedEngine.Proof.digits_gen_inj (a := wide k.val) (b := m) (by omega) (by omega) this]
  rw [meets, w]
  show base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.is_node k ⦃ _ ⦄
  unfold base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64.is_node
  step as ⟨i, e0⟩
  obtain rfl : i = a := by simp [e0, e]
  split
  · step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3, _⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5, _⟩
    obtain rfl : i1 = b := by simp [e1, e]
    obtain rfl : i2 = c := by simp [e2, e]
    obtain rfl : i4 = d := by simp [e4, e]
    rw [decide_eq_true_iff, UScalar.eq_equiv, e5, UScalar.val_or, e3, UScalar.val_or, show (0#u64).val = 0 from rfl, Nat.or_eq_zero_iff,
      Nat.or_eq_zero_iff]
    scalar_tac
  · exact (spec_ok _).2 ⟨nofun, fun _ => by scalar_tac⟩

namespace Kind
variable (K : Kind P ρ)
include K
theorem zero_spec : (readPower ρ ty).one P.zero 0 := K.one_iff.2 (ev_zero (rd_zero K.zero))
theorem plus_spec (a b x y) (ha : (readPower ρ ty).one a x) (hb : (readPower ρ ty).one b y) :
    Form.plus P a b ⦃ r => (readPower ρ ty).one r (x + y) ⦄ := by
  rw [Form.plus, plus_eq]
  exact spec_mono (Polys.plus_spec K.onR a b) fun r h => K.one_iff.2 (by rw [ev_plus h, K.one_iff.1 ha, K.one_iff.1 hb])
theorem times_spec (a b x y) (ha : (readPower ρ ty).one a x) (hb : (readPower ρ ty).one b y) :
    Form.times P a b ⦃ r => (readPower ρ ty).one r (x * y) ⦄ := by
  rw [Form.times, times_eq]
  exact spec_mono (Polys.times_spec K.onR K.root a b) fun r h => K.one_iff.2 (by rw [h, K.one_iff.1 ha, K.one_iff.1 hb])
theorem add_value_spec (a b x y s) (v : ℤ) (ha : (readPower ρ ty).one a x) (hb : (readPower ρ ty).one b y) (hs : IsValue ρ s v) :
    Form.add_value P a b s ⦃ r => (readPower ρ ty).one r (x + y * v) ⦄ := by
  rw [Form.add_value, add_scaled_eq]
  refine spec_bind (lend_array a) ?_
  rintro ⟨t, back⟩ ⟨et, eb⟩
  refine spec_bind (of_word K.onR s) fun w hw => spec_bind (add_scaled_spec K.onR t b w (by simp [et])) fun r ⟨lr, hr⟩ =>
    (spec_ok _).2 (K.one_iff.2 ?_)
  rw [← K.one_iff.1 ha, ← K.one_iff.1 hb, ← K.value_up hs, ← hw, mul_comm, ev, ev, ev, ← sm_mul, ← sm_add]
  exact sm_congr fun j _ => by rw [eb _ (by rw [lr, et, len_array]), hr, et, mul_comm]
theorem invert_spec (a x) (ha : (readPower ρ ty).one a x) (u : IsUnit x) :
    Form.invert P a ⦃ r => (readPower ρ ty).one r (Ring.inverse x) ⦄ := by
  obtain rfl := K.one_iff.1 ha
  exact spec_mono (K.inverse a u) fun _ h => K.one_iff.2 h
theorem draw_one_spec (st s y s') (h : From st s) (e : drawChk ρ s = some (y, s')) :
    Form.draw_one P st ⦃ r st' => (readPower ρ ty).one r y ∧ From st' s' ⦄ := by
  obtain ⟨⟨v, s''⟩, hv, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  rw [Form.draw_one, K.ring]
  refine spec_bind (lend_array _) ?_
  rintro ⟨t, back⟩ ⟨et, eb⟩
  refine spec_bind ((numbers_holds K.held.words64).1 ρ).1 fun n hn => spec_bind (K.held.draw st s t 256#usize n v s'' h (hn ▸ K.width) (by simp)
    (by rw [K.words, et, len_array]) (by rw [hn, ← hv, K.degree]; rfl)) ?_
  rintro ⟨st', r⟩ ⟨g, p⟩
  refine (spec_ok _).2 ⟨K.one_iff.2 ?_, g⟩
  rw [K.ofCoefs_sm]
  exact sm_congr fun i hi => by rw [eb _ (p.length.trans (K.words _)), ← K.rd_lift, ← K.see_rd, p.inside i hi, map_intCast]
theorem node_spec (m : Usize) (hm : m.val < 16) : Form.node P m ⦃ r => (readPower ρ ty).one r (knot ρ m.val) ⦄ := by
  unfold Form.node Form.node_loop
  have four := K.four
  refine spec_mono (put_loop (wd (Chk ρ)) (·.val) _ 0 (fun i => ((m.val.testBit i).toNat : Chk ρ)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r h => K.one_iff.2 ?_
  · intro i it it' s _ hi e _ _
    have hi : i.val < 4 := hi
    simp only [Form.node_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (UScalar.ShiftRight_spec _ i (by omega)) fun w ⟨hw, _⟩ => ?_
    step as ⟨y, hy⟩
    refine ⟨_, w &&& P.one, rfl, by simp [hy], ?_⟩
    have : 2 ^ 4 ≤ 2 ^ ty.numBits := Nat.pow_le_pow_right (by norm_num) four
    rw [wd, num, UScalar.val_and, hw, K.one, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by omega), Nat.toNat_testBit, Nat.shiftRight_eq_div_pow,
      Nat.and_one_is_mod]
  · intro it it' t e
    simp [Form.node_loop.body, e]
  · rw [K.knot, Refine.SeedEngine.Proof.digits_along _ (d := 4) hm, along_sm, ev, sm_cut (k := 4) (by simp) fun i h1 _ => by
      rw [h.2, if_neg (by simpa using h1), rd_zero K.zero]]
    exact sm_congr fun i hi => by rw [h.2, if_pos (by simpa using hi), Nat.sub_zero]
theorem is_node_spec (a x) (ha : (readPower ρ ty).one a x) : Form.is_node P a ⦃ r => (r = true ↔ MeetsNode ρ x) ⦄ := by
  obtain rfl := K.one_iff.1 ha
  exact spec_bind (K.low a) fun k hk => spec_mono (bit_is_node k) fun _ h => h.trans hk
theorem read_spec (p : Slice (UScalar ty)) (a : Usize) (h : a.val + degreeOf ρ ≤ per ρ * p.val.length) :
    Form.read P p a ⦃ r => (readPower ρ ty).one r (ofCoefs ρ fun i => (lane ρ p.val (a.val + i) : ℕ)) ⦄ := by
  rw [K.degree, K.per, one_mul] at h
  have := p.property
  unfold Form.read
  refine spec_bind (lend_array _) ?_
  rintro ⟨t, back⟩ ⟨et, eb⟩
  step as ⟨i, ei⟩
  step as ⟨u, eu, lu⟩
  have lu' : u.val.length = 256 := by scalar_tac
  refine spec_bind (copy_spec _ t u (by rw [et, len_array, lu']; rfl)) fun _ e => (spec_ok _).2 (K.one_iff.2 ?_)
  rw [K.ofCoefs_sm, e]
  exact sm_congr fun j hj => by rw [eb _ lu', eu, rd_slice, if_pos (by scalar_tac), Int.cast_natCast, K.lane_rd]
theorem coef_rd {a y} (ha : (readPower ρ ty).one a y) {i : ℕ} (hi : i < 256) : (coef ρ y i : ZMod (size ρ)) = see ρ a.val i := by
  have : y = ofCoefs ρ fun i => (lane ρ a.val i : ℕ) := by
    rw [← K.one_iff.1 ha, K.ofCoefs_sm]
    exact sm_congr fun j _ => by rw [Int.cast_natCast, K.lane_rd]
  rw [this, (checkRings_holds ρ K.notHuge).2.2.1 _ i (K.degree ▸ hi), ZMod.intCast_mod, Int.cast_natCast, see]
theorem write_spec (p : Slice (UScalar ty)) (a : Usize) (b y) (h : a.val + degreeOf ρ ≤ per ρ * p.val.length) (h' : a.val < 2 ^ 62)
    (hb : (readPower ρ ty).one b y) : Form.write P p a b ⦃ r => Became ρ p.val r.val fun i =>
      see ρ p.val i + if a.val ≤ i ∧ i < a.val + degreeOf ρ then (coef ρ y (i - a.val) : ZMod (size ρ)) else 0 ⦄ := by
  rw [K.degree] at h ⊢
  simp only [Form.write, lift, bind_tc_ok]
  refine spec_mono (K.held.add_lanes p b.to_slice a 0#usize 256#usize h (by simp [K.per]) (by simp; omega) (by simp) (K.reduced _) (K.reduced _))
    fun r hr => ⟨hr.1, hr.2.1, fun i hi => (hr.2.2 i hi).trans (congrArg _ ?_)⟩
  refine if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl
  rw [K.coef_rd hb (by omega)]; simp
end Kind

end Refine.LargeEngine.Power
