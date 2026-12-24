import Refine.Nunatak.Proof.Keygen.Words
/-! # The tables of the three proofs, and the values of the dealing -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

theorem negated_dealt (x : Slice U32) {o : Dealt} (h : Below q x.val o) :
    nunatak.keygen.negated x ⦃ r => Table r.val 11264 (negDealt o) ⦄ :=
  spec_mono (negated_has x (has_dealt h)) fun _ h => h.table fun i hi => by simp [dealtAt, not_lt.2 hi]
theorem coeff_past (s : ModPair) (i : ℕ) (h : 2816 ≤ i) : coeff s i = 0 := by
  unfold coeff; rw [dif_neg (by omega), dif_neg (by omega)]
theorem negated_piece (x : Slice U32) {s : ModPair} (h : IsPiece x.val s) :
    nunatak.keygen.negated x ⦃ r => Table r.val 2816 (negPiece s) ⦄ :=
  spec_mono (negated_has x h.has) fun _ h => h.table fun i hi => by simp [coeff_past s i hi]
theorem bit_lt {c : Prop} [Decidable c] {r : ℕ} (h : r = if c then 1 else 0) : r < q := by
  have := Mldsa.q_val; split at h <;> omega
theorem bit_cast {a b r : ℕ} {x y : ZMod 3} (h : r = if a = b then 1 else 0) (ha : a = x.val) (hb : b = y.val) :
    (r : Fq) = if x = y then 1 else 0 := by
  subst ha hb; rw [h]; simp only [ZMod.val_injective 3 |>.eq_iff]; split <;> simp
theorem next_i32 (it : core.ops.range.Range I32) : core.iter.range.IteratorRange.next core.iter.range.StepI32 it
    ⦃ (o : Option I32) (it' : core.ops.range.Range I32) => (if it.start.val < it.end.val then
      o = some it.start ∧ it'.start.val = it.start.val + 1 else o = none ∧ it'.start = it.start) ∧ it'.end = it.end ⦄ := by
  have e1 : core.iter.range.StepI32.partialOrdInst.lt it.start it.end = ok (decide (it.start.val < it.end.val)) := rfl
  have e2 : core.iter.range.StepI32.cloneInst.clone it.start = ok it.start := rfl
  unfold core.iter.range.IteratorRange.next
  rw [e1, e2]
  by_cases h : it.start.val < it.end.val
  · have h1 : it.start.val + 1 ≤ IScalar.max .I32 := by scalar_tac
    simp only [h, decide_true, if_true, bind_tc_ok]
    have key : core.iter.range.IScalarStep.forward_checked it.start 1#usize ⦃ o => ∃ n, o = some n ∧ n.val = it.start.val + 1 ⦄ := by
      unfold core.iter.range.IScalarStep.forward_checked
      rw [dif_pos (by simpa using h1)]
      exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    refine spec_bind key ?_
    rintro _ ⟨n, rfl, hn⟩
    simp [hn]
  · simp [h]

section Bits
variable {x : Slice U32} {X : Digits} (h : Below 3 x.val X) (d : Usize) (hd : d.val < 5632)
include h hd
theorem first_inner (k : ℕ) (hk : k < 2) (u : alloc.vec.Vec U32) (hu : Has u.val (6 * d.val + 3 * k) (u₀ X)) :
    nunatak.keygen.bits_first_loop0_loop0_loop0 ⟨0#u32, 3#u32⟩ x u d ⦃ r => Has r.val (6 * d.val + 3 * (k + 1)) (u₀ X) ⦄ := by
  unfold nunatak.keygen.bits_first_loop0_loop0_loop0
  have l := h.length
  have big := usize_big
  refine span_loop steps32 _ (fun i (v : alloc.vec.Vec U32) => Has v.val (6 * d.val + 3 * k + i) (u₀ X)) _ _ _ _ hu ?_ ?_
  · intro i it it' v _ hi e hv
    have hi : i.val < 3 := hi
    simp only [nunatak.keygen.bits_first_loop0_loop0_loop0.body, e, bind_tc_ok]
    step with at_slice as ⟨w, hw⟩
    step as ⟨b, hb⟩
    have := hv.1
    step as ⟨v', ev⟩
    refine .inl ⟨_, rfl, hv.push ev (bit_lt hb) ?_⟩
    rw [u₀, if_pos (by omega), show (6 * d.val + 3 * k + i.val) / 3 / 2 = d.val by omega,
      show (6 * d.val + 3 * k + i.val) % 3 = i.val by omega]
    exact bit_cast hb (hw ▸ (digit_at h _ hd).1) (ZMod.val_cast_of_lt hi).symm
  · intro it it' v e hv
    simp only [nunatak.keygen.bits_first_loop0_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hv⟩
theorem first_middle (u : alloc.vec.Vec U32) (hu : Has u.val (6 * d.val) (u₀ X)) :
    nunatak.keygen.bits_first_loop0_loop0 ⟨0#i32, 2#i32⟩ x u d ⦃ r => Has r.val (6 * (d.val + 1)) (u₀ X) ⦄ := by
  unfold nunatak.keygen.bits_first_loop0_loop0
  refine loop.spec_decr_nat (fun s : core.ops.range.Range I32 × alloc.vec.Vec U32 => (2 - s.1.start.val).toNat)
    (fun s => s.1.end = 2#i32 ∧ ∃ k : ℕ, k ≤ 2 ∧ s.1.start.val = k ∧ Has s.2.val (6 * d.val + 3 * k) (u₀ X)) _ _ _ ?_
    ⟨rfl, 0, by omega, rfl, hu⟩
  rintro ⟨it, w⟩ ⟨h1, k, hk, h2, h3⟩
  dsimp only at h1 h2 h3
  show nunatak.keygen.bits_first_loop0_loop0.body x d it w ⦃ _ ⦄
  unfold nunatak.keygen.bits_first_loop0_loop0.body
  refine spec_bind (next_i32 it) ?_
  rintro ⟨o, it'⟩ ⟨e1, e2⟩
  dsimp only at e1 e2 ⊢
  rw [h1] at e1 e2
  have two : (2#i32 : I32).val = 2 := rfl
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_bind (first_inner h d hd k (by omega) w h3) fun v hv => (spec_ok _).2 ?_
    exact ⟨⟨e2, k + 1, by omega, by dsimp only; omega, hv⟩, by dsimp only; omega⟩
  · obtain ⟨rfl, -⟩ := e1
    obtain rfl : k = 2 := by omega
    exact (spec_ok _).2 h3
theorem second_inner (bit : U32) (h1 : 1 ≤ bit.val) (h2 : bit.val < 3) (u : alloc.vec.Vec U32)
    (hu : Has u.val (6 * d.val + 3 * (bit.val - 1)) (v₀ X)) :
    nunatak.keygen.bits_second_loop0_loop0_loop0 ⟨0#u32, 3#u32⟩ x u d bit ⦃ r => Has r.val (6 * d.val + 3 * bit.val) (v₀ X) ⦄ := by
  unfold nunatak.keygen.bits_second_loop0_loop0_loop0
  have l := h.length
  have big := usize_big
  refine span_loop steps32 _ (fun i (v : alloc.vec.Vec U32) => Has v.val (6 * d.val + 3 * (bit.val - 1) + i) (v₀ X)) _ _ _ _ hu
    ?_ ?_
  · intro i it it' v _ hi e hv
    have hi : i.val < 3 := hi
    simp only [nunatak.keygen.bits_second_loop0_loop0_loop0.body, e, bind_tc_ok]
    step with at_slice as ⟨w, hw⟩
    step as ⟨s, hs⟩
    step as ⟨t, ht⟩
    step as ⟨m, hm⟩
    step as ⟨b, hb⟩
    have := hv.1
    step as ⟨v', ev⟩
    refine .inl ⟨_, rfl, hv.push ev (bit_lt hb) ?_⟩
    rw [v₀, if_pos (by omega), show (6 * d.val + 3 * (bit.val - 1) + i.val) / 3 / 2 = d.val by omega,
      show (6 * d.val + 3 * (bit.val - 1) + i.val) % 3 = i.val by omega,
      show (6 * d.val + 3 * (bit.val - 1) + i.val) / 3 % 2 + 1 = bit.val by omega]
    refine bit_cast hb (hw ▸ (digit_at h _ hd).1) ?_
    rw [hm, show t.val = bit.val + 3 - i.val by omega]
    generalize bit.val = a at h1 h2
    generalize i.val = c at hi
    interval_cases a <;> interval_cases c <;> decide
  · intro it it' v e hv
    simp only [nunatak.keygen.bits_second_loop0_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rwa [show 6 * d.val + 3 * bit.val = 6 * d.val + 3 * (bit.val - 1) + 3 by omega]⟩
theorem second_middle (u : alloc.vec.Vec U32) (hu : Has u.val (6 * d.val) (v₀ X)) :
    nunatak.keygen.bits_second_loop0_loop0 ⟨1#u32, 3#u32⟩ x u d ⦃ r => Has r.val (6 * (d.val + 1)) (v₀ X) ⦄ := by
  unfold nunatak.keygen.bits_second_loop0_loop0
  refine span_loop steps32 _ (fun i (v : alloc.vec.Vec U32) => Has v.val (6 * d.val + 3 * (i - 1)) (v₀ X)) _ _ _ _ hu ?_ ?_
  · intro i it it' v h1 hi e hv
    simp only [nunatak.keygen.bits_second_loop0_loop0.body, e, bind_tc_ok]
    exact spec_bind (second_inner h d hd i h1 hi v hv) fun v' hv' => (spec_ok _).2 (.inl ⟨_, rfl, hv'⟩)
  · intro it it' v e hv
    simp only [nunatak.keygen.bits_second_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hv⟩
end Bits
theorem bits_first_spec (xa : Slice U32) {xA : Digits} (h : Below 3 xa.val xA) :
    nunatak.keygen.bits_first xa ⦃ u => Table u.val 33792 (u₀ xA) ⦄ := by
  unfold nunatak.keygen.bits_first nunatak.keygen.bits_first_loop0
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => Has v.val (6 * k) (u₀ xA)) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · intro d it it' v hd e hv
    simp only [nunatak.keygen.bits_first_loop0.body, e, bind_tc_ok]
    exact spec_bind (first_middle h d (hn ▸ hd) v hv) fun v' hv' => (spec_ok _).2 ⟨_, rfl, hv'⟩
  · intro it it' v e hv
    simp only [nunatak.keygen.bits_first_loop0.body, e, bind_tc_ok, spec_ok]
    rw [hn] at hv
    exact ⟨_, rfl, hv.table fun i hi => if_neg (by omega)⟩
theorem bits_second_spec (xb : Slice U32) {xB : Digits} (h : Below 3 xb.val xB) :
    nunatak.keygen.bits_second xb ⦃ v => Table v.val 33792 (v₀ xB) ⦄ := by
  unfold nunatak.keygen.bits_second nunatak.keygen.bits_second_loop0
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => Has v.val (6 * k) (v₀ xB)) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · intro d it it' v hd e hv
    simp only [nunatak.keygen.bits_second_loop0.body, e, bind_tc_ok]
    exact spec_bind (second_middle h d (hn ▸ hd) v hv) fun v' hv' => (spec_ok _).2 ⟨_, rfl, hv'⟩
  · intro it it' v e hv
    simp only [nunatak.keygen.bits_second_loop0.body, e, bind_tc_ok, spec_ok]
    rw [hn] at hv
    exact ⟨_, rfl, hv.table fun i hi => if_neg (by omega)⟩
theorem dealt_spec (xa xb dealt1 : Slice U32) {xA xB : Digits} {o : Dealt} (ha : Below 3 xa.val xA) (hb : Below 3 xb.val xB)
    (ho : Below q dealt1.val o) : nunatak.keygen.dealt xa xb dealt1 ⦃ d => Below q d.val (dealtTwo xA xB o) ⦄ := by
  unfold nunatak.keygen.dealt nunatak.keygen.dealt_loop
  step as ⟨a, _⟩
  step as ⟨n, hn⟩
  have la := ha.length; have lb := hb.length; have ho := has_dealt ho; have lo := ho.1
  have big := usize_big
  let f (p : ℕ) : Fq := (if digitAt xA (p / 2) + digitAt xB (p / 2) = ((p % 2 + 1 : ℕ) : ZMod 3) then 1 else 0) - dealtAt o p
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => Has v.val (2 * k) f) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · intro d it it' v hd e hv
    have hd : d.val < 5632 := hn ▸ hd
    simp only [nunatak.keygen.dealt_loop.body, e, bind_tc_ok, Std.lift]
    step with at_slice as ⟨x, hx⟩
    step with at_slice as ⟨y, hy⟩
    obtain ⟨x1, x2⟩ := digit_at ha _ hd
    obtain ⟨y1, y2⟩ := digit_at hb _ hd
    rw [← hx] at x1 x2; rw [← hy] at y1 y2
    have s : (core.num.U32.wrapping_add x y).val = x.val + y.val := by
      simp only [core.num.U32.wrapping_add, UScalar.wrapping_add_val_eq, Mldsa.size32]; omega
    step as ⟨m, hm⟩
    have em : m.val = (digitAt xA d.val + digitAt xB d.val).val := by rw [hm, s, x1, y1, ZMod.val_add]
    step as ⟨b1, h1⟩
    step as ⟨i4, h4⟩
    step with at_slice as ⟨w1, hw1⟩
    have o1 := ho.2 i4.val (by omega)
    rw [← hw1] at o1
    refine spec_bind (Mldsa.sub_spec _ _ (bit_lt h1) o1.1) ?_
    rintro r1 ⟨l1, e1⟩
    have := hv.1
    step as ⟨v1, ev1⟩
    have hv1 : Has v1.val (2 * d.val + 1) f := hv.push ev1 l1 (by
      rw [e1, o1.2, h4, bit_cast (y := 1) h1 em rfl]
      simp only [f, show 2 * d.val / 2 = d.val by omega, show 2 * d.val % 2 + 1 = 1 by omega, Nat.cast_one])
    step as ⟨b2, h2⟩
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    step with at_slice as ⟨w2, hw2⟩
    have o2 := ho.2 i9.val (by omega)
    rw [← hw2] at o2
    refine spec_bind (Mldsa.sub_spec _ _ (bit_lt h2) o2.1) ?_
    rintro r2 ⟨l2, e2⟩
    have := hv1.1
    step as ⟨v2, ev2⟩
    refine ⟨_, rfl, hv1.push ev2 l2 ?_⟩
    rw [e2, o2.2, h9, h8, bit_cast (y := 2) h2 em rfl]
    simp only [f, show (2 * d.val + 1) / 2 = d.val by omega, show (2 * d.val + 1) % 2 + 1 = 2 by omega, Nat.cast_ofNat]
  · intro it it' v e hv
    simp only [nunatak.keygen.dealt_loop.body, e, bind_tc_ok, spec_ok]
    rw [hn] at hv
    exact ⟨_, rfl, hv.below fun i => by simp [f, dealtTwo, dealtAt]⟩
theorem dealt_factors_spec (d : Slice U32) {o : Dealt} (h : Below q d.val o) :
    nunatak.keygen.dealt_factors d ⦃ u => Table u.val 11264 (uOf o) ⦄ := by
  unfold nunatak.keygen.dealt_factors nunatak.keygen.dealt_factors_loop
  step as ⟨a, _⟩
  step as ⟨n, hn⟩
  have ho := has_dealt h; have lo := ho.1
  have big := usize_big
  have hq := Mldsa.q_val
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => Has v.val k (uOf o)) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < 11264 := hn ▸ hi
    simp only [nunatak.keygen.dealt_factors_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨s, hs⟩
    have es : (s &&& 1#u32).val = i.val / 2 % 2 := by
      rw [UScalar.val_and, show (1#u32 : U32).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hs, UScalar.cast_val_eq, Nat.mod_eq_of_lt (hi.trans (by decide)), Nat.shiftRight_eq_div_pow]
    step as ⟨t, ht⟩
    step as ⟨w, hw⟩
    step with at_slice as ⟨y, hy⟩
    have oy := ho.2 i hi
    rw [← hy] at oy
    refine spec_bind (Mldsa.mul_spec _ _ (by omega) oy.1) ?_
    rintro r ⟨lr, er⟩
    have := hv.1
    step as ⟨v', ev⟩
    refine ⟨_, rfl, hv.push ev lr ?_⟩
    rw [er, oy.2, uOf]
    split
    · rw [show w.val = 3 by omega]; rfl
    · rw [show w.val = 1 by omega]; rfl
  · intro it it' v e hv
    simp only [nunatak.keygen.dealt_factors_loop.body, e, bind_tc_ok, spec_ok]
    rw [hn] at hv
    exact ⟨_, rfl, hv.table fun i hi => by simp [uOf, dealtAt, not_lt.2 hi]⟩
theorem digit_factors_spec (xc : Slice U32) {xC : Digits} (h : Below 3 xc.val xC) :
    nunatak.keygen.digit_factors xc ⦃ v => Table v.val 11264 (vOf xC) ⦄ := by
  unfold nunatak.keygen.digit_factors nunatak.keygen.digit_factors_loop
  step as ⟨a, _⟩
  step as ⟨n, hn⟩
  have l := h.length
  have big := usize_big
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => Has v.val (2 * k) (vOf xC)) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · intro d it it' v hd e hv
    have hd : d.val < 5632 := hn ▸ hd
    simp only [nunatak.keygen.digit_factors_loop.body, e, bind_tc_ok]
    step with at_slice as ⟨x, hx⟩
    refine spec_bind (coefficients_spec x _ (hx ▸ (digit_at h _ hd).1)) ?_
    rintro k ⟨l1, e1, l2, e2⟩
    step with at_array as ⟨k1, hk1⟩
    have := hv.1
    step as ⟨v1, ev1⟩
    have hv1 : Has v1.val (2 * d.val + 1) (vOf xC) := hv.push ev1 (hk1 ▸ l1) (by
      rw [hk1, vOf, if_pos (by omega), show 2 * (2 * d.val / 4) + 2 * d.val % 4 / 2 = d.val by omega]
      exact e1.trans (if_pos (by omega)).symm)
    step with at_array as ⟨k2, hk2⟩
    have := hv1.1
    step as ⟨v2, ev2⟩
    refine ⟨_, rfl, hv1.push ev2 (hk2 ▸ l2) ?_⟩
    rw [hk2, vOf, if_pos (by omega), show 2 * ((2 * d.val + 1) / 4) + (2 * d.val + 1) % 4 / 2 = d.val by omega]
    exact e2.trans (if_neg (by omega)).symm
  · intro it it' v e hv
    simp only [nunatak.keygen.digit_factors_loop.body, e, bind_tc_ok, spec_ok]
    rw [hn] at hv
    exact ⟨_, rfl, hv.table fun i hi => if_neg (by omega)⟩
theorem four_products (u v : Slice U32) {U V : ℕ → Fq} (hu : Has u.val 11264 U) (hv : Has v.val 11264 V) (a b : Usize)
    (hb : b.val = a.val + 4) (h : b.val ≤ 11264) : nunatak.keygen.signer_values_loop0_loop0 ⟨a, b⟩ u v 0#u64 ⦃ s =>
      s.val < 2 ^ 52 ∧ (s.val : Fq) = ∑ t ∈ Finset.range 4, U (a.val + t) * V (a.val + t) ⦄ := by
  unfold nunatak.keygen.signer_values_loop0_loop0
  have lu := hu.1; have lv := hv.1
  have hq := Mldsa.q_val
  refine index_loop _ (fun k (s : U64) => a.val ≤ k ∧ s.val ≤ (k - a.val) * 2 ^ 46 ∧
    (s.val : Fq) = ∑ t ∈ Finset.range (k - a.val), U (a.val + t) * V (a.val + t)) _ _ _ _ (by omega) (by simp) ?_ ?_
  · rintro t it it' s ht e ⟨h0, h1, h2⟩
    simp only [nunatak.keygen.signer_values_loop0_loop0.body, e, bind_tc_ok, Std.lift]
    step with at_slice as ⟨x, hx⟩
    step with at_slice as ⟨y, hy⟩
    have ox := hu.2 t (by omega); have oy := hv.2 t (by omega)
    rw [← hx] at ox; rw [← hy] at oy
    have p : x.val * y.val < 2 ^ 46 := (Nat.mul_lt_mul'' (ox.1.trans (show q < 2 ^ 23 by decide))
      (oy.1.trans (show q < 2 ^ 23 by decide))).trans_eq (by norm_num)
    have w : (core.num.U64.wrapping_add s (core.num.U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y))).val =
        s.val + x.val * y.val := by
      have : (t.val - a.val) * 2 ^ 46 ≤ 3 * 2 ^ 46 := Nat.mul_le_mul_right _ (by omega)
      simp only [core.num.U64.wrapping_add, core.num.U64.wrapping_mul, UScalar.wrapping_add_val_eq, UScalar.wrapping_mul_val_eq,
        Mldsa.size64, UScalar.cast_val_eq, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (a := x.val) (by omega), Nat.mod_eq_of_lt (a := y.val) (by omega),
        Nat.mod_eq_of_lt (a := x.val * y.val) (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨_, rfl, by omega, ?_, ?_⟩
    · rw [w, show t.val + 1 - a.val = t.val - a.val + 1 by omega, Nat.add_mul]; omega
    · rw [w, show t.val + 1 - a.val = t.val - a.val + 1 by omega, Finset.sum_range_succ, ← h2,
        show a.val + (t.val - a.val) = t.val by omega, ← ox.2, ← oy.2]
      push_cast; rfl
  · rintro it it' s e ⟨-, h1, h2⟩
    simp only [nunatak.keygen.signer_values_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    rw [show b.val - a.val = 4 by omega] at h1 h2
    exact ⟨_, rfl, by omega, h2⟩
theorem signer_values_spec (u v piece : Slice U32) {o : Dealt} {xC : Digits} {s : ModPair} (hu : Table u.val 11264 (uOf o))
    (hv : Table v.val 11264 (vOf xC)) (hs : IsPiece piece.val s) :
    nunatak.keygen.signer_values u v piece ⦃ d => IsPiece d.val (dOf o xC s) ⦄ := by
  unfold nunatak.keygen.signer_values nunatak.keygen.signer_values_loop0
  step as ⟨a, _⟩
  step as ⟨n, hn⟩
  have hs := hs.has; have ls := hs.1
  have big := usize_big
  have hq := Mldsa.q_val
  refine index_loop _ (fun k (d : alloc.vec.Vec U32) => Has d.val k fun c =>
    ∑ t ∈ Finset.range 4, uOf o (4 * c + t) * vOf xC (4 * c + t) - coeff s c) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · intro c it it' d hc e hd
    have hc : c.val < 2816 := hn ▸ hc
    simp only [nunatak.keygen.signer_values_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    refine spec_bind (four_products u v hu.has hv.has i i2 (by omega) (by omega)) ?_
    rintro t ⟨lt, et⟩
    refine spec_bind (Mldsa.reduce_spec t lt) fun r hr => ?_
    step with at_slice as ⟨y, hy⟩
    have oy := hs.2 c hc
    rw [← hy] at oy
    refine spec_bind (Mldsa.sub_spec _ _ (hr ▸ Nat.mod_lt _ (by omega)) oy.1) ?_
    rintro w ⟨lw, ew⟩
    have := hd.1
    step as ⟨d', ed⟩
    refine ⟨_, rfl, hd.push ed lw ?_⟩
    rw [ew, oy.2, hr, ZMod.natCast_mod, et, hi]
  · intro it it' d e hd
    simp only [nunatak.keygen.signer_values_loop0.body, e, bind_tc_ok, spec_ok]
    rw [hn] at hd
    exact ⟨_, rfl, hd.piece⟩
theorem third_piece_spec (d1 d2 xc : Slice U32) {d₁ d₂ : ModPair} {xC : Digits} (h₁ : IsPiece d1.val d₁) (h₂ : IsPiece d2.val d₂)
    (h : Below 3 xc.val xC) : nunatak.keygen.third_piece d1 d2 xc ⦃ s => IsPiece s.val (pieceC d₁ d₂ xC) ⦄ := by
  unfold nunatak.keygen.third_piece nunatak.keygen.third_piece_loop
  step as ⟨a, _⟩
  step as ⟨n, hn⟩
  have h₁ := h₁.has; have h₂ := h₂.has; have l₁ := h₁.1; have l₂ := h₂.1; have l := h.length
  have big := usize_big
  have hq := Mldsa.q_val
  refine index_loop _ (fun k (d : alloc.vec.Vec U32) => Has d.val k fun c => coeff d₁ c + coeff d₂ c +
    3 * ((digitAt xC (2 * c)).val : Fq) + ((digitAt xC (2 * c + 1)).val : Fq) - 4) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · intro c it it' d hc e hd
    have hc : c.val < 2816 := hn ▸ hc
    simp only [nunatak.keygen.third_piece_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨i, hi⟩
    step with at_slice as ⟨x, hx⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step with at_slice as ⟨y, hy⟩
    obtain ⟨x1, x2⟩ := digit_at h i.val (by omega)
    obtain ⟨y1, y2⟩ := digit_at h i4.val (by omega)
    rw [← hx] at x1 x2; rw [← hy] at y1 y2
    have w : (core.num.U32.wrapping_add (core.num.U32.wrapping_mul 3#u32 x) y).val = 3 * x.val + y.val := by
      simp only [core.num.U32.wrapping_add, core.num.U32.wrapping_mul, UScalar.wrapping_add_val_eq, UScalar.wrapping_mul_val_eq,
        Mldsa.size32, show (3#u32 : U32).val = 3 from rfl]; omega
    step with at_slice as ⟨p1, hp1⟩
    step with at_slice as ⟨p2, hp2⟩
    have o1 := h₁.2 c hc; have o2 := h₂.2 c hc
    rw [← hp1] at o1; rw [← hp2] at o2
    refine spec_bind (Mldsa.add_spec _ _ o1.1 o2.1) ?_
    rintro s1 ⟨l1, e1⟩
    refine spec_bind (Mldsa.sub_spec _ _ (by omega) (by decide)) ?_
    rintro s2 ⟨l2, e2⟩
    refine spec_bind (Mldsa.add_spec _ _ l1 l2) ?_
    rintro s3 ⟨l3, e3⟩
    have := hd.1
    step as ⟨d', ed⟩
    refine ⟨_, rfl, hd.push ed l3 ?_⟩
    rw [e3, e1, e2, o1.2, o2.2, w, x1, y1, hi, hi4, hi3, show (4#u32 : U32).val = 4 from rfl]
    push_cast; ring
  · intro it it' d e hd
    simp only [nunatak.keygen.third_piece_loop.body, e, bind_tc_ok, spec_ok]
    rw [hn] at hd
    exact ⟨_, rfl, hd.piece⟩

end Refine.Nunatak.Keygen
