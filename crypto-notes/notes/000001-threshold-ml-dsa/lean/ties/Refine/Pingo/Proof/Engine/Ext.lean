import Refine.Pingo.Proof.Engine.Small
import Refine.Pingo.Proof.Engine.Gather
import Refine.Pingo.Proof.Engine.Bits
/-! # The large field -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open ControlFlow Rust.Scalar
variable (τ : Tower)

theorem len8 (x : Std.Array U32 8#usize) : x.val.length = 8 := x.property
theorem set8 (x : Std.Array U32 8#usize) (i : Usize) (hi : i.val < 8) (v) (j : ℕ) : (x.set i v).val[j]! = if j = i.val then v else x.val[j]! :=
  Sq.set_get x i v j hi
theorem planes_bits {p : ℕ → ℕ} {n : ℕ} (h : ∀ c < 8, ∀ a < 32, (p c).testBit a = n.testBit (32 * c + a)) : planes τ p = valueOf τ.z τ.Z n := by
  rw [valueOf_planes]
  refine Finset.sum_congr rfl fun c hc => congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
  have := Finset.mem_range.1 ha
  rw [bitE, bitE, h c (Finset.mem_range.1 hc) a this, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true this, Bool.true_and, add_comm]
theorem plane_bit (b : Bool) : plane τ b.toNat = b.toNat := by
  rw [plane, Finset.sum_eq_single 0] <;> cases b <;> simp [bitE]
  intro a _ h; rw [Nat.testBit_one_eq_true_iff_self_eq_zero.not.2 h |> Bool.eq_false_iff.2]; simp
theorem and_one_shift {ty} (x o : UScalar ty) (h : o.val = 1) (a c : ℕ) (hx : x.val = a >>> c) : (x &&& o).val = (a.testBit c).toNat := by
  rw [UScalar.val_and, h, hx, Nat.and_one_is_mod, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]

theorem ext_zero : extVal τ ext.Ext.ZERO = 0 := by
  unfold extVal planes ext.Ext.ZERO
  exact Finset.sum_eq_zero fun c hc => by beta_reduce; rw [Sq.rep_get (N := 8#usize) _ _ (Finset.mem_range.1 hc)]; simp [plane_nought]
theorem ext_small_spec (a : U8) : ext.Ext.small a ⦃ r => extVal τ r = τ.byte a.val ⦄ := by
  unfold ext.Ext.small ext.Ext.small_loop
  refine spec_bind (Pₘ := fun r => extVal τ r = τ.byte a.val) ?_ fun r hr => (spec_ok _).2 hr
  refine index_loop _ (fun j (q : Std.Array U32 8#usize) => ∀ c < j, (q.val[c]!).val = (a.val.testBit c).toNat) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro c it it' q hc' e h
    have hc : c.val < 8 := hc'
    simp only [ext.Ext.small_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i, hi, _⟩
    rw [updA _ _ _ hc', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun d hd => ?_⟩
    rw [set8 _ _ hc]; split_ifs with g
    · rw [g]; exact and_one_shift _ _ rfl _ _ (by rw [UScalar.cast_val_eq, hi]; exact Nat.mod_eq_of_lt (by rw [← hi]; scalar_tac))
    · exact h d (by omega)
  · intro it it' q e h
    simp only [ext.Ext.small_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    unfold extVal planes Tower.byte
    exact Finset.sum_congr rfl fun c hc => by beta_reduce; rw [h c (Finset.mem_range.1 hc), plane_bit, mul_comm]
theorem decode_spec (b : Slice U8) (h : 32 ≤ b.length) : ext.Ext.decode b ⦃ r => extVal τ r = τ.get ((bytes b.val).take 32) ⦄ := by
  unfold ext.Ext.decode ext.Ext.decode_loop
  refine spec_bind (Pₘ := fun r => extVal τ r = τ.get ((bytes b.val).take 32)) ?_ fun r hr => (spec_ok _).2 hr
  refine index_loop _ (fun j (q : Std.Array U32 8#usize) => ∀ c < 8, ∀ a < 32, (q.val[c]!).val.testBit a =
    (decide (4 * c + a / 8 < j) && (b.val[4 * c + a / 8]!).val.testBit (a % 8))) _ _ _ _ (by simp)
    (fun c hc a _ => by rw [Sq.rep_get _ _ hc]; simp) ?_ ?_
  · intro i it it' q hi e g
    replace hi : i.val < 32 := hi
    simp only [ext.Ext.decode_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, getS b i (by simp at h; omega)]
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5, _⟩
    step as ⟨i6, h6⟩
    have l6 : i6.val < 8 := by omega
    rw [getA q i6 l6, bind_tc_ok, updA q i6 _ l6, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun c hc a ha => ?_⟩
    rw [set8 _ _ l6]; split_ifs with s
    · have bl : (b.val[i.val]!).val < 2 ^ 8 := U8.lt_succ_max _
      have sz : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
      rw [UScalar.val_or, Nat.testBit_or, ← s, g c hc a ha, h5, sz, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, UScalar.cast_val_eq,
        Nat.mod_eq_of_lt (bl.trans (by norm_num)), decide_eq_true ha, Bool.true_and]
      by_cases t : 4 * c + a / 8 = i.val
      · rw [t, decide_eq_false (lt_irrefl _), decide_eq_true (by omega), decide_eq_true (by omega), show a - i4.val = a % 8 by omega]; simp
      · rw [show decide (4 * c + a / 8 < i.val + 1) = decide (4 * c + a / 8 < i.val) by simp; omega]
        by_cases u : i4.val ≤ a
        · rw [Nat.testBit_lt_two_pow (x := (b.val[i.val]!).val) (bl.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
        · rw [decide_eq_false (p := a ≥ i4.val) u]; simp
    · rw [g c hc a ha]; congr 1; simp; omega
  · intro it it' q e g
    simp only [ext.Ext.decode_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, planes_bits τ fun c hc a ha => ?_⟩
    have l : 4 * c + a / 8 < b.val.length := by simp at h; omega
    rw [g c hc a ha, testBit_number, show (32 * c + a) / 8 = 4 * c + a / 8 by omega, show (32 * c + a) % 8 = a % 8 by omega,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, decide_eq_true (by simp; omega), Bool.true_and, getElem!_pos b.val _ l]
    simp [bytes]
theorem of_words_spec (w : Slice U64) (h : 4 ≤ w.length) :
    ext.Ext.of_words w ⦃ r => extVal τ r = valueOf τ.z τ.Z (Nat.ofDigits (2 ^ 64) (nats (w.val.take 4))) ⦄ := by
  unfold ext.Ext.of_words ext.Ext.of_words_loop
  refine spec_bind (Pₘ := fun r => extVal τ r = valueOf τ.z τ.Z (Nat.ofDigits (2 ^ 64) (nats (w.val.take 4)))) ?_ fun r hr => (spec_ok _).2 hr
  refine index_loop _ (fun j (q : Std.Array U32 8#usize) => ∀ c < j, (q.val[c]!).val = (w.val[c / 2]!).val >>> (32 * (c % 2)) % 2 ^ 32)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro c it it' q hc' e g
    have hc : c.val < 8 := hc'
    simp only [ext.Ext.of_words_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i, hi⟩
    rw [getS w i (by simp at h; omega), bind_tc_ok]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4, _⟩
    rw [updA _ _ _ hc', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun d hd => ?_⟩
    rw [set8 _ _ hc]; split_ifs with s
    · rw [UScalar.cast_val_eq, h4, h3, h2, hi, s]; rfl
    · exact g d (by omega)
  · intro it it' q e g
    simp only [ext.Ext.of_words_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, planes_bits τ fun c hc a ha => ?_⟩
    rw [g c hc, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true ha, Bool.true_and]
    obtain ⟨x0, x1, x2, x3, t, hw⟩ : ∃ x0 x1 x2 x3 t, w.val = x0 :: x1 :: x2 :: x3 :: t := by
      simp only [Slice.length] at h
      match hv : w.val, h with
      | x0 :: x1 :: x2 :: x3 :: t, _ => exact ⟨_, _, _, _, _, rfl⟩
    have e' : Nat.ofDigits (2 ^ 64) (nats (w.val.take 4)) = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * x3.val + x2.val) + x1.val) + x0.val := by
      simp [hw, nats, Nat.ofDigits_cons]; ring
    rw [e', hw, Nat.testBit_two_pow_mul_add _ (U64.lt_succ_max _), Nat.testBit_two_pow_mul_add _ (U64.lt_succ_max _),
      Nat.testBit_two_pow_mul_add _ (U64.lt_succ_max _)]
    obtain ⟨d, s, hs, rfl⟩ : ∃ d s, s < 2 ∧ c = 2 * d + s := ⟨c / 2, c % 2, by omega, by omega⟩
    rw [show (2 * d + s) / 2 = d by omega, show (2 * d + s) % 2 = s by omega]
    have hd : d < 4 := by omega
    interval_cases d <;> split_ifs <;> first | omega | exact congrArg _ (by omega)
theorem encode_spec (x : ext.Ext) (out : alloc.vec.Vec U8) (h : out.length + 32 ≤ Usize.max) :
    ext.Ext.encode x out ⦃ r => bytes r.val = bytes out.val ++ τ.put (extVal τ x) ⦄ := by
  unfold ext.Ext.encode ext.Ext.encode_loop
  refine index_loop _ (fun j (q : ext.Ext × alloc.vec.Vec U8) => q.1 = x ∧ ∃ B, bytes q.2.val = bytes out.val ++ B ∧ B.length = 4 * j ∧
    ∀ c < j, ∀ a < 32, (x.val[c]!).val.testBit a = (number B).testBit (32 * c + a)) _ _ _ _ (by simp) ⟨rfl, [], by simp⟩ ?_ ?_
  · rintro c it it' ⟨x, q⟩ hc' e ⟨rfl, B, g1, g2, g3⟩
    dsimp only at g1 g3
    have hc : c.val < 8 := hc'
    have l : q.val.length = out.val.length + 4 * c.val := by simpa [g2] using congrArg List.length g1
    simp only [ext.Ext.encode_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, getA _ _ hc']
    step as ⟨u, hu⟩
    refine ⟨_, rfl, rfl, B ++ le 4 (x.val[c.val]!).val, by rw [hu, bytes_append, to_slice_val, u32_to_le, g1, List.append_assoc], by simp [g2]; omega,
      fun d hd a ha => ?_⟩
    rw [testBit_number]
    by_cases s : d = c.val
    · rw [List.getD_append_right _ _ _ _ (by omega), s, ← testBit_le 4 _ a (by omega), testBit_number, g2,
        show (32 * c.val + a) / 8 - 4 * c.val = a / 8 by omega, show (32 * c.val + a) % 8 = a % 8 by omega]
    · rw [List.getD_append _ _ _ _ (by omega), g3 d (by omega) a ha, testBit_number]
  · rintro it it' ⟨_, q⟩ e ⟨rfl, B, g1, g2, g3⟩
    simp only [ext.Ext.encode_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [g1, extVal, planes_bits τ g3, ← Tower.get, put_get τ B g2]⟩
theorem ext_plus_spec (x y : ext.Ext) : ext.Ext.plus x y ⦃ r => extVal τ r = extVal τ x + extVal τ y ⦄ := by
  unfold ext.Ext.plus ext.Ext.plus_loop
  refine spec_bind (Pₘ := fun r => extVal τ r = extVal τ x + extVal τ y) ?_ fun r hr => (spec_ok _).2 hr
  refine index_loop _ (fun j (q : ext.Ext × Std.Array U32 8#usize) => q.1 = y ∧ ∀ c, (q.2.val[c]!).val =
    if c < j then (x.val[c]!).val ^^^ (y.val[c]!).val else (x.val[c]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro c it it' ⟨_, q⟩ hc' e ⟨rfl, g⟩
    have hc : c.val < 8 := hc'
    simp only [ext.Ext.plus_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, getA _ _ hc', updA _ _ _ hc', spec_ok]
    refine ⟨_, rfl, rfl, fun d => ?_⟩
    dsimp only at g ⊢
    rw [set8 _ _ hc]
    by_cases s : d = c.val
    · rw [if_pos s, UScalar.val_xor, g, if_neg (lt_irrefl _), if_pos (by omega), s]
    · rw [if_neg s, g]; simp only [show d < c.val + 1 ↔ d < c.val by omega]
  · rintro it it' ⟨_, q⟩ e ⟨rfl, g⟩
    simp only [ext.Ext.plus_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [extVal, extVal, extVal, planes, planes, planes, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c hc => by rw [g, if_pos (show c < (8#usize).val from Finset.mem_range.1 hc), plane_xor, mul_add]
theorem ext_double_spec (x : ext.Ext) : ext.Ext.double x ⦃ r => extVal τ r = τ.z * extVal τ x ⦄ := by
  simp (disch := decide) only [ext.Ext.double, getA, bind_tc_ok, lift, spec_ok]
  simp [extVal, planes, Finset.sum_range_succ, Array.make, plane_xor]
  linear_combination -plane τ (x.val[7]'(by rw [len8]; norm_num)).val * τ.small
theorem scale_spec (x : ext.Ext) (a : U8) : ext.Ext.scale x a ⦃ r => extVal τ r = τ.byte a.val * extVal τ x ⦄ := by
  unfold ext.Ext.scale ext.Ext.scale_loop
  refine up_loop _ (fun j (q : ext.Ext × ext.Ext) => extVal τ q.1 = (∑ c ∈ range j, (a.val.testBit c).toNat * τ.z ^ c) * extVal τ x ∧
    extVal τ q.2 = τ.z ^ j * extVal τ x) _ _ 8 rfl _ (by simp [ext_zero]) ?_ ?_
  · rintro k i it it' ⟨o, y⟩ hk hi e ⟨g1, g2⟩
    dsimp only at g1 g2
    simp only [ext.Ext.scale_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨s, hs, _⟩
    have b := and_one_shift s 1#u8 rfl a.val k (by rw [hs, hi]; rfl)
    have p : (if (s &&& 1#u8) = 1#u8 then ext.Ext.plus o y else ok o) ⦃ r => extVal τ r = extVal τ o + (a.val.testBit k).toNat * extVal τ y ⦄ := by
      split_ifs with c
      · rw [← b, c]; exact spec_mono (ext_plus_spec τ o y) fun r hr => by simpa using hr
      · have : (a.val.testBit k).toNat = 0 := by
          have := Bool.toNat_le (a.val.testBit k)
          have : (s &&& 1#u8).val ≠ 1 := fun h => c (UScalar.eq_of_val_eq h)
          omega
        simp [this]
    step with p as ⟨o1, h1⟩
    step with ext_double_spec τ y as ⟨y1, h2⟩
    exact ⟨_, rfl, by rw [h1, g1, g2, Finset.sum_range_succ]; ring, by rw [h2, g2]; ring⟩
  · rintro it it' ⟨o, y⟩ e ⟨g1, _⟩
    simp only [ext.Ext.scale_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g1⟩

theorem shl_holes (r : I32) (k : ℕ) (hr : r.val = k) (hk : k < 4) : ∃ m : U64, ext.HOLES <<< r = ok m ∧ Holes m.val k 64 := by
  obtain ⟨m, e, h, -⟩ := spec_imp_exists (U64.ShiftLeft_IScalar_spec ext.HOLES r (by omega) (by omega))
  refine ⟨m, e, ?_⟩
  rw [h, show IScalar.toNat r = k by simp [IScalar.toNat, hr], show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], ext.HOLES]
  exact (holes_all k hk).1
theorem Holes.short {m k} (h : Holes m k 64) : Holes m k 32 := fun p hp => h p (by omega)
theorem wmul (a b : U64) (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) : (core.num.U64.wrapping_mul a b).val = a.val * b.val := by
  rw [core.num.U64.wrapping_mul_val_eq]
  exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; nlinarith)
theorem wide_part (x : U32) (m : U64) {i} (hi : i < 4) (h : Holes m.val i 32) : (UScalar.cast .U64 x &&& m).val = part x.val i * 2 ^ i := by
  have : x.val < 2 ^ 32 := U32.lt_succ_max _
  rw [UScalar.val_and, UScalar.cast_val_eq, Nat.mod_eq_of_lt (this.trans (by norm_num)), and_holes this hi h]
theorem clmul_spec (x y : U32) : ext.clmul x y ⦃ r => poly τ r.val = plane τ x.val * plane τ y.val ⦄ := by
  let t (r i : ℕ) := cls τ r (part x.val i * 2 ^ i * (part y.val ((r + 4 - i) % 4) * 2 ^ ((r + 4 - i) % 4)))
  unfold ext.clmul ext.clmul_loop0
  refine up_loop _ (fun j (o : U64) => poly τ o.val = ∑ r ∈ range j, ∑ i ∈ range 4, t r i ∧ ∀ p, o.val.testBit p = true → p % 4 < j)
    _ _ 4 rfl _ (by simp [poly_zero]) ?_ ?_
  · intro k r it it' o hk hr e ⟨g1, g2⟩
    have inner : ext.clmul_loop0_loop0 ⟨0#i32, 4#i32⟩ x y r 0#u64 ⦃ s => cls τ k s.val = ∑ i ∈ range 4, t k i ⦄ := by
      unfold ext.clmul_loop0_loop0
      refine up_loop _ (fun j (s : U64) => cls τ k s.val = ∑ i ∈ range j, t k i) _ _ 4 rfl _ (by simp [cls_zero]) ?_ ?_
      · intro j i it it' s hj hi e g
        obtain ⟨m, e1, h1⟩ := shl_holes i j hi hj
        simp only [ext.clmul_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, e1]
        step as ⟨i4, h4⟩
        step as ⟨i5, h5⟩
        step as ⟨i6, h6⟩
        obtain ⟨m', e2, h2⟩ := shl_holes i6 ((k + 4 - j) % 4) (by rw [h6, Int.tmod_eq_emod_of_nonneg (by omega)]; omega) (by omega)
        simp only [e2, bind_tc_ok, spec_ok]
        refine ⟨_, rfl, ?_⟩
        have a := wide_part x m hj h1.short
        have b := wide_part y m' (show (k + 4 - j) % 4 < 4 by omega) h2.short
        rw [UScalar.val_xor, cls_xor, g, Finset.sum_range_succ, wmul _ _ (a ▸ part_lt _ _ hj) (b ▸ part_lt _ _ (by omega)), a, b]
      · intro it it' s e g
        simp only [ext.clmul_loop0_loop0.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, g⟩
    obtain ⟨m, e1, h1⟩ := shl_holes r k hr hk
    simp only [ext.clmul_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, e1]
    step with inner as ⟨s, hs⟩
    have bit (p) (hp : (s.val &&& m.val).testBit p = true) : p % 4 = k := by
      rw [Nat.testBit_and, Bool.and_eq_true] at hp
      by_cases c : p < 64
      · simpa [h1 p c] using hp.2
      · have ml : m.val < 2 ^ 64 := U64.lt_succ_max _
        rw [Nat.testBit_lt_two_pow (ml.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : 64 ≤ p)))] at hp; simp at hp
    refine ⟨_, rfl, ?_, fun p hp => ?_⟩
    · rw [UScalar.val_or, UScalar.val_and, or_eq_xor fun p ⟨a, b⟩ => by have := g2 p a; have := bit p b; omega, poly_xor, g1, poly_holes τ _ hk h1, hs,
        Finset.sum_range_succ _ k]
    · rw [UScalar.val_or, UScalar.val_and, Nat.testBit_or, Bool.or_eq_true] at hp
      rcases hp with a | a
      · have := g2 p a; omega
      · have := bit p a; omega
  · intro it it' o e g
    simp only [ext.clmul_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g.1.trans (planes_mul τ _ _)⟩

def leafN (l : ℕ) : ℕ := [15, 240, 255][l / 9]! &&& [51, 204, 255][l / 3 % 3]! &&& [85, 170, 255][l % 3]!
theorem leaf_spec (l : Usize) (h : l.val < 27) : ext.leaf l ⦃ r => r.val = leafN l.val ⦄ := by
  unfold ext.leaf
  step as ⟨i, hi⟩
  rw [getA _ _ (show i.val < (3#usize).val by simp; omega), bind_tc_ok]
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  rw [getA _ _ (show i3.val < (3#usize).val by simp; omega), bind_tc_ok]
  simp only [lift, bind_tc_ok]
  step as ⟨i6, h6⟩
  rw [getA _ _ (show i6.val < (3#usize).val by simp; omega), bind_tc_ok, spec_ok, UScalar.val_and, UScalar.val_and, hi, h3, h2, h6, leafN]
  generalize l.val = n at h
  interval_cases n <;> rfl
theorem leaf_sum (x : ℕ → τ.E) : ∀ l < 27, ∑ c ∈ range 8, ((leafN l).testBit c).toNat * x c = leafOf τ x l := by
  intro l hl
  interval_cases l <;> simp [Finset.sum_range_succ, leafOf, half, leafN, Nat.testBit] <;> ring
theorem ext_expand_spec (x : ext.Ext) :
    ext.expand x ⦃ r => ∀ l < 27, plane τ (r.val[l]!).val = leafOf τ (fun c => plane τ (x.val[c]!).val) l ⦄ := by
  unfold ext.expand ext.expand_loop0
  have L : ext.LEAVES.val = 27 := by simp [ext.LEAVES]
  refine index_loop _ (fun j (q : ext.Ext × Std.Array U32 27#usize) => q.1 = x ∧ ∀ l < 27, plane τ (q.2.val[l]!).val =
    if l < j then leafOf τ (fun c => plane τ (x.val[c]!).val) l else 0) _ _ _ _ (by simp)
    ⟨rfl, fun l hl => by rw [Sq.rep_get _ _ hl]; simp [plane_nought]⟩ ?_ ?_
  · rintro l it it' ⟨x, q⟩ hl e ⟨rfl, g⟩
    rw [L] at hl
    have hl' : l.val < (27#usize).val := hl
    have inner : ext.expand_loop0_loop0 ⟨0#usize, 8#usize⟩ x q l ⦃ y u => y = x ∧ ∀ d, plane τ (u.val[d]!).val = plane τ (q.val[d]!).val +
        if d = l.val then ∑ c ∈ range 8, ((leafN l.val).testBit c).toNat * plane τ (x.val[c]!).val else 0 ⦄ := by
      unfold ext.expand_loop0_loop0
      refine index_loop _ (fun j (u : ext.Ext × Std.Array U32 27#usize) => u.1 = x ∧ ∀ d, plane τ (u.2.val[d]!).val = plane τ (q.val[d]!).val +
        if d = l.val then ∑ c ∈ range j, ((leafN l.val).testBit c).toNat * plane τ (x.val[c]!).val else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
      · rintro c it it' ⟨_, u⟩ hc' e ⟨rfl, g⟩
        have hc : c.val < 8 := hc'
        dsimp only at g
        simp only [ext.expand_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
        step with leaf_spec l hl as ⟨i, hi⟩
        step as ⟨s, hs, _⟩
        have b := and_one_shift s 1#u8 rfl (leafN l.val) c.val (by rw [hs, hi])
        split_ifs with t
        · simp only [getA _ _ hc', getA u l hl', updA u l _ hl', bind_tc_ok, spec_ok]
          refine ⟨_, rfl, rfl, fun d => ?_⟩
          dsimp only
          rw [Sq.set_get _ _ _ _ hl', Finset.sum_range_succ, ← b, t]
          split_ifs with v
          · rw [UScalar.val_xor, plane_xor, g, if_pos rfl, v]; simp [add_assoc]
          · rw [g, if_neg v]
        · have : ((leafN l.val).testBit c.val).toNat = 0 := by
            have := Bool.toNat_le ((leafN l.val).testBit c.val)
            have : (s &&& 1#u8).val ≠ 1 := fun h => t (UScalar.eq_of_val_eq h)
            omega
          exact (spec_ok _).2 ⟨_, rfl, rfl, fun d => by rw [Finset.sum_range_succ, this]; simpa using g d⟩
      · rintro it it' ⟨_, u⟩ e ⟨rfl, g⟩
        simp only [ext.expand_loop0_loop0.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, rfl, g⟩
    simp only [ext.expand_loop0.body, e, bind_tc_ok]
    step with inner as ⟨y, u, h1, h2⟩
    refine ⟨_, rfl, h1, fun d hd => ?_⟩
    dsimp only at g ⊢
    rw [h2, g d hd]
    by_cases v : d = l.val
    · rw [if_pos v, if_neg (by omega), if_pos (by omega), zero_add, leaf_sum τ _ _ hl, v]
    · rw [if_neg v, add_zero]; simp only [show d < l.val + 1 ↔ d < l.val by omega]
  · rintro it it' ⟨_, q⟩ e ⟨rfl, g⟩
    simp only [ext.expand_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun l hl => (g l hl).trans (if_pos (L ▸ hl))⟩
theorem times_spec (x y : ext.Ext) : ext.Ext.times x y ⦃ r => extVal τ r = extVal τ x * extVal τ y ⦄ := by
  have L : ext.LEAVES.val = 27 := by simp [ext.LEAVES]
  unfold ext.Ext.times
  step with ext_expand_spec τ x as ⟨a, ha⟩
  step with ext_expand_spec τ y as ⟨b, hb⟩
  have l (p) : ext.Ext.times_loop ⟨0#usize, ext.LEAVES⟩ a b p ⦃ r => ∀ l < 27, poly τ (at2 r.val l 0) = plane τ (a.val[l]!).val * plane τ (b.val[l]!).val ⦄ := by
    unfold ext.Ext.times_loop
    refine index_loop _ (fun j (q : Std.Array (Std.Array U64 1#usize) 27#usize) => ∀ l < j,
      poly τ (at2 q.val l 0) = plane τ (a.val[l]!).val * plane τ (b.val[l]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro l it it' q hl e g
      rw [L] at hl
      have hl' : l.val < (27#usize).val := hl
      simp only [ext.Ext.times_loop.body, e, bind_tc_ok, uncurry_apply_pair, getA a l hl', getA b l hl']
      step with clmul_spec τ as ⟨c, hc⟩
      simp (disch := decide) only [mutA q l hl', updA, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, fun d hd => ?_⟩
      rw [Array.set_val_eq, at2_set _ _ (by have : q.val.length = 27 := q.property; omega) _ (by decide)]
      split_ifs with s
      · rw [hc, s.1]
      · exact g d (by simp at s; omega)
    · intro it it' q e g
      simp only [ext.Ext.times_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun l hl => g l (L.symm ▸ hl)⟩
  step with l as ⟨p, hp⟩
  step with gather_spec τ p as ⟨u, hu⟩
  refine spec_mono (of_planes_spec τ u) fun r hr => ?_
  rw [hr, hu 0 (by decide), leavesAt, leafSum_congr τ fun l hl => by rw [hp l hl, ha l hl, hb l hl], leafSum_mul]; rfl
theorem ext_inj {x y : ext.Ext} (h : extVal τ x = extVal τ y) : x = y := by
  have := planes_inj τ (fun _ _ => U32.lt_succ_max _) (fun _ _ => U32.lt_succ_max _) h
  refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (by rw [len8, len8]) fun i h1 h2 => UScalar.eq_of_val_eq ?_)
  have e := this i (by rwa [len8] at h1)
  rwa [getElem!_pos x.val _ h1, getElem!_pos y.val _ h2] at e
theorem ext_eq_spec (a b : ext.Ext) : ext.Ext.Insts.CoreCmpPartialEqExt.eq a b ⦃ r => (r = true ↔ extVal τ a = extVal τ b) ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 (Array.to_slice a) (Array.to_slice b)
    fun x y => by simp)
  have : Array.to_slice a = Array.to_slice b ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : ext.Ext.Insts.CoreCmpPartialEqExt.eq a b = ok r := by
    rw [← e]; simp [ext.Ext.Insts.CoreCmpPartialEqExt.eq, core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [e', spec_ok, h, this]
  exact ⟨fun h => h ▸ rfl, ext_inj τ⟩
theorem is_node_spec (x : ext.Ext) : ext.Ext.is_node x ⦃ r => (r = true ↔ Engine.IsNode τ.byte (extVal τ x)) ⦄ := by
  unfold ext.Ext.is_node ext.Ext.is_node_loop
  refine span_loop steps8 _ (fun j (f : Bool) => (f = true ↔ ∃ m < j, τ.byte m = extVal τ x)) _ _ _ _ (by simp) ?_ ?_
  · intro i it it' f _ hi e g
    simp only [ext.Ext.is_node_loop.body, e, bind_tc_ok]
    step with ext_small_spec τ i as ⟨s, hs⟩
    step with ext_eq_spec τ x s as ⟨b, hb⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [Bool.or_eq_true, g, hb, hs]
    exact ⟨fun h => h.elim (fun ⟨m, h1, h2⟩ => ⟨m, by omega, h2⟩) fun h => ⟨_, by omega, h.symm⟩,
      fun ⟨m, h1, h2⟩ => if c : m = i.val then .inr (c ▸ h2.symm) else .inl ⟨m, by omega, h2⟩⟩
  · intro it it' f e g
    simp only [ext.Ext.is_node_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g⟩
theorem basis_spec (n : Usize) (h : n.val ≤ 15) (x : ext.Ext) :
    ext.basis n x ⦃ r => r.val.map (extVal τ) = (List.range n.val).map fun m => Engine.lag τ.byte n.val m (extVal τ x) ⦄ := by
  have neg (a b : τ.E) : a - b = a + b := by linear_combination -b * two_eq τ
  unfold ext.basis ext.basis_loop0
  refine index_loop _ (fun j (o : alloc.vec.Vec ext.Ext) => o.val.map (extVal τ) = (List.range j).map fun m => Engine.lag τ.byte n.val m (extVal τ x))
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' o hi e g
    have ol : o.val.length = i.val := by simpa using congrArg List.length g
    have inner (w) (hw : extVal τ w = 1) : ext.basis_loop0_loop0 ⟨0#usize, n⟩ x i w ⦃ r => extVal τ r = Engine.lag τ.byte n.val i.val (extVal τ x) ⦄ := by
      unfold ext.basis_loop0_loop0
      refine index_loop _ (fun j (u : ext.Ext) => extVal τ u = Engine.lag τ.byte j i.val (extVal τ x)) _ _ _ _ (by simp) (by simp [hw, Engine.lag]) ?_ ?_
      · intro m it it' u hm e g
        simp only [ext.basis_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
        split_ifs with c
        · have ne : m.val ≠ i.val := fun h => by simp [UScalar.eq_of_val_eq h] at c
          step with ext_small_spec τ as ⟨e0, h0⟩
          step with ext_plus_spec τ as ⟨e1, h1⟩
          step with times_spec τ as ⟨e2, h2⟩
          step with inverse_spec τ as ⟨v, h3⟩
          step with scale_spec τ as ⟨e3, h4⟩
          have xl : i.val ^^^ m.val < 2 ^ 4 := Nat.xor_lt_two_pow (by omega) (by omega)
          refine ⟨_, rfl, ?_⟩
          rw [h4, h3, h2, h1, h0, g, UScalar.cast_val_eq, UScalar.cast_val_eq, UScalar.val_xor, Nat.mod_eq_of_lt (xl.trans (by norm_num)),
            Nat.mod_eq_of_lt (show m.val < 2 ^ UScalarTy.U8.numBits by simp; omega), byte_xor, Engine.lag, Engine.lag, Finset.range_add_one,
            Finset.erase_insert_of_ne ne, Finset.prod_insert (by simp), neg, neg, div_eq_mul_inv]
          ring
        · have eq : m.val = i.val := by simpa using c
          exact (spec_ok _).2 ⟨_, rfl, by rw [g, Engine.lag, Engine.lag, Finset.range_add_one, eq, Finset.erase_insert_eq_erase]⟩
      · intro it it' u e g
        simp only [ext.basis_loop0_loop0.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, g⟩
    simp only [ext.basis_loop0.body, e, bind_tc_ok]
    step with ext_small_spec τ as ⟨w, hw⟩
    step with inner w (hw.trans (byte_one τ)) as ⟨u, hu⟩
    step as ⟨o1, h1⟩
    exact ⟨_, rfl, by rw [h1, List.map_append, g, List.range_succ, List.map_append]; simp [hu]⟩
  · intro it it' o e g
    simp only [ext.basis_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g⟩

end Refine.Pingo.Eng
