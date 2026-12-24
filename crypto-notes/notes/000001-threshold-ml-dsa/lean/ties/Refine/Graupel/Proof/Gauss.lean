import Refine.Graupel.Proof.Gate
import Graupel.Proof.Literals.Table
/-! # The scan of the table, weighted draws and the centre -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result ControlFlow
/-- The Rust constant names the noise d. -/
def IsNoise (x : sampler.Noise) (d : Noise) : Prop :=
  x.bits.val = d.bits ∧ x.last.val = match d with
    | .wide => 587 * 2 ^ 43 | .narrow => 765 * 2 ^ 42 | .lock => 650 * 2 ^ 43 | .flood => 611 * 2 ^ 43
@[step] theorem dither_y_spec : sampler.DITHER_Y ⦃ x => IsNoise x .wide ⦄ := by
  unfold sampler.DITHER_Y IsNoise Noise.bits
  step*
@[step] theorem dither_y_prime_spec : sampler.DITHER_Y_PRIME ⦃ x => IsNoise x .narrow ⦄ := by
  unfold sampler.DITHER_Y_PRIME IsNoise Noise.bits
  step*
@[step] theorem lock_noise_spec : sampler.LOCK_NOISE ⦃ x => IsNoise x .lock ⦄ := by
  unfold sampler.LOCK_NOISE IsNoise Noise.bits
  step*
@[step] theorem flood_spec : sampler.FLOOD ⦃ x => IsNoise x .flood ⦄ := by
  unfold sampler.FLOOD IsNoise Noise.bits
  step*

namespace Sampler
open Literals.Table (table)
theorem table_val : nats sampler.table.TABLE.val = table := by
  unfold sampler.table.TABLE
  decide +kernel
theorem table_get (k : ℕ) (h : k < 155) : sampler.table.TABLE.val[k]!.val = table.getD k 0 := by
  have hl : sampler.table.TABLE.val.length = 155 := sampler.table.TABLE.property
  rw [← table_val, nats, List.getD_eq_getElem _ _ (by simpa [hl]), List.getElem_map, getElem!_pos _ _ (by omega)]
theorem xor_top (n : ℕ) (h : n < 2 ^ 64) : n ^^^ 2 ^ 63 = (2 ^ 63 + n) % 2 ^ 64 := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_mod_two_pow]
  rcases lt_trichotomy j 63 with hj | rfl | hj
  · rw [Nat.testBit_two_pow_add_gt hj, decide_eq_false (by omega), decide_eq_true (by omega)]; simp
  · rw [Nat.testBit_two_pow_add_eq]; simp
  · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) (by omega))), decide_eq_false (by omega),
      decide_eq_false (by omega)]; simp
/-- The low word with its top bit turned. -/
theorem flip_val (y : U128) : (UScalar.hcast .I64 y ^^^ core.num.I64.MIN).val = (y.val % 2 ^ 64 : ℕ) - 2 ^ 63 := by
  show (HXor.hXor (α := BitVec 64) (β := BitVec 64) (UScalar.hcast .I64 y).bv core.num.I64.MIN.bv).toInt = _
  have e1 : (UScalar.hcast .I64 y).bv.toNat = y.val % 2 ^ 64 := BitVec.toNat_setWidth _ _
  have e2 : core.num.I64.MIN.bv.toNat = 2 ^ 63 := by decide +kernel
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_xor, e1, e2, xor_top _ (Nat.mod_lt _ (by norm_num))]
  show Int.bmod _ (2 ^ 64) = _
  unfold Int.bmod
  push_cast
  split <;> omega
theorem hcast_small {ty : UScalarTy} (y : UScalar ty) (h : y.val < 2 ^ 63) : (UScalar.hcast .I64 y).val = y.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
theorem bmod64 (x : ℤ) (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63) : x.bmod (2 ^ 64) = x := Int.bmod_eq_of_le (by omega) (by omega)
theorem bmod128 (x : ℤ) (h0 : -2 ^ 127 ≤ x) (h1 : x < 2 ^ 127) : x.bmod (2 ^ 128) = x := Int.bmod_eq_of_le (by omega) (by omega)

theorem cast128 (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  rw [IScalar.cast_val_eq, show min IScalarTy.I128.numBits IScalarTy.I64.numBits = 64 from rfl]
  exact bmod64 _ (by scalar_tac) (by scalar_tac)
theorem cast64 (x : I128) (h0 : -2 ^ 63 ≤ x.val) (h1 : x.val < 2 ^ 63) : (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq, show min IScalarTy.I64.numBits IScalarTy.I128.numBits = 64 from rfl]
  exact bmod64 _ h0 h1
theorem repeat_get {α : Type} [Inhabited α] (N : Usize) (x : α) (k : ℕ) (h : k < N.val) : (Array.repeat N x).val[k]! = x := by
  simp [Array.repeat, h]
theorem high_spec : sampler.HIGH ⦃ a => ∀ k < 160, a.val[k]!.val = (table.getD k 0 / 2 ^ 64 : ℕ) ⦄ := by
  unfold sampler.HIGH sampler.HIGH_loop
  refine loop.spec_decr_nat (fun x : Std.Array I64 160#usize × Usize => 155 - x.2.val) (fun x => x.2.val ≤ 155 ∧
    ∀ k < 160, x.1.val[k]!.val = if k < x.2.val then (table.getD k 0 / 2 ^ 64 : ℕ) else 0) _ _ _ ?_ ?_
  · rintro ⟨a, k⟩ ⟨h1, h2⟩
    simp only at h1 h2
    unfold sampler.HIGH_loop.body
    step as ⟨s, hs⟩
    have hl : s.length = 155 := by rw [hs]; simp
    split
    · step as ⟨t, ht⟩
      have et : t.val = table.getD k.val 0 := by rw [← table_get _ (by scalar_tac), ht]; simp_lists
      step as ⟨u, hu, _⟩
      step as ⟨v, hv⟩
      have := Literals.Table.getD_lt k.val
      have ev : v.val = (table.getD k.val 0 / 2 ^ 64 : ℕ) := by
        rw [hv, hcast_small _ (by rw [hu, Nat.shiftRight_eq_div_pow]; omega), hu, Nat.shiftRight_eq_div_pow, et]
      step as ⟨a', ha'⟩
      step as ⟨k', hk'⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rcases eq_or_ne j k.val with rfl | hne
      · rw [if_pos (by omega), ← ev, ha']; simp_lists
      · have : a'.val[j]! = a.val[j]! := by rw [ha']; simp_lists
        rw [this, h2 j hj]; split <;> split <;> first | rfl | omega
    · simp only [spec_ok]
      intro j hj
      rw [h2 j hj]
      split
      · rfl
      · rw [Literals.Table.getD_past j (by scalar_tac)]; rfl
  · refine ⟨by simp, fun k hk => ?_⟩
    show (Array.repeat 160#usize 0#i64).val[k]!.val = _
    rw [repeat_get _ _ _ hk, if_neg (by simp)]; rfl
theorem low_spec : sampler.LOW ⦃ a => ∀ k < 160, a.val[k]!.val = (table.getD k 0 % 2 ^ 64 : ℕ) - 2 ^ 63 ⦄ := by
  unfold sampler.LOW sampler.LOW_loop
  refine loop.spec_decr_nat (fun x : Std.Array I64 160#usize × Usize => 155 - x.2.val) (fun x => x.2.val ≤ 155 ∧
    ∀ k < 160, x.1.val[k]!.val = if k < x.2.val then ((table.getD k 0 % 2 ^ 64 : ℕ) : ℤ) - 2 ^ 63 else -2 ^ 63) _ _ _ ?_ ?_
  · rintro ⟨a, k⟩ ⟨h1, h2⟩
    simp only at h1 h2
    unfold sampler.LOW_loop.body
    step as ⟨s, hs⟩
    have hl : s.length = 155 := by rw [hs]; simp
    split
    · step as ⟨t, ht⟩
      have et : t.val = table.getD k.val 0 := by rw [← table_get _ (by scalar_tac), ht]; simp_lists
      step as ⟨u, hu⟩
      step as ⟨v, hv, _⟩
      rw [hu, flip_val, et] at hv
      step as ⟨a', ha'⟩
      step as ⟨k', hk'⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      rcases eq_or_ne j k.val with rfl | hne
      · rw [if_pos (by omega), ← hv, ha']; simp_lists
      · have : a'.val[j]! = a.val[j]! := by rw [ha']; simp_lists
        rw [this, h2 j hj]; split <;> split <;> first | rfl | omega
    · simp only [spec_ok]
      intro j hj
      rw [h2 j hj]
      split
      · rfl
      · rw [Literals.Table.getD_past j (by scalar_tac)]; rfl
  · refine ⟨by simp, fun k hk => ?_⟩
    have : core.num.I64.MIN.val = -2 ^ 63 := by decide +kernel
    show (Array.repeat 160#usize core.num.I64.MIN).val[k]!.val = _
    rw [repeat_get _ _ _ hk, if_neg (by simp), this]
/-- The scan counts the entries above u. -/
theorem gauss_loop_spec (high low : I64) (u : ℕ) (hu : u < 2 ^ 127) (hh : high.val = (u / 2 ^ 64 : ℕ))
    (hl : low.val = (u % 2 ^ 64 : ℕ) - 2 ^ 63) : sampler.gauss_loop ⟨0#usize, sampler.ENTRIES⟩ high low 0#i64 ⦃ r =>
      r.val = #{i ∈ range 160 | u < table.getD i 0} ⦄ := by
  unfold sampler.gauss_loop
  have he : sampler.ENTRIES.val = 160 := by simp [sampler.ENTRIES]
  refine index_loop _ (fun k (s : I64) => s.val = #{i ∈ range k | u < table.getD i 0}) _ _ _ _ (by scalar_tac) (by simp) ?_ ?_
  · rintro k it it' s hk en hs
    unfold sampler.gauss_loop.body
    simp only [en, bind_tc_ok]
    have hc : #{i ∈ range k.val | u < table.getD i 0} ≤ k.val := (card_filter_le _ _).trans (card_range _).le
    have ht := Literals.Table.getD_lt k.val
    step with high_spec as ⟨a, ha⟩
    step as ⟨i, hi⟩
    have ei : i.val = (table.getD k.val 0 / 2 ^ 64 : ℕ) := by rw [← ha _ (by omega), hi]; simp_lists
    step as ⟨i1, h1⟩
    step with low_spec as ⟨b, hb⟩
    step as ⟨i2, h2⟩
    have e2 : i2.val = (table.getD k.val 0 % 2 ^ 64 : ℕ) - 2 ^ 63 := by rw [← hb _ (by omega), h2]; simp_lists
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5, _⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [range_add_one, filter_insert]
    generalize table.getD k.val 0 = t at ht ei e2
    have e3 : i3.val = if u % 2 ^ 64 < t % 2 ^ 64 then 1 else 0 := by
      rw [h3]; split
      · rw [decide_eq_true (by scalar_tac)]; rfl
      · rw [decide_eq_false (by scalar_tac)]; rfl
    have e1 : i1.val = high.val - i.val := by rw [h1, core.num.I64.wrapping_sub_val_eq, bmod64] <;> omega
    have e4 : i4.val = i1.val - i3.val := by
      rw [h4, core.num.I64.wrapping_sub_val_eq, bmod64] <;> split at e3 <;> omega
    rw [Scalar.shr_sign i4 rfl] at h5
    have e5 : i5.val = if u < t then -1 else 0 := by
      rw [h5]; split at e3 <;> split <;> split <;> first | rfl | omega
    rw [hs', core.num.I64.wrapping_sub_val_eq, e5, hs]
    split
    · rw [card_insert_of_notMem (by simp), bmod64] <;> push_cast <;> omega
    · rw [bmod64] <;> omega
  · rintro it it' s en hs
    unfold sampler.gauss_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, he]⟩

theorem number_ofFn : ∀ {n : ℕ} (f : Fin n → Fin 256), number (List.ofFn f) = ∑ i, (f i).val * 256 ^ i.val
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.ofFn_succ, number_cons, number_ofFn, Fin.sum_univ_succ, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    exact congrArg _ (sum_congr rfl fun _ _ => by ring)
theorem number_fixed (x : Str 16#usize) : ∑ i, (fixed 16 x.val i).val * 256 ^ i.val = number (bytes x.val) := by
  rw [← ofFn_fixed 16 _ x.property, number_ofFn]
end Sampler
open Sampler
@[step] theorem gauss_spec (x : Str 16#usize) : sampler.gauss x ⦃ r => r.val = tableScan (fixed 16 x.val) ⦄ := by
  unfold sampler.gauss
  simp only [lift, bind_tc_ok]
  have hx := u128_from_le x
  generalize core.num.U128.from_le_bytes x = y at hx
  have hy : y.val < 2 ^ 128 := by scalar_tac
  step as ⟨i, hi, _⟩
  step as ⟨i1, h1, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hi h1
  have e3 : (y &&& 1#u128).val = y.val % 2 := by simp [Nat.and_one_is_mod]
  have e4 : (UScalar.hcast .I64 (y &&& 1#u128)).val = (y.val % 2 : ℕ) := by rw [hcast_small _ (by omega), e3]
  have : (UScalar.hcast .I64 (y &&& 1#u128)).val ≠ IScalar.min .I64 := by rw [e4]; scalar_tac
  step as ⟨sign, hs⟩
  have hloop := gauss_loop_spec (UScalar.hcast .I64 i) (UScalar.hcast .I64 i1 ^^^ core.num.I64.MIN) (y.val / 2) (by omega)
    (by rw [hcast_small _ (by omega), hi]; omega) (by rw [flip_val, h1])
  step with hloop as ⟨size, hsize⟩
  step as ⟨s1, hs1⟩
  have hc : #{i ∈ range 160 | y.val / 2 < Literals.Table.table.getD i 0} ≤ 160 := (card_filter_le _ _).trans (card_range _).le
  have es : sign.val = if y.val % 2 = 1 then -1 else 0 := by rw [hs, e4]; split <;> omega
  rw [core.num.I64.wrapping_sub_val_eq, hs1, Scalar.sign_xor es, es, tableScan, number_fixed, ← hx]
  rw [Literals.Table.size_eq _ 160 (by omega), ← hsize]
  split <;> rw [bmod64] <;> omega

namespace Sampler
theorem scan_le (v : Fin 16 → Fin 256) : |tableScan v| ≤ 155 := by
  have (u : ℕ) : #{k ∈ Icc 1 155 | u < tableEntry 13.2 155 16 k} ≤ 155 := (card_filter_le _ _).trans (by simp)
  have := this ((∑ i, (v i).val * 256 ^ i.val) / 2)
  unfold tableScan
  simp only
  rw [abs_le]
  split <;> constructor <;> omega
attribute [local irreducible] tableScan
/-- The weight of the last draw. -/
def lastOf : Noise → ℕ | .wide => 587 * 2 ^ 43 | .narrow => 765 * 2 ^ 42 | .lock => 650 * 2 ^ 43 | .flood => 611 * 2 ^ 43
theorem value_eq (d : Noise) (u : NoiseBytes) :
    d.value u = ∑ j : Fin 20, ((chainWeights 19 (lastOf d)).getD j 0 : ℕ) * tableScan (u j) := by cases d <;> rfl
theorem value_le (d : Noise) (u : NoiseBytes) : |d.value u| ≤ 2 ^ 60 := by
  rw [value_eq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => ?_).trans
    (?_ : ∑ j : Fin 20, (((chainWeights 19 (lastOf d)).getD j 0 : ℕ) : ℤ) * 155 ≤ _))
  · rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (scan_le _) (Nat.cast_nonneg _)
  · cases d <;> decide +kernel
/-- The bytes of one value of noise. -/
def Reads (x : List U8) (u : NoiseBytes) : Prop := 320 ≤ x.length ∧ ∀ j : Fin 20, fixed 16 ((x.drop (16 * j)).take 16) = u j
theorem weighted_spec (x : Slice U8) (last : I128) (u : NoiseBytes) (w : ℕ → ℕ) (hx : Reads x.val u)
    (hw : ∀ i < 20, (if i + 1 = 20 then last.val else sampler.WEIGHTS.val[i]!.val) = w i ∧ w i ≤ 2 ^ 53) :
    sampler.weighted x sampler.DRAWS last ⦃ r => r.val = ∑ j : Fin 20, w j * tableScan (u j) ⦄ := by
  unfold sampler.weighted sampler.weighted_loop
  have hd : sampler.DRAWS.val = 20 := by simp [sampler.DRAWS]
  have hl := hx.1
  refine index_loop _ (fun k (s : I128) => |s.val| ≤ k * 2 ^ 61 ∧
    s.val = ∑ j ∈ range k, w j * tableScan (u (.ofNat 20 j))) _ _ _ _ (by scalar_tac) (by simp) ?_ ?_
  · rintro k it it' s hk en ⟨hs1, hs2⟩
    unfold sampler.weighted_loop.body
    simp only [en, bind_tc_ok]
    obtain ⟨hw1, hw2⟩ := hw k.val (by omega)
    step as ⟨k1, hk1⟩
    have hweight : (if k1 = sampler.DRAWS then ok last else Array.index_usize sampler.WEIGHTS k) ⦃ (t : I128) => t.val = w k.val ⦄ := by
      split
      · rw [if_pos (by scalar_tac)] at hw1
        exact (spec_ok _).2 hw1
      · rw [if_neg (by scalar_tac)] at hw1
        step as ⟨t, ht⟩
        rw [← hw1, ht]; simp_lists
    step with hweight as ⟨t, ht⟩
    step as ⟨s0, back, hs0, hback⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨s1, hs1', hs1''⟩
    have : s0.length = s1.length := by rw [hs1'', Slice.length, hs0]; scalar_tac
    step as ⟨s2, hs2'⟩
    step with gauss_spec as ⟨g, hg⟩
    have e : fixed 16 (back s2).val = u (.ofNat 20 k.val) := by
      rw [hback, hs2', Array.from_slice_val _ _ (by scalar_tac), hs1', ← hx.2, List.slice, h4, h3, h2,
        Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), show 16 * (k.val + 1) - 16 * k.val = 16 by omega]
    rw [e] at hg
    have hb := abs_le.1 (scan_le (u (.ofNat 20 k.val)))
    step as ⟨g', hg'⟩
    have eg : g'.val = g.val := by rw [hg', cast128]
    step as ⟨p, hp⟩
    step as ⟨s', hs'⟩
    have hm : |(w k.val : ℤ) * g.val| ≤ 2 ^ 53 * 155 := by
      rw [abs_mul, Nat.abs_cast, hg]
      exact mul_le_mul (by exact_mod_cast hw2) (scan_le _) (abs_nonneg _) (by norm_num)
    rw [abs_le] at hm hs1
    have ep : p.val = w k.val * g.val := by rw [hp, core.num.I128.wrapping_mul_val_eq, ht, eg, bmod128] <;> omega
    have es : s'.val = s.val + p.val := by rw [hs', core.num.I128.wrapping_add_val_eq, bmod128] <;> omega
    refine ⟨_, rfl, ?_, by rw [sum_range_succ, es, ep, hs2, hg]⟩
    rw [abs_le, Nat.cast_succ]; omega
  · rintro it it' s en ⟨_, hs⟩
    unfold sampler.weighted_loop.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs, hd, ← Fin.sum_univ_eq_sum_range (fun j => (w j : ℤ) * tableScan (u (.ofNat 20 j))) 20]
    exact sum_congr rfl fun j _ => by rw [Fin.ofNat_val_eq_self]
theorem centre_spec (x : U128) (m : U64) (b : U32) (hb : b.val ≤ 55) (hm0 : 0 < m.val) (hm : m.val < 2 ^ 61) :
    sampler.centre x m b ⦃ y => 0 ≤ y.1.val ∧ y.1.val < m.val ∧ 0 ≤ y.2.val ∧ y.2.val ≤ 2 ^ b.val ∧
      y.1.val * 2 ^ b.val + y.2.val = centre b.val m.val x.val ⦄ := by
  unfold sampler.centre
  step*
  have hx : x.val < 2 ^ 128 := by scalar_tac
  have s128 : UScalar.size .U128 = 2 ^ 128 := by simp [U128.size, U128.numBits]
  have s64 : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have e : i.val = m.val := by rw [i_post]; scalar_tac
  have e4 : i4.val = m.val := by rw [i4_post]; scalar_tac
  have e2 : i2.val = x.val % 2 ^ 64 := by rw [i2_post, i1_post, UScalar.cast_val_eq, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
  have b1 : m.val * (x.val % 2 ^ 64) ≤ m.val * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
  have b2 : m.val * (x.val / 2 ^ 64) ≤ m.val * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
  have e3 : low.val = m.val * (x.val % 2 ^ 64) / 2 ^ 64 := by
    rw [low_post, i3_post, core.num.U128.wrapping_mul_val_eq, e, e2, s128, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have e6 : i6.val = m.val * (x.val / 2 ^ 64) := by
    rw [i6_post, core.num.U128.wrapping_mul_val_eq, e4, i5_post, Nat.shiftRight_eq_div_pow, s128, Nat.mod_eq_of_lt (by omega)]
  have ep : product.val = m.val * (x.val / 2 ^ 64) + m.val * (x.val % 2 ^ 64) / 2 ^ 64 := by
    rw [product_post, core.num.U128.wrapping_add_val_eq, e6, e3, s128, Nat.mod_eq_of_lt (by omega)]
  have bp : product.val < m.val * 2 ^ 64 := by omega
  have e8 : i8.val = (product.val / 2 ^ 64 : ℕ) := by
    rw [i8_post, hcast_small _ (by rw [i7_post, Nat.shiftRight_eq_div_pow]; omega), i7_post, Nat.shiftRight_eq_div_pow]
  have e11 : i11.val = product.val % 2 ^ 64 / 2 ^ (63 - b.val) := by
    rw [i11_post, i9_post, UScalar.cast_val_eq, i10_post, Nat.shiftRight_eq_div_pow]; rfl
  have hp : 2 ^ 64 = 2 ^ (63 - b.val) * (2 * 2 ^ b.val) := by rw [← pow_succ', ← pow_add]; congr 1; omega
  have b11 : i11.val < 2 * 2 ^ b.val := by
    rw [e11]; exact Nat.div_lt_of_lt_mul (hp ▸ Nat.mod_lt _ (by positivity))
  have hp2 : 2 ^ b.val ≤ 2 ^ 55 := Nat.pow_le_pow_right (by omega) hb
  have e13 : i13.val = (i11.val + 1) / 2 := by
    rw [i13_post, i12_post, core.num.U64.wrapping_add_val_eq, s64, Nat.mod_eq_of_lt (by scalar_tac), Nat.shiftRight_eq_div_pow]; rfl
  have e14 : i14.val = i13.val := by rw [i14_post, hcast_small _ (by omega)]
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · rw [e14]; exact_mod_cast (by omega : i13.val ≤ 2 ^ b.val)
  · rw [centre, ← ep, e8, e14, e13, e11]; push_cast; rfl
theorem and_mask (m : ℕ) (h : m < 2 ^ 64) (h4 : m % 4 ≤ 1) : m &&& (2 ^ 64 - 3) = m := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and]
  rcases lt_or_ge j 64 with hj | hj
  · rcases eq_or_ne j 1 with rfl | h1
    · have : m.testBit 1 = false := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
      simp [this]
    · rw [(by decide +kernel : ∀ j < 64, j ≠ 1 → Nat.testBit (2 ^ 64 - 3) j = true) j hj h1, Bool.and_true]
  · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) hj)), Bool.false_and]
theorem raised_spec (y m : U64) (z : ℤ) (hy : (y.val : ℤ) = z % 2 ^ 64) (h0 : -2 ^ 62 ≤ z) (h1 : z < 2 ^ 62) (hm : Fit m.val) :
    sampler.raised y m ⦃ r => (r.val : ℤ) = (if z < 0 then z + m.val else z) % 2 ^ 64 ⦄ := by
  unfold sampler.raised arith.if_negative
  obtain ⟨_, hm1, hm2⟩ := hm
  have s64 : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  simp only [bind_assoc, lift, bind_tc_ok]
  step as ⟨i, hi, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hi
  rw [core.num.U64.wrapping_add_val_eq, UScalar.val_and, core.num.U64.wrapping_sub_val_eq, s64]
  split
  · rw [show ((0#u64).val + (2 ^ 64 - i.val)) % 2 ^ 64 = 2 ^ 64 - 3 by scalar_tac, and_mask _ (by omega) hm2]
    omega
  · rw [show ((0#u64).val + (2 ^ 64 - i.val)) % 2 ^ 64 = 0 by scalar_tac, Nat.and_zero]
    omega

theorem floor_div (a n : ℤ) (h : 0 < n) : ⌊(a : ℝ) / n⌋ = a / n := by
  have h' : (0 : ℝ) < n := by exact_mod_cast h
  rw [Int.floor_eq_iff, le_div_iff₀ h', div_lt_iff₀ h']
  exact ⟨by exact_mod_cast Int.ediv_mul_le a h.ne', by exact_mod_cast Int.lt_ediv_add_one_mul_self a h⟩
theorem roundGrid_eq (k : ℕ) (C d : ℤ) : roundGrid (k + 1) C d = (C + d + 2 ^ k) / 2 ^ (k + 1) := by
  have h : (0 : ℤ) < 2 ^ (k + 1) := by positivity
  have e1 := floor_div C _ h
  have e2 := floor_div (C % 2 ^ (k + 1) + d + 2 ^ k) _ h
  push_cast at e1 e2
  rw [roundGrid, e1, show (2 : ℝ) ^ (k + 1) / 2 = 2 ^ k by ring, e2, add_comm, ← Int.add_mul_ediv_left _ _ h.ne']
  congr 1
  have := Int.emod_add_mul_ediv C (2 ^ (k + 1))
  omega
theorem rounds_fit {d : Noise} {m : ℕ} (h : Rounds d m) : Fit m ∧ m < 2 ^ 61 ∧ 2 ^ 61 ≤ m * 2 ^ d.bits ∧ 43 ≤ d.bits ∧ d.bits ≤ 55 := by
  unfold Fit
  cases d
  · rw [show m = q from h]; decide +kernel
  · rw [show m = q from h]; decide +kernel
  · rw [show m = 2 ^ 11 from h]; decide +kernel
  · rcases h with h | h <;> rw [h] <;> decide +kernel
theorem weights_eq (d : Noise) : ∀ i < 20, (if i + 1 = 20 then (lastOf d : ℤ) else sampler.WEIGHTS.val[i]!.val) =
    ((chainWeights 19 (lastOf d)).getD i 0 : ℕ) ∧ (chainWeights 19 (lastOf d)).getD i 0 ≤ 2 ^ 53 := by
  unfold sampler.WEIGHTS
  cases d <;> decide +kernel
end Sampler
end Refine.Graupel
