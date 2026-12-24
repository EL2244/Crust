import Refine.SeedEngine.Proof.Clmul
import Refine.SeedEngine.Proof.Fields
import Refine.SeedEngine.Proof.K.Signed
/-! # Single elements of K -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine

theorem four (a : Array U64 4#usize) : ∃ x y z w, a.val = [x, y, z, w] := by
  have h : a.val.length = 4 := by simp
  match a.val, h with
  | [x, y, z, w], _ => exact ⟨x, y, z, w, rfl⟩
theorem wide_four (a : Array U64 4#usize) : wide a.val < 2 ^ 256 := by simpa using wide_lt a.val
/-- In a field in which y^(n + 2) = y, the power y^n is the inverse of y, and 0 for 0. -/
theorem inverse_eq_pow {R : Type} [CommRing R] (hf : IsField R) {y : R} {n : ℕ} (hn : n ≠ 0) (h : y ^ (n + 2) = y) :
    Ring.inverse y = y ^ n := by
  let _ := hf.toField
  rcases eq_or_ne y 0 with rfl | hy
  · rw [Ring.inverse_zero, zero_pow hn]
  · rw [Ring.inverse_eq_inv']
    refine (eq_inv_of_mul_eq_one_left (mul_right_cancel₀ hy ?_)).symm
    rw [one_mul, ← pow_succ, ← pow_succ, h]
theorem unit_K {y : K} : IsUnit y ↔ y ≠ 0 := by
  let _ := isField_K.toField
  exact isUnit_iff_ne_zero
theorem shr_and_one {a k : ℕ} : (a >>> k &&& 1 = 1) ↔ a.testBit k := by
  rw [Nat.testBit, Nat.and_comm]; simp only [Nat.one_and_eq_mod_two, bne_iff_ne]; omega
theorem div_two_pow (a k : ℕ) : a / 2 ^ k = a / 2 ^ (k + 1) * 2 + (a.testBit k).toNat := by
  rw [Nat.toNat_testBit, pow_succ, ← Nat.div_div_eq_div_mul]; omega

@[simp] theorem elK_zero : elK k.K.ZERO = 0 := by simp [elK, k.K.ZERO, wide, nats, Nat.ofDigits]
@[simp] theorem elK_one : elK k.K.ONE = 1 := by simp [elK, k.K.ONE, wide, nats, Nat.ofDigits]
@[simp] theorem elK_gen : elK k.K.GENERATOR = gen := by
  have : wide k.K.GENERATOR.val = 1 * 2 ^ 1 := by simp [k.K.GENERATOR, wide, nats, Nat.ofDigits]
  rw [elK, this, digits_shift]; simp
@[step] theorem plusK_spec (a b : k.K) : k.K.plus a b ⦃ r => elK r = elK a + elK b ⦄ := by
  unfold k.K.plus
  step*
  obtain ⟨_, _, _, _, ha⟩ := four a
  obtain ⟨_, _, _, _, hb⟩ := four b
  rw [elK, elK, elK, ← digits_xor, ← wide_xor (by simp)]
  congr 2
  simp only [ha, hb] at *
  simp [*, UScalar.eq_equiv]
@[step] theorem timesK_spec (a b : k.K) : k.K.times a b ⦃ r => elK r = elK a * elK b ⦄ := by
  unfold k.K.times
  step*
@[step] theorem squareK_spec (a : k.K) : k.K.square a ⦃ r => elK r = elK a ^ 2 ⦄ := by
  unfold k.K.square
  step*
@[step] theorem powerK_spec (a : k.K) (e : Array U64 4#usize) : k.K.power a e ⦃ r => elK r = elK a ^ wide e.val ⦄ := by
  unfold k.K.power k.K.power_loop
  refine index_loop _ (fun i out => elK out = elK a ^ (wide e.val / 2 ^ (256 - i))) _ _ _ _ (by simp) ?_ ?_ ?_
  · show _ = elK a ^ (_ / 2 ^ 256)
    rw [Nat.div_eq_of_lt (wide_four e), pow_zero, elK_one]
  · intro i it it' out hi h hI
    have hi : i.val < 256 := hi
    simp only [k.K.power_loop.body, h, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    have hb : i7 = 1#u64 ↔ (wide e.val).testBit (256 - (i.val + 1)) := by
      rw [UScalar.eq_equiv, h7, UScalar.val_and, h6, show (1#u64 : U64).val = 1 from rfl, shr_and_one]
      show _ ↔ bit _ _ = true
      rw [bit_eq, h3, show (256 - (i.val + 1)) / 64 = i2.val by omega, show (256 - (i.val + 1)) % 64 = i5.val by omega,
        getElem!_pos]
    have hd := div_two_pow (wide e.val) (256 - (i.val + 1))
    rw [show 256 - (i.val + 1) + 1 = 256 - i.val by omega] at hd
    split
    · step as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [hy, hx, hI, hd, hb.1 ‹_›, ← pow_mul, ← pow_succ]; rfl⟩
    · have : (wide e.val).testBit (256 - (i.val + 1)) = false := by simpa [hb] using ‹¬ i7 = 1#u64›
      exact (spec_ok _).2 ⟨_, rfl, by rw [hx, hI, hd, this, ← pow_mul]; rfl⟩
  · intro it it' out h hI
    simp only [k.K.power_loop.body, h, bind_tc_ok]
    simpa using hI
theorem squaresK_spec (a : k.K) (n : Usize) : k.K.squares a n ⦃ r => elK r = elK a ^ 2 ^ n.val ⦄ := by
  unfold k.K.squares k.K.squares_loop
  refine index_loop _ (fun i out => elK out = elK a ^ 2 ^ i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' out hi h hI
    simp only [k.K.squares_loop.body, h, bind_tc_ok]
    step as ⟨x, hx⟩
    exact ⟨_, rfl, by rw [hx, hI, ← pow_mul, pow_succ 2]⟩
  · intro it it' out h hI
    simp only [k.K.squares_loop.body, h, bind_tc_ok]
    simpa using hI
@[step] theorem inverseK_spec (a : k.K) : k.K.inverse a ⦃ r => elK r = Ring.inverse (elK a) ⦄ := by
  unfold k.K.inverse k.K.inverse_loop
  refine spec_bind (signed_loop _ 7 (fun i (s : k.K × Usize) => s.2.val + 1 = 2 ^ (i + 1) ∧ elK s.1 = elK a ^ (2 ^ s.2.val - 1))
    (fun r => elK r = elK a ^ (2 ^ 255 - 1)) _ _ _ rfl rfl (by simp) ?_ ?_) ?_
  · rintro i _ it it' ⟨out, n⟩ - hi h ⟨h1, h2⟩
    dsimp only at h1 h2
    have : 2 ^ (i + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [k.K.inverse_loop.body, h, bind_tc_ok]
    step with squaresK_spec as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    refine ⟨_, rfl, by dsimp only; omega, ?_⟩
    dsimp only
    rw [hw, hz, hy, hx, h2, ← pow_mul, ← pow_add, ← pow_mul, ← pow_succ, hv, hu, pow_succ 2, mul_comm 2, pow_mul]
    obtain ⟨p, hp⟩ : ∃ p, 2 ^ n.val = p + 1 := ⟨2 ^ n.val - 1, by have := Nat.two_pow_pos n.val; omega⟩
    rw [hp]
    congr 1
    refine (Nat.sub_eq_of_eq_add ?_).symm
    simp only [Nat.add_sub_cancel]; ring
  · rintro it it' ⟨out, n⟩ h ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [k.K.inverse_loop.body, h, bind_tc_ok]
    rw [show n.val = 255 by omega] at h2
    simpa using h2
  · intro r hr
    step as ⟨x, hx⟩
    rw [hx, hr, ← pow_mul, inverse_eq_pow isField_K (n := (2 ^ 255 - 1) * 2) (by norm_num)
      (by rw [show (2 ^ 255 - 1) * 2 + 2 = 2 ^ 256 by norm_num]; exact pow_card_K _)]
@[step] theorem nodeK_spec (i : Usize) : k.K.node i ⦃ r => elK r = nodeK i.val ⦄ := by
  unfold k.K.node
  step as ⟨x, hx⟩
  simp [elK, nodeK, wide, nats, Nat.ofDigits, hx]
theorem meets_K (a : k.K) : Meets nodeK (elK a) ↔ wide a.val < 15 := by
  simp only [Meets, unit_K, not_not, sub_eq_zero]
  refine ⟨fun ⟨m, hm, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  rwa [digits_gen_inj (wide_four a) (by omega) e]
@[step] theorem is_nodeK_spec (a : k.K) : k.K.is_node a ⦃ r => (r = true ↔ Meets nodeK (elK a)) ⦄ := by
  unfold k.K.is_node
  obtain ⟨x, y, z, w, ha⟩ := four a
  rw [meets_K, ha]
  simp only [wide_cons, wide_nil]
  step*
  simp only [ha, List.getElem_cons_succ, List.getElem_cons_zero] at *
  have : i.val < 15 := by scalar_tac
  simp only [decide_eq_true_eq, UScalar.eq_equiv, UScalar.val_or, *, show (0#u64 : U64).val = 0 from rfl, Nat.or_eq_zero_iff] at *
  omega
@[step] theorem defaultWide_spec : k.Wide.Insts.CoreDefaultDefault.default ⦃ r => sumK r = 0 ⦄ := by
  have : k.Wide.Insts.CoreDefaultDefault.default = ok (Array.repeat 8#usize 0#u64) := by
    simp only [k.Wide.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, bind_tc_ok]; rfl
  simp [this, sumK, wide, nats, Nat.ofDigits]
@[step] theorem defaultK_spec : k.K.Insts.CoreDefaultDefault.default ⦃ r => r = k.K.ZERO ⦄ := by
  simp [k.K.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, core.default.DefaultU64.default, k.K.ZERO]
  rfl
@[step] theorem eqK_spec (a b : k.K) : k.K.Insts.CoreCmpPartialEqK.eq a b ⦃ r => (r = true ↔ elK a = elK b) ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 (Array.to_slice a)
    (Array.to_slice b) fun x y => by simp)
  have : Array.to_slice a = Array.to_slice b ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : k.K.Insts.CoreCmpPartialEqK.eq a b = ok r := by
    rw [← e]; simp [k.K.Insts.CoreCmpPartialEqK.eq, core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [e', spec_ok, h, this, elK_inj.eq_iff]

end Refine.SeedEngine.Proof
