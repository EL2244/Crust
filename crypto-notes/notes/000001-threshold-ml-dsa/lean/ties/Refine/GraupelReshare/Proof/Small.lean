import Refine.GraupelReshare.Proof.Values
/-! # The test that a value at 0 is small -/
noncomputable section
namespace Refine.GraupelReshare.Small
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset

theorem ok_of {α : Type} {x : α} {P : α → Prop} (h : P x) : (.ok x : Result α) ⦃ y => P y ⦄ := by simpa using h
theorem blinds_val : graupel_reshare.BLINDS.val = 40 := by unfold graupel_reshare.BLINDS; rfl
@[step] theorem cap_spec : graupel_reshare.CAP ⦃ x => x.val = 2 ^ 85 ⦄ := by
  unfold graupel_reshare.CAP; step*
theorem cast128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by scalar_tac
theorem cast64 (x : U128) (h : x.val < 2 ^ 28) : (UScalar.cast .U64 x).val = x.val := by scalar_tac

theorem inverse_mod_spec (x p : U64) (hp : p.val.Prime) (h3 : 2 < p.val) (h : p.val < 2 ^ 28) :
    graupel_reshare.inverse_mod x p ⦃ y => y.val < p.val ∧ (y.val : ZMod p.val) = (x.val : ZMod p.val)⁻¹ ⦄ := by
  have : Fact p.val.Prime := ⟨hp⟩
  unfold graupel_reshare.inverse_mod
  step as ⟨b, hb⟩
  step as ⟨e, he⟩
  unfold graupel_reshare.inverse_mod_loop
  refine loop.spec_decr_nat (fun s : U64 × U64 × U64 => s.2.2.val) (fun s => s.1.val < p.val ∧ s.2.1.val < p.val ∧
    (s.1.val : ZMod p.val) * (s.2.1.val : ZMod p.val) ^ s.2.2.val = (x.val : ZMod p.val) ^ (p.val - 2)) _ _ _ ?_
    ⟨by show 1 < p.val; omega, by rw [hb]; exact Nat.mod_lt _ (by omega), by simp [hb, he]⟩
  rintro ⟨r, b, e⟩ ⟨h1, h2, h4⟩
  dsimp only at h1 h2 h4 ⊢
  unfold graupel_reshare.inverse_mod_loop.body
  split
  · rename_i he
    have he' : 0 < e.val := by scalar_tac
    step as ⟨i, hi⟩
    have ei : i.val = e.val % 2 := by rw [hi, UScalar.val_and]; exact Nat.and_one_is_mod _
    have first : (if i = 1#u64 then (do
        let i1 ← lift (UScalar.cast .U128 r)
        let i2 ← lift (UScalar.cast .U128 b)
        let i3 ← i1 * i2
        let i4 ← lift (UScalar.cast .U128 p)
        let i5 ← i3 % i4
        .ok (UScalar.cast .U64 i5)) else .ok r : Result U64) ⦃ y =>
        y.val < p.val ∧ (y.val : ZMod p.val) = r.val * (b.val : ZMod p.val) ^ (e.val % 2) ⦄ := by
      split
      · rename_i e1
        have e1' : e.val % 2 = 1 := by rw [← ei, e1]; rfl
        have : r.val * b.val < 2 ^ 56 := by nlinarith
        simp only [lift, bind_tc_ok]
        step as ⟨i3, h3'⟩
        step as ⟨i5, h5⟩
        rw [cast128, cast128] at h3'
        rw [cast128, h3'] at h5
        have l5 : i5.val < p.val := h5 ▸ Nat.mod_lt _ (by omega)
        rw [cast64 _ (by omega), e1', h5]
        exact ⟨h5 ▸ l5, by simp⟩
      · rename_i e1
        have : e.val % 2 = 0 := by have : i.val ≠ 1 := fun h => e1 (UScalar.eq_of_val_eq h); omega
        exact ok_of ⟨h1, by simp [this]⟩
    step with first as ⟨r', l1, c1⟩
    have : b.val * b.val < 2 ^ 56 := by nlinarith
    simp only [lift, bind_tc_ok]
    step as ⟨i3, h3'⟩
    step as ⟨i5, h5⟩
    step as ⟨e', he1⟩
    rw [cast128] at h3'
    rw [cast128, h3'] at h5
    have l5 : i5.val < p.val := h5 ▸ Nat.mod_lt _ (by omega)
    have e2 : e'.val = e.val / 2 := by rw [he1, Nat.shiftRight_eq_div_pow]
    refine ⟨l1, by rw [cast64 _ (by omega)]; exact l5, ?_, by omega⟩
    rw [cast64 _ (by omega), h5, c1, e2, ← h4, ZMod.natCast_mod, Nat.cast_mul, ← pow_two, ← pow_mul, mul_assoc, ← pow_add]
    congr 2; omega
  · rename_i he
    have he' : e.val = 0 := by scalar_tac
    refine ok_of ⟨h1, ?_⟩
    rw [he', pow_zero, mul_one] at h4
    rw [h4]
    by_cases e : (x.val : ZMod p.val) = 0
    · rw [e, inv_zero, zero_pow (by omega)]
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, show p.val - 2 + 1 = p.val - 1 by omega, ZMod.pow_card_sub_one_eq_one e]

/-- The value moved up by 2 ^ 85 - 1. -/
def up (y : ZQ) : ℕ := (y + ((2 ^ 85 - 1 : ℕ) : ZQ)).val
theorem q_big : 2 ^ 87 < Q := by decide +kernel
theorem up_lt (y : ZQ) : up y < 2 ^ 86 - 1 ↔ |y.valMinAbs| < 2 ^ 85 := by
  have hq := q_big
  have c : ((2 ^ 85 - 1 : ℕ) : ZQ) = ((2 ^ 85 - 1 : ℤ) : ZQ) := by
    rw [← Int.cast_natCast]; congr 1
  constructor
  · intro h
    have : y.valMinAbs = (up y : ℤ) - (2 ^ 85 - 1) := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨by rw [Int.cast_sub, Int.cast_natCast, up, ZMod.natCast_zmod_val, ← c]; ring, ?_, ?_⟩ <;> omega
    rw [this, abs_lt]; omega
  · intro h
    rw [abs_lt] at h
    have e : (up y : ℤ) = (y.valMinAbs + (2 ^ 85 - 1)) % Q := by
      rw [← ZMod.val_intCast, up, c, Int.cast_add, ZMod.coe_valMinAbs]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega
theorem up_mod (y : ZQ) {i : ℕ} (hi : i < 6) : (y.val % prime i + 2 ^ 85 - 1) % prime i = up y % prime i := by
  have hq := q_big
  rw [up, ZMod.val_add, Nat.mod_mod_of_dvd _ (six_dvd hi), ZMod.val_natCast, Nat.mod_eq_of_lt (a := 2 ^ 85 - 1) (by omega),
    Nat.add_sub_assoc (by norm_num), Nat.mod_add_mod]

theorem lifted_spec (v : Slice U32) (place limb : Usize) (x : ℕ → ZQ) (hv : Limbs 40 v.val x) (hp : place.val < 40)
    (hl : limb.val < 6) : graupel_reshare.lifted v place limb ⦃ y => y.val = up (x place.val) % prime limb.val ⦄ := by
  have := usize_big; have hb := blinds_val; have h1 := hv.1
  obtain ⟨p1, p2, p3⟩ := Refine.Graupel.primes_val _ hl
  unfold graupel_reshare.lifted
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  simp only [lift, bind_tc_ok]
  step as ⟨c, hc⟩
  have e2 : i2.val = (x place.val).val % prime limb.val := by
    rw [← hv.2 _ hl _ hp, hi2, getElem!_pos _ _ (by omega)]; congr 2; rw [hi1, hi, hb]; ring
  have e3 : (UScalar.cast .U128 i2).val = i2.val := by scalar_tac
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  have e7 : i7.val = prime limb.val := by rw [← p1, h7, getElem!_pos]
  have e8 := cast128 i7
  step as ⟨y, hy⟩
  rw [hy, h6, h5, e3, e2, hc, e8, e7, up_mod _ hl]

/-- The product of the first k primes. -/
def pre (k : ℕ) : ℕ := ((List.range k).map prime).prod
theorem pre_facts : ∀ k < 4, pre k < 2 ^ 84 ∧ pre (k + 1) = pre k * prime k ∧ Nat.Coprime (pre k) (prime k) ∧
    ∀ i < k, prime i ∣ pre k := by decide +kernel
theorem pre_four : 2 ^ 86 < pre 4 ∧ pre 4 < Q := by decide +kernel
theorem eq_of_four {a b : ℕ} (ha : a < pre 4) (hb : b < pre 4) (h : ∀ i < 4, a % prime i = b % prime i) : a = b := by
  have co : ((List.range 4).map prime).Pairwise Nat.Coprime := by decide +kernel
  have hm : a ≡ b [MOD ((List.range 4).map prime).prod] := by
    refine (Nat.modEq_list_prod_iff co).2 fun i => ?_
    have hi : i.val < 4 := by simpa using i.2
    simpa [Nat.ModEq] using h i.val hi
  exact Nat.ModEq.eq_of_lt_of_lt hm ha hb

theorem garner_spec (v : Slice U32) (place : Usize) (x : ℕ → ZQ) (hv : Limbs 40 v.val x) (hp : place.val < 40) :
    graupel_reshare.small_value_loop ⟨0#usize, 4#usize⟩ v place 0#u128 1#u128 ⦃ y =>
      y.val < pre 4 ∧ ∀ i < 4, y.val % prime i = up (x place.val) % prime i ⦄ := by
  unfold graupel_reshare.small_value_loop
  refine index_loop _ (fun k (s : U128 × U128) => s.2.val = pre k ∧ s.1.val < pre k ∧
    ∀ i < k, s.1.val % prime i = up (x place.val) % prime i) _ _ _ _ (by simp) ⟨rfl, by simp [pre], by simp⟩ ?_ ?_
  · rintro k it it' ⟨y, m⟩ hk hit ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hk4 : k.val < 4 := hk
    obtain ⟨p1, p2, p3⟩ := Refine.Graupel.primes_val k.val (by omega)
    obtain ⟨q1, q2, q3, q4⟩ := pre_facts _ hk4
    have hpr := six_prime (i := k.val) (by omega)
    simp only [graupel_reshare.small_value_loop.body, hit, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨i, hi⟩
    have ei : i.val = prime k.val := by rw [← p1, hi, getElem!_pos]
    have ep : (UScalar.cast .U128 i).val = prime k.val := by rw [cast128, ei]
    generalize UScalar.cast .U128 i = p at ep ⊢
    step as ⟨i1, hi1⟩
    have l1 : i1.val < prime k.val := by rw [hi1, ep]; exact Nat.mod_lt _ (by omega)
    have ep' : (UScalar.cast .U64 p).val = prime k.val := by rw [cast64 _ (by omega), ep]
    step with inverse_mod_spec (UScalar.cast .U64 i1) (UScalar.cast .U64 p) (by rw [ep']; exact hpr) (by omega) (by omega)
      as ⟨inv, li, ci⟩
    have hinv : (inv.val * pre k.val) % prime k.val = 1 % prime k.val := by
      have : Fact (UScalar.cast .U64 p).val.Prime := ⟨by rw [ep']; exact hpr⟩
      rw [← ep', ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ci, cast64 i1 (by omega), hi1, h1, ep, ← ep', ZMod.natCast_mod,
        Nat.cast_one]
      refine inv_mul_cancel₀ fun e => ?_
      rw [ZMod.natCast_eq_zero_iff, ep'] at e
      exact hpr.one_lt.ne' (Nat.Coprime.eq_one_of_dvd q3.symm e)
    rw [ep'] at li
    step with lifted_spec v place k x hv hp (by omega) as ⟨l, hl⟩
    have ll : l.val < prime k.val := hl ▸ Nat.mod_lt _ (by omega)
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    have l7 : i7.val < prime k.val := by rw [h7, ep]; exact Nat.mod_lt _ (by omega)
    step as ⟨i8, h8⟩
    have e9 := cast128 inv
    have b9 : i8.val * inv.val < 2 ^ 29 * 2 ^ 28 := Nat.mul_lt_mul'' (by omega) (by omega)
    step as ⟨i9, h9⟩
    step as ⟨d, hd⟩
    have ld : d.val < prime k.val := by rw [hd, ep]; exact Nat.mod_lt _ (by omega)
    have b10 : d.val * m.val ≤ (prime k.val - 1) * pre k.val := by rw [h1]; exact Nat.mul_le_mul_right _ (by omega)
    have b11 : prime k.val * pre k.val < 2 ^ 28 * 2 ^ 84 := Nat.mul_lt_mul'' p3 q1
    have b12 : (prime k.val - 1) * pre k.val + pre k.val = prime k.val * pre k.val := by
      rw [← Nat.succ_mul]; congr 1; omega
    step as ⟨i10, h10⟩
    step as ⟨y', hy'⟩
    have b13 : m.val * p.val < 2 ^ 112 := by rw [h1, ep, Nat.mul_comm]; omega
    step as ⟨m', hm'⟩
    refine ⟨_, rfl, by rw [hm', h1, ep, q2], by rw [hy', h10, q2, Nat.mul_comm (pre _)]; omega, fun j hj => ?_⟩
    dsimp only
    rw [hy', h10, h1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [← h3 j hj, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (q4 j hj) _)]; simp
    · rw [← hl, ← Nat.mod_eq_of_lt ll, ← ZMod.natCast_eq_natCast_iff']
      rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_one] at hinv
      rw [hd, h9, h8, h6, h7, e9, ep]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul,
        Nat.cast_sub (show y.val % prime k.val ≤ l.val + prime k.val by rw [← ep, ← h7]; omega), Nat.cast_add,
        ZMod.natCast_mod, ZMod.natCast_self]
      linear_combination ((l.val : ZMod (prime k.val)) - y.val) * hinv
  · rintro it it' ⟨y, m⟩ hit ⟨-, h2, h3⟩
    simp only [graupel_reshare.small_value_loop.body, hit, bind_tc_ok, Std.uncurry_apply_pair]
    exact ok_of ⟨_, rfl, h2, h3⟩

theorem small_value_spec (v : Slice U32) (place : Usize) (x : ℕ → ZQ) (hv : Limbs 40 v.val x) (hp : place.val < 40) :
    graupel_reshare.small_value v place ⦃ b => (b ↔ |(x place.val).valMinAbs| < 2 ^ 85) ⦄ := by
  obtain ⟨f1, f2⟩ := pre_four
  unfold graupel_reshare.small_value
  step with garner_spec v place x hv hp as ⟨y, h1, h2⟩
  have key : |(x place.val).valMinAbs| < 2 ^ 85 ↔ y.val < 2 ^ 86 - 1 ∧ y.val % prime 4 = up (x place.val) % prime 4 ∧
      y.val % prime 5 = up (x place.val) % prime 5 := by
    rw [← up_lt]
    constructor
    · intro h
      obtain e := eq_of_four h1 (by omega) h2
      exact ⟨e ▸ h, by rw [e], by rw [e]⟩
    · rintro ⟨a, b, c⟩
      have : ((y.val : ℕ) : ZQ) = x place.val + ((2 ^ 85 - 1 : ℕ) : ZQ) := val_eq_of_mod fun i hi => by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (a := y.val) (by omega)]
        rcases (by omega : i < 4 ∨ i = 4 ∨ i = 5) with h | rfl | rfl
        exacts [h2 i h, b, c]
      rw [up, ← this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact a
  obtain ⟨p4, p4', -⟩ := Refine.Graupel.primes_val 4 (by omega)
  obtain ⟨p5, p5', -⟩ := Refine.Graupel.primes_val 5 (by omega)
  rw [key]
  step as ⟨c, hc⟩
  step as ⟨i1, h1'⟩
  step as ⟨i2, h2'⟩
  have e2 : i2.val = 2 ^ 86 - 1 := by omega
  split
  · rename_i lt
    have lt' : y.val < 2 ^ 86 - 1 := by scalar_tac
    simp only [lift, bind_tc_ok]
    step as ⟨i3, h3⟩
    have e3 : (UScalar.cast .U128 i3).val = prime 4 := by rw [cast128, ← p4, h3, getElem!_pos]
    step as ⟨i5, h5⟩
    step with lifted_spec v place 4#usize x hv hp (by decide) as ⟨i6, h6⟩
    split
    · rename_i e4
      step as ⟨i7, h7⟩
      have e7 : (UScalar.cast .U128 i7).val = prime 5 := by rw [cast128, ← p5, h7, getElem!_pos]
      step as ⟨i9, h9⟩
      step with lifted_spec v place 5#usize x hv hp (by decide) as ⟨i10, h10⟩
      have := congrArg UScalar.val e4
      rw [h5, h6, e3] at this
      rw [decide_eq_true_eq, UScalar.eq_equiv, h9, h10, e7]
      exact ⟨fun h => ⟨lt', this, h⟩, fun h => h.2.2⟩
    · rename_i e4
      refine ok_of ⟨fun h => by simp at h, fun h => (e4 (UScalar.eq_of_val_eq ?_)).elim⟩
      rw [h5, h6, e3]; exact h.2.1
  · rename_i lt
    exact ok_of ⟨fun h => by simp at h, fun h => (lt (by scalar_tac)).elim⟩
end Refine.GraupelReshare.Small
