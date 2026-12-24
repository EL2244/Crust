import Refine.Frazil.Statement.Small
import Refine.SeedEngine.Proof.Fq.Residues
import Refine.SeedEngine.Proof.Name
import Rust.Std.Spec
/-! # Residues modulo a number under 2^31 -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.small (Modulus)
open Rust.Scalar Finset
variable {r : Modulus} {m : ℕ}

theorem _root_.Refine.Frazil.IsM.lt {x : U64} {y : ZMod m} (hm : 2 ≤ m) (h : IsM x y) : x.val < m :=
  haveI : NeZero m := ⟨by omega⟩
  h ▸ ZMod.val_lt y
theorem _root_.Refine.Frazil.IsM.cast {x : U64} {y : ZMod m} (hm : 2 ≤ m) (h : IsM x y) : (x.val : ZMod m) = y := by
  haveI : NeZero m := ⟨by omega⟩
  rw [h, ZMod.natCast_zmod_val]
theorem isM_of {x : U64} {y : ZMod m} (h : x.val < m) (e : (x.val : ZMod m) = y) : IsM x y := by
  rw [IsM, ← e, ZMod.val_cast_of_lt h]
theorem isM_mod {x : U64} {n : ℕ} (e : x.val = n % m) : IsM x (n : ZMod m) := by rw [IsM, e, ZMod.val_natCast]
@[step] theorem newM_spec (m : U64) (h2 : 2 ≤ m.val) (h : m.val < 2 ^ 31) : Modulus.new m ⦃ r => IsSmallModulus r m.val ⦄ := by
  unfold Modulus.new
  step as ⟨i, hi⟩
  exact ⟨h2, h, rfl, by rw [hi]; rfl⟩

/-- The guess of the quotient is short by one at most. -/
theorem guess_near {x m : ℕ} (hm : 0 < m) (hx : x < 2 ^ 64) :
    x * ((2 ^ 64 - 1) / m) / 2 ^ 64 * m ≤ x ∧ x < x * ((2 ^ 64 - 1) / m) / 2 ^ 64 * m + 2 * m := by
  have h1 := Nat.div_mul_le_self (2 ^ 64 - 1) m
  have h2 := Nat.lt_div_mul_add (a := 2 ^ 64 - 1) hm
  generalize (2 ^ 64 - 1) / m = o at *
  have h3 := Nat.div_mul_le_self (x * o) (2 ^ 64)
  have h4 := Nat.lt_div_mul_add (a := x * o) (b := 2 ^ 64) (by norm_num)
  generalize x * o / 2 ^ 64 = g at *
  have a1 : g * 2 ^ 64 * m ≤ x * o * m := Nat.mul_le_mul_right m h3
  have a2 : x * (o * m) ≤ x * 2 ^ 64 := Nat.mul_le_mul_left x (by omega)
  have a3 : x * o * m < (g * 2 ^ 64 + 2 ^ 64) * m := Nat.mul_lt_mul_of_pos_right h4 hm
  have a4 : x * 2 ^ 64 ≤ x * (o * m + m) := Nat.mul_le_mul_left x (by omega)
  have a5 : x * m ≤ 2 ^ 64 * m := Nat.mul_le_mul_right m hx.le
  constructor <;> nlinarith
theorem reduceM_spec (h : IsSmallModulus r m) (a : U64) : Modulus.reduce r a ⦃ x => x.val = a.val % m ⦄ := by
  obtain ⟨h2, h31, hm, ho⟩ := h
  have ha : a.val < 2 ^ 64 := a.hBounds
  have hr : r.over.val < 2 ^ 64 := r.over.hBounds
  obtain ⟨lo, up⟩ := guess_near (m := m) (by omega) ha
  unfold Modulus.reduce
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2'⟩
  step as ⟨i3, h3⟩
  step as ⟨g, hg⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨y, hy⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  have prod : a.val * r.over.val < 2 ^ 128 := (Nat.mul_lt_mul'' ha hr).trans_eq (by norm_num)
  have e2 : i2.val = a.val * r.over.val := by
    rw [h2', core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, hi, h1, U64.cast_U128_val_eq, U64.cast_U128_val_eq, size_eq]
    exact Nat.mod_eq_of_lt prod
  have eg : g.val = a.val * ((2 ^ 64 - 1) / m) / 2 ^ 64 := by
    rw [hg, UScalar.cast_val_eq, h3, e2, Nat.shiftRight_eq_div_pow, ← ho]; show _ % 2 ^ 64 = _; omega
  rw [← eg] at lo up
  have e4 : i4.val = g.val * m := by
    rw [h4, core.num.U64.wrapping_mul_val_eq, Refine.Mldsa.size64, hm]; exact Nat.mod_eq_of_lt (by omega)
  have md : a.val % m = (a.val - g.val * m) % m := by
    conv_lhs => rw [show a.val = a.val - g.val * m + g.val * m by omega, Nat.add_mul_mod_self_right]
  generalize g.val * m = gm at *
  have e5 : i5.val = a.val - gm := by
    simp only [h5, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size64, e4]; omega
  have e : i6.val = if i5.val < r.m.val then 1 else 0 := by
    rw [h6, hy]; exact top_of_sub (ty := .U64) (k := 63) rfl (by omega) (by omega)
  have k : Mask i7 (i5.val < r.m.val) := Mask.of_val (by rw [h7, e]; split <;> rfl)
  have e8 : i8.val = if i5.val < r.m.val then r.m.val else 0 := by rw [h8]; exact k.and_right _
  simp only [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, hy, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq,
    Refine.Mldsa.size64, e8, hm, md, ← e5]
  split
  · rw [Nat.mod_eq_of_lt (a := i5.val) ‹_›]; omega
  · rw [Nat.mod_eq_sub_mod (a := i5.val) (by omega), Nat.mod_eq_of_lt (a := i5.val - m) (by omega)]; omega
theorem addM_spec (h : IsSmallModulus r m) (a b : U64) (hab : a.val + b.val < 2 ^ 64) :
    Modulus.add r a b ⦃ x => IsM x (a.val + b.val : ZMod m) ⦄ := by
  unfold Modulus.add
  step as ⟨i, hi⟩
  refine spec_mono (reduceM_spec h i) fun x hx => ?_
  rw [hi, core.num.U64.wrapping_add_val_eq, Refine.Mldsa.size64, Nat.mod_eq_of_lt (a := a.val + b.val) (by omega)] at hx
  simpa using isM_mod hx
theorem subM_spec (h : IsSmallModulus r m) (a b : U64) (ha : a.val < 2 ^ 63) (hb : b.val ≤ m) :
    Modulus.sub r a b ⦃ x => IsM x (a.val - b.val : ZMod m) ⦄ := by
  unfold Modulus.sub
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine spec_mono (reduceM_spec h j) fun x hx => ?_
  have e : j.val = a.val + (m - b.val) := by
    have := h.2.1
    simp only [hj, hi, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq,
      Refine.Mldsa.size64, h.2.2.1]; omega
  have := isM_mod (e ▸ hx)
  rwa [Nat.cast_add, Nat.cast_sub hb, ZMod.natCast_self, zero_sub, ← sub_eq_add_neg] at this
theorem mulM_spec (h : IsSmallModulus r m) (a b : U64) (hab : a.val * b.val < 2 ^ 64) :
    Modulus.mul r a b ⦃ x => IsM x (a.val * b.val : ZMod m) ⦄ := by
  unfold Modulus.mul
  step as ⟨i, hi⟩
  refine spec_mono (reduceM_spec h i) fun x hx => ?_
  rw [hi, core.num.U64.wrapping_mul_val_eq, Refine.Mldsa.size64, Nat.mod_eq_of_lt (a := a.val * b.val) (by omega)] at hx
  simpa using isM_mod hx
theorem mul_lt_M {a b : ℕ} (ha : a ≤ 2 ^ 32) (hb : b < 2 ^ 32) : a * b < 2 ^ 64 :=
  (Nat.mul_le_mul_right b ha).trans_lt (by omega)
theorem mulM {x y : ZMod m} (h : IsSmallModulus r m) (a b : U64) (ha : IsM a x) (hb : IsM b y) : Modulus.mul r a b ⦃ z => IsM z (x * y) ⦄ := by
  have := ha.lt h.1; have := hb.lt h.1; have := h.2.1
  exact ha.cast h.1 ▸ hb.cast h.1 ▸ mulM_spec h a b (mul_lt_M (by omega) (by omega))

theorem inverseM_spec (h : IsSmallModulus r m) (a : U64) (ha : a.val.Coprime m) :
    Modulus.inverse r a ⦃ x => IsM x (Ring.inverse (a.val : ZMod m)) ⦄ := by
  have ⟨h2, h31, hm, _⟩ := h
  unfold Modulus.inverse Modulus.inverse_loop
  step as ⟨n, hn⟩
  refine loop.spec_decr_nat (fun x : U64 × U64 × U64 × U64 => x.2.1.val) (fun x => x.1.val ≤ m ∧ x.2.1.val ≤ m ∧ x.1.val.Coprime x.2.1.val ∧
    x.2.2.1.val < m ∧ x.2.2.2.val < m ∧ (x.1.val : ZMod m) = x.2.2.1.val * a.val ∧ (x.2.1.val : ZMod m) = x.2.2.2.val * a.val) _ _ _ ?_
    ⟨hm.le, by rw [hn, hm]; exact (Nat.mod_lt _ (by omega)).le, ?_, by simp; omega, by simp; omega, by simp [hm], by simp [hn, hm]⟩
  · rintro ⟨x, y, s, t⟩ ⟨h1, h3, hc, hs, ht, ex, ey⟩
    dsimp only at h1 h3 hc hs ht ex ey ⊢
    unfold Modulus.inverse_loop.body
    split
    · rename_i c
      have y0 : y.val ≠ 0 := by scalar_tac
      step as ⟨k, hk⟩
      step as ⟨z, hz⟩
      have kx : k.val ≤ x.val := hk ▸ Nat.div_le_self ..
      step with mulM_spec (r := ⟨r.m, r.over⟩) h k t (mul_lt_M (by omega) (by omega)) as ⟨u, hu⟩
      step with subM_spec (r := ⟨r.m, r.over⟩) h s u (by omega) (hu.lt h2).le as ⟨v, hv⟩
      have zy : z.val < y.val := hz ▸ Nat.mod_lt _ (by omega)
      refine ⟨h3, by omega, ?_, ht, hv.lt h2, ey, ?_, zy⟩
      · show Nat.gcd _ _ = 1
        rw [hz, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hc
      · have e := congrArg (Nat.cast : ℕ → ZMod m) (Nat.div_add_mod x.val y.val)
        rw [← hk, ← hz] at e
        push_cast at e
        rw [hv.cast h2, hu.cast h2]
        linear_combination e + ex - (k.val : ZMod m) * ey
    · rename_i c
      have y0 : y.val = 0 := by scalar_tac
      rw [y0, Nat.coprime_zero_right] at hc
      rw [hc, Nat.cast_one] at ex
      refine (spec_ok _).2 (isM_of hs ?_)
      have u : IsUnit (a.val : ZMod m) := (ZMod.isUnit_iff_coprime ..).2 ha
      rw [← mul_one (Ring.inverse _), ex, mul_comm (s.val : ZMod m), Ring.inverse_mul_cancel_left _ _ u]
  · show Nat.gcd _ _ = 1
    rw [hn, hm, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact ha
theorem inverseM {y : ZMod m} (h : IsSmallModulus r m) (a : U64) (ha : IsM a y) (u : IsUnit y) :
    Modulus.inverse r a ⦃ x => IsM x (Ring.inverse y) ⦄ :=
  ha.cast h.1 ▸ inverseM_spec h a ((ZMod.isUnit_iff_coprime ..).1 (ha.cast h.1 ▸ u))

section
variable {R : Type} [CommRing R]
theorem inverse_neg' (x : R) : Ring.inverse (-x) = -Ring.inverse x := by
  by_cases u : IsUnit x
  · obtain ⟨u, rfl⟩ := u
    rw [← Units.val_neg, Ring.inverse_unit, Ring.inverse_unit]; rfl
  · rw [Ring.inverse_non_unit _ u, Ring.inverse_non_unit _ (by simpa using u), neg_zero]
theorem inverse_prod' (s : Finset ℕ) (f : ℕ → R) : Ring.inverse (∏ i ∈ s, f i) = ∏ i ∈ s, Ring.inverse (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, Ring.mul_inverse_rev, ih, mul_comm]
end
theorem member_lt {U n u : ℕ} (hU : U < 2 ^ n) (h : u ∈ members U) : u < n := by
  by_contra c
  have := Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))
  simp [members, this] at h
theorem point_unit {n u : ℕ} (hc : ∀ x, 1 ≤ x → x ≤ n → x.Coprime m) (hu : u < n) : IsUnit (pointM m u) :=
  (ZMod.isUnit_iff_coprime ..).2 (hc _ (by omega) hu)
theorem gap_unit {n u j : ℕ} (hc : ∀ x, 1 ≤ x → x ≤ n → x.Coprime m) (hu : u < n) (hj : j < n) (c : u ≠ j) :
    IsUnit (pointM m j - pointM m u) := by
  have key : ∀ a b, a < n → b < a → IsUnit (pointM m a - pointM m b) := fun a b ha hb => by
    have : pointM m a - pointM m b = ((a - b : ℕ) : ZMod m) := by rw [Nat.cast_sub hb.le]; simp [pointM]
    exact this ▸ (ZMod.isUnit_iff_coprime ..).2 (hc _ (by omega) (by omega))
  rcases Nat.lt_or_gt_of_ne c with c | c
  · exact key _ _ hj c
  · rw [← neg_sub]; exact (key _ _ hu c).neg

theorem phiM_spec (h : IsSmallModulus r m) {n : ℕ} (hn : n ≤ 32) (hm : 32 ≤ m) (hc : ∀ x, 1 ≤ x → x ≤ n → x.Coprime m) (U : U32) (j : Usize)
    (hU : U.val < 2 ^ n) (hj : j.val < n) : Modulus.phi r U j ⦃ x => IsM x (phi (pointM m) 0 U.val j.val) ⦄ := by
  unfold Modulus.phi
  have one : IsM 1#u64 (1 : ZMod m) := isM_of (by simp; omega) (by simp)
  have h31 := h.2.1
  have key : Modulus.phi_loop { start := 0#u64, «end» := 32#u64 } r U j 1#u64 1#u64 ⦃ x =>
      IsM x.1 (∏ u ∈ members U.val, (pointM m u - pointM m j.val)) ∧ IsM x.2 (∏ u ∈ members U.val, pointM m u) ⦄ := by
    unfold Modulus.phi_loop
    refine span_loop (inst := core.iter.range.StepU64) core.iter.range.IteratorRange.next_U64_spec _
      (fun k x => IsM x.1 (∏ u ∈ (range k).filter (U.val.testBit ·), (pointM m u - pointM m j.val)) ∧
      IsM x.2 (∏ u ∈ (range k).filter (U.val.testBit ·), pointM m u)) _ _ _ _
      ⟨by simpa using one, by simpa using one⟩ ?_ ?_
    · rintro u it it' ⟨a, b⟩ - hu en ⟨ha, hb⟩
      have hu : u.val < 32 := hu
      simp only [Modulus.phi_loop.body, en, bind_tc_ok]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have hbit : i2 = 1#u32 ↔ U.val.testBit u.val := by
        rw [UScalar.eq_equiv, e2, UScalar.val_and, e1, Nat.testBit, Nat.and_comm]
        simp [Nat.one_and_eq_mod_two]
      rw [Residue.prod_filter_succ, Residue.prod_filter_succ]
      split <;> rename_i c
      · rw [if_pos (hbit.1 c), if_pos (hbit.1 c)]
        step as ⟨x, ex⟩
        step as ⟨y, ey⟩
        have ey' : y.val = j.val := by rw [ey, usize_cast_u64]
        step as ⟨z, ez⟩
        refine spec_bind (subM_spec h x z (by omega) (by omega)) fun d hd => ?_
        rw [ex, ez, ey'] at hd
        refine spec_bind (mulM h _ _ ha hd) fun a' ha' => ?_
        step as ⟨x', ex'⟩
        have : b.val < m := hb.lt h.1
        refine spec_bind (mulM_spec h b x' (mul_lt_M (by omega) (by omega))) fun b' hb' => ?_
        rw [hb.cast h.1, ex'] at hb'
        exact (spec_ok _).2 (.inl ⟨_, rfl, ha', hb'⟩)
      · rw [if_neg (mt hbit.2 c), if_neg (mt hbit.2 c), mul_one, mul_one]
        exact (spec_ok _).2 (.inl ⟨_, rfl, ha, hb⟩)
    · rintro it it' ⟨a, b⟩ en h
      simp only [Modulus.phi_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind key ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  refine spec_bind (inverseM h b hb (IsUnit.prod_iff.2 fun u hu => point_unit hc (member_lt hU hu))) fun i hi =>
    spec_mono (mulM h _ _ ha hi) fun x hx => ?_
  convert hx using 1
  rw [phi, inverse_prod', ← prod_mul_distrib]
  refine prod_congr rfl fun u _ => ?_
  rw [zero_sub, inverse_neg']; ring
theorem lagrangeM_spec (h : IsSmallModulus r m) {n : ℕ} (hn : n ≤ 32) (hm : 32 ≤ m) (hc : ∀ x, 1 ≤ x → x ≤ n → x.Coprime m) (U : U32) (j : Usize)
    (hU : U.val < 2 ^ n) (hj : j.val < n) : Modulus.lagrange r U j ⦃ x => IsM x (weight (pointM m) 0 U.val j.val) ⦄ := by
  unfold Modulus.lagrange
  have hj' : j.val < 32 := by omega
  step as ⟨i, ei, _⟩
  have ei' : i.val = 2 ^ j.val := by
    rw [ei, Nat.shiftLeft_eq, U32.size, U32.numBits]
    simpa using Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two hj')
  simp only [lift, bind_tc_ok]
  have em := Residue.members_without U hj' ei'
  have own : ∀ u ∈ (members U.val).erase j.val, IsUnit (pointM m j.val - pointM m u) ∧ IsUnit (0 - pointM m u) := fun u hu =>
    have l := member_lt hU (mem_of_mem_erase hu)
    ⟨gap_unit hc l hj (ne_of_mem_erase hu), by rw [zero_sub]; exact (point_unit hc l).neg⟩
  refine spec_bind (phiM_spec h hn hm hc _ j (by rw [UScalar.val_and]; exact Nat.and_le_left.trans_lt hU) hj) fun p hp => ?_
  rw [phi, em] at hp
  refine spec_mono (inverseM h p hp (IsUnit.prod_iff.2 fun u hu => (own u hu).1.mul (own u hu).2.ringInverse)) fun x hx => ?_
  convert hx using 1
  rw [weight, inverse_prod']
  refine prod_congr rfl fun u hu => ?_
  rw [Ring.mul_inverse_rev, Ring.inverse_inverse (own u hu).2]

end Refine.Frazil.Proof
