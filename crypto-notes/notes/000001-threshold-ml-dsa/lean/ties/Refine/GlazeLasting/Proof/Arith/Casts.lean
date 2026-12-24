import Refine.GlazeLasting.Proof.Arith.Sums
/-! # Integers in and out, powers, inverses, inner products and weights -/
noncomputable section
namespace Refine.GlazeLasting.Arith.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open MoulinUnaided.Ring (big three lt64)
open MoulinUnaided.Ring (big_three big_make wrap_eq Mask)
@[step] theorem modulus : zq.Q ⦃ r => big r = Q ⦄ := by
  unfold zq.Q
  refine spec_bind (MoulinUnaided.Ring.pow2_spec _ (by simp)) fun a ha => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (MoulinUnaided.Ring.from_i64_spec _) fun b hb => spec_mono (MoulinUnaided.Ring.big_sub _ _) fun r hr => ?_
  have : (UScalar.hcast .I64 zq.FOLD).val = 10239 := by unfold zq.FOLD; decide +kernel
  rw [hr, ha, hb, this, wrap_eq (by norm_num)]; norm_num [Q]
theorem masked_spec (a b c m : U64) : zq.Zq.masked (Array.make 3#usize [a, b, c]) m ⦃ r => r = Array.make 3#usize [a &&& m, b &&& m, c &&& m] ⦄ := by
  have i0 (p q r : U64) : (Array.make 3#usize [p, q, r]).index_usize 0#usize = ok p := rfl
  have i1 (p q r : U64) : (Array.make 3#usize [p, q, r]).index_usize 1#usize = ok q := rfl
  have i2 (p q r : U64) : (Array.make 3#usize [p, q, r]).index_usize 2#usize = ok r := rfl
  simp only [zq.Zq.masked, i0, i1, i2, lift, bind_tc_ok, spec_ok]
@[step] theorem from_big_spec (x) : zq.Zq.from_big x ⦃ r => IsZ r (big x : ℤ) ⦄ := by
  obtain ⟨a, b, c, rfl⟩ := three x
  have := fold_val; have := lt64 a; have := lt64 b; have := lt64 c
  have sg := MoulinUnaided.Ring.sign_spec (Array.make 3#usize [a, b, c])
  have bt := big_three a b c
  generalize big (Array.make 3#usize [a, b, c]) = B at *
  unfold zq.Zq.from_big
  iterate 9 step
  refine spec_bind sg fun m hm => ?_
  clear sg
  simp only [core.hint.black_box, bind_tc_ok]
  refine spec_bind (masked_spec _ _ _ _) fun z hz => ?_
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  have e5 : i5.val = a.val + 2 ^ 64 * b.val := by
    simp only [UScalar.val_or, to128, Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.numBits, *]
    rw [Nat.mod_eq_of_lt (by omega), or_up (by omega), Nat.mul_comm]
  have e7 : i7.val = 10239 * 2 ^ 16 := by simp only [Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.numBits, *]; norm_num
  have e0 : (0#u64 &&& m).val = 0 := by rw [UScalar.val_and]; exact Nat.zero_and _
  have z : IsZ z (if c.val < 2 ^ 63 then 0 else 2 ^ 192) := by
    rw [bt] at hm; rw [hz]
    split
    · next h =>
      have e : (i7 &&& m).val = 0 := by rw [UScalar.val_and, hm.2 (by rw [if_pos h]; omega), Nat.and_zero]
      refine isZ_of (by omega) (by omega) (by omega) (by omega) ?_
      rw [e0, e]; simp
    · next h =>
      have e : (i7 &&& m).val = 10239 * 2 ^ 16 := by rw [UScalar.val_and, hm.1 (by rw [if_neg h]; omega), Nat.and_two_pow_sub_one_eq_mod, e7]; norm_num
      refine isZ_of (by omega) (by omega) (by omega) (by omega) ?_
      rw [e0, e, show (2 : ZQ) ^ 192 = (2 ^ 192 : ℕ) by rw [Nat.cast_pow, Nat.cast_ofNat]]
      exact cast_eq (k := 2 ^ 60) (l := 0) (by norm_num)
  refine spec_mono (sub_spec words_post z) fun r hr => IsZ.to hr ?_
  rw [bt, e5, i6_post]; split <;> push_cast <;> ring
@[step] theorem from_i128_spec (x : I128) : zq.Zq.from_i128 x ⦃ r => IsZ r (x.val : ℤ) ⦄ :=
  spec_bind (MoulinUnaided.Ring.from_i128_spec x) fun a ha => ha ▸ from_big_spec a
@[step] theorem from_i64_spec (x : I64) : zq.Zq.from_i64 x ⦃ r => IsZ r (x.val : ℤ) ⦄ :=
  spec_bind (MoulinUnaided.Ring.from_i64_spec x) fun a ha => ha ▸ from_big_spec a
@[step] theorem value_spec {x u} (hx : IsZ x u) : zq.Zq.value x ⦃ r => big r = u.val ⦄ := by
  obtain ⟨a, b, c, rfl, ha, hb, hc, e, lt⟩ := IsZ.parts hx
  clear hx; generalize u.val = n at *
  suffices zq.Zq.value (Array.make 3#usize [a, b, c]) ⦃ r => ∃ p q s : U64, r = Array.make 3#usize [p, q, s] ∧
      p.val = a.val + b.val % 2 ^ 20 * 2 ^ 44 ∧ q.val = b.val / 2 ^ 20 + c.val % 2 ^ 40 * 2 ^ 24 ∧ s.val = c.val / 2 ^ 40 ⦄ by
    refine spec_mono this ?_
    rintro _ ⟨p, q, s, rfl, h1, h2, h3⟩
    rw [big_three, if_pos (by omega), ← e, h1, h2, h3]; clear * -; omega
  clear e lt
  unfold zq.Zq.value
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  refine ⟨_, _, _, rfl, ?_⟩
  simp only [UScalar.val_or, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.numBits, *]
  rw [MoulinUnaided.Ring.up_mod _ (by norm_num), MoulinUnaided.Ring.up_mod _ (by norm_num), or_up ha, or_up (by omega)]
  norm_num
@[step] theorem centred_spec {x u} (hx : IsZ x u) : zq.Zq.centred x ⦃ r => big r = u.valMinAbs ⦄ := by
  unfold zq.Zq.centred
  have lt : u.val < 2 ^ 132 - 10239 := ZMod.val_lt u
  step as ⟨v, hv⟩
  have qv := Q_val
  step as ⟨q, hq⟩
  refine spec_bind (MoulinUnaided.Ring.shr_spec _ _ (by simp)) fun h hh => ?_
  rw [hq, show (1#u32).val = 1 from rfl] at hh
  refine spec_bind (MoulinUnaided.Ring.less_spec _ _ (by rw [hh, hv, abs_lt]; omega)) fun m hm => ?_
  step as ⟨q', hq'⟩
  refine spec_bind (MoulinUnaided.Ring.big_sub _ _) fun d hd => spec_mono (MoulinUnaided.Ring.select_spec _ _ hm) fun r hr => ?_
  rw [hv, hq', wrap_eq (by rw [abs_lt]; omega)] at hd
  rw [ZMod.valMinAbs_def_pos]
  split
  · next c => rw [hr.2 (by rw [hh, hv]; omega), hv]
  · next c => rw [hr.1 (by rw [hh, hv]; omega), hd]
@[step] theorem any_spec {x u} (hx : IsZ x u) : zq.Zq.any x ⦃ r => r.val = 0 ↔ u = 0 ⦄ := by
  obtain ⟨a, b, c, rfl, ha, hb, hc, e, lt⟩ := IsZ.parts hx
  unfold zq.Zq.any
  step*
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst_vars
  rw [UScalar.val_or, i2_post, UScalar.val_or, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, ← ZMod.val_eq_zero, ← e]; omega
@[step] theorem pow_spec {x u} (e) (hx : IsZ x u) (he : 0 ≤ big e) : zq.Zq.pow x e ⦃ r => IsZ r (u ^ (big e).toNat) ⦄ := by
  unfold zq.Zq.pow
  refine spec_bind (MoulinUnaided.Ring.bits_spec _ he) fun n hn => ?_
  obtain ⟨E, hE⟩ : ∃ E : ℕ, big e = E := ⟨_, (Int.toNat_of_nonneg he).symm⟩
  have r := (MoulinUnaided.Ring.big_range e).2
  rw [hE] at r; rw [hE, Int.toNat_natCast] at hn ⊢
  have small : n.val ≤ 191 := hn ▸ Nat.size_le.2 (by exact_mod_cast r)
  clear r he
  unfold zq.Zq.pow_loop
  apply loop.spec_decr_nat (fun s => s.2.val) (fun s => s.2.val ≤ 191 ∧ IsZ s.1 (u ^ (E / 2 ^ s.2.val)))
  · rintro ⟨out, i⟩ ⟨hi, ho⟩
    unfold zq.Zq.pow_loop.body
    dsimp only at *
    split
    · step as ⟨j, hj⟩
      step as ⟨sq, hsq⟩
      refine spec_bind (MoulinUnaided.Ring.shr_spec _ _ (by omega)) fun s hs => ?_
      step as ⟨w, hw⟩
      step as ⟨b, hb⟩
      have hw' : (w.val : ℤ) = big s % 2 ^ 64 := by rw [← MoulinUnaided.Ring.big_word, hw, getElem!_pos _ _ (by simp)]
      have i1 : i.val = j.val + 1 := by scalar_tac
      have bit : b.val = E / 2 ^ j.val % 2 := by
        rw [hb, UScalar.val_and, show (1#u64).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        rw [hs, hE, show (E : ℤ) / 2 ^ j.val = (E / 2 ^ j.val : ℕ) by push_cast; rfl] at hw'; omega
      have half : E / 2 ^ i.val = E / 2 ^ j.val / 2 := by rw [i1, pow_succ, Nat.div_div_eq_div_mul]
      split
      · next c =>
        step as ⟨o, hoo⟩
        refine ⟨by omega, IsZ.to hoo ?_, by omega⟩
        have : b.val = 1 := congrArg UScalar.val c
        rw [← pow_add, ← pow_succ, show E / 2 ^ i.val + E / 2 ^ i.val + 1 = E / 2 ^ j.val by omega]
      · next c =>
        refine (spec_ok _).2 ⟨by show j.val ≤ 191; omega, IsZ.to hsq ?_, by show j.val < i.val; omega⟩
        have : b.val ≠ 1 := fun h => c (UScalar.eq_of_val_eq h)
        show _ = u ^ (E / 2 ^ j.val)
        rw [← pow_add, show E / 2 ^ i.val + E / 2 ^ i.val = E / 2 ^ j.val by omega]
    · have : i.val = 0 := by scalar_tac
      simpa [this] using ho
  · refine ⟨small, ?_⟩
    rw [hn, Nat.div_eq_of_lt (Nat.lt_size_self E), pow_zero]; exact one
@[step] theorem inverse_spec {x u} (hx : IsZ x u) : zq.Zq.inverse x ⦃ r => IsZ r u⁻¹ ⦄ := by
  unfold zq.Zq.inverse
  refine spec_bind (MoulinUnaided.Ring.from_i64_spec _) fun a ha => ?_
  step as ⟨q, hq⟩
  refine spec_bind (MoulinUnaided.Ring.big_sub _ _) fun d hd => ?_
  rw [hq, ha, show (2#i64).val = 2 from rfl, wrap_eq (by norm_num [Q])] at hd
  refine spec_mono (pow_spec d hx (by rw [hd]; norm_num [Q])) fun r hr => IsZ.to hr ?_
  rw [hd, show ((Q : ℤ) - 2).toNat = Q - 2 by omega]
  by_cases z : u = 0
  · rw [z, inv_zero, zero_pow (by norm_num [Q])]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show Q - 2 + 1 = Q - 1 by norm_num [Q], ZMod.pow_card_sub_one_eq_one z]
theorem get_z {x v} (h : AreZ x v) {i} (hi : i < x.length) : IsZ x[i] v[i]! := by
  have := List.Forall₂.length_eq h
  rw [getElem!_pos v i (by omega)]; exact List.Forall₂.get h hi (by omega)
theorem dot_spec {u v} (a b : Slice zq.Zq) (ha : AreZ a.val u) (hb : AreZ b.val v) (h : a.length ≤ b.length) (h' : a.length ≤ 2 ^ 22) :
    zq.dot a b ⦃ r => IsZ r (∑ i ∈ range a.length, u[i]! * v[i]!) ⦄ := by
  unfold zq.dot zq.dot_loop
  refine spec_bind (index_loop _ (fun m s => IsSum m s (∑ i ∈ range m, u[i]! * v[i]!)) (fun s => IsSum a.length s (∑ i ∈ range a.length, u[i]! * v[i]!))
    _ _ _ (by simp) (by simpa using sum_zero) ?_ ?_) fun s hs => reduce_spec hs h'
  · intro i it it' s hi e hs
    simp only [zq.dot_loop.body, e, bind_tc_ok]
    have hi : i.val < a.val.length := by simpa using hi
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    refine spec_bind (add_product_spec hs (hx ▸ get_z ha hi) (hy ▸ get_z hb (by scalar_tac)) (by scalar_tac)) fun s1 h1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [sum_range_succ]; exact h1
  · intro it it' s e hs
    simp only [zq.dot_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using hs⟩
theorem lagrange_spec (set : Slice Usize) (place : Usize) (x : I64) (hp : place.val < set.length) (hs : ∀ j ∈ set.val, j.val < 2 ^ 32) (hx : |x.val| < 2 ^ 32) :
    zq.lagrange set place x ⦃ r => IsZ r (lagrange (nats set.val) place.val x.val) ⦄ := by
  unfold zq.lagrange zq.lagrange_loop
  let I (m : ℕ) (s : zq.Zq × zq.Zq) : Prop := IsZ s.1 (∏ i ∈ (range m).erase place.val, ((x.val - (nats set.val)[i]! - 1 : ℤ) : ZQ)) ∧
    IsZ s.2 (∏ i ∈ (range m).erase place.val, ((((nats set.val)[place.val]! : ℤ) - (nats set.val)[i]! : ℤ) : ZQ))
  have g (i) (hi : i < set.val.length) : (UScalar.hcast .I64 set.val[i]).val = ((nats set.val)[i]! : ℕ) ∧ (nats set.val)[i]! < 2 ^ 32 := by
    have := hs _ (List.getElem_mem hi)
    have e : (nats set.val)[i]! = set.val[i].val := by simp [nats, hi]
    rw [e]; refine ⟨?_, this⟩
    rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp [IScalarTy.numBits] <;> omega
  rw [abs_lt] at hx
  refine spec_bind (index_loop _ I (I set.length) _ _ _ (by simp) ⟨by simpa using one, by simpa using one⟩ ?_ ?_) ?_
  · rintro i it it' ⟨ab, be⟩ hi e ⟨h1, h2⟩
    simp only [zq.lagrange_loop.body, e, bind_tc_ok]
    have hi : i.val < set.val.length := by simpa using hi
    have gi := g _ hi; have gp := g _ hp
    simp only [uncurry_apply_pair]
    split
    · next c =>
      have c : i.val ≠ place.val := fun h => by simp [UScalar.eq_of_val_eq h] at c
      have ins : (range (i.val + 1)).erase place.val = insert i.val ((range i.val).erase place.val) := by rw [range_add_one, erase_insert_of_ne c]
      have mn : I64.min = -2 ^ 63 := by simp [I64.min, I64.numBits]
      have mx : I64.max = 2 ^ 63 - 1 := by simp [I64.max, I64.numBits]
      have o1 : (1#i64).val = 1 := rfl
      obtain ⟨gi, gi'⟩ := gi; obtain ⟨gp, gp'⟩ := gp
      have rd (j : Usize) (hj : j.val < set.val.length) : set.index_usize j = ok set.val[j.val] := by
        obtain ⟨_, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec set j hj); exact e
      simp only [rd i hi, rd place hp, lift, bind_tc_ok]
      generalize UScalar.hcast IScalarTy.I64 set.val[i.val] = p at *
      generalize UScalar.hcast IScalarTy.I64 set.val[place.val] = q at *
      refine spec_bind (I64.sub_spec (by omega) (by omega)) fun i3 h3 => spec_bind (I64.sub_spec (by omega) (by omega)) fun i4 h4 => ?_
      refine spec_bind (from_i64_spec _) fun z hz => spec_bind (mul_spec h1 hz) fun above1 above1_post => ?_
      refine spec_bind (I64.sub_spec (by omega) (by omega)) fun i9 h9 => ?_
      refine spec_bind (from_i64_spec _) fun z hz => spec_bind (mul_spec h2 hz) fun below1 below1_post => (spec_ok _).2 ?_
      refine ⟨_, rfl, ?_, ?_⟩ <;> rw [ins, prod_insert (by simp), mul_comm]
      · refine IsZ.to above1_post ?_; rw [h4, h3, gi, o1]
      · refine IsZ.to below1_post ?_; rw [h9, gi, gp]
    · next c =>
      have c : i = place := UScalar.eq_of_val_eq (by simpa using c)
      have ins : (range (i.val + 1)).erase place.val = (range i.val).erase place.val := by
        rw [range_add_one, c, erase_insert_eq_erase]
      exact (spec_ok _).2 ⟨_, rfl, by rw [ins]; exact h1, by rw [ins]; exact h2⟩
  · rintro it it' ⟨ab, be⟩ e h
    simp only [zq.lagrange_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩
  · rintro ⟨ab, be⟩ ⟨h1, h2⟩
    refine spec_bind (inverse_spec h2) fun z hz => spec_mono (mul_spec h1 hz) fun r hr => IsZ.to hr ?_
    rw [lagrange, div_eq_mul_inv, nats_length]
end Refine.GlazeLasting.Arith.Own
