import Refine.OutsideTables.Proof.Profile.Rows
/-! # Numbers, arcs and sets -/
noncomputable section
namespace Refine.OutsideTables.Proof.Rows
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open Common (Bytes)
variable {p : Profile}

theorem umax (W : Words64) : Usize.max = 18446744073709551615 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]; norm_num
theorem keepers_spec (h : Row p) : Profile.keepers p ⦃ r => r.val = keepers p ⦄ := by
  have := sizes h; have := usize_big
  unfold Profile.keepers keepers; step*
theorem arc_spec (W : Words64) (h : Row p) (a c : Usize) (ha : a.val < 2 ^ 34) (hc : c.val < 2 ^ 32) : Profile.arc p a c ⦃ r => nats r.val = arc p a.val c.val ⦄ := by
  have := sizes h; have := umax W
  unfold Profile.arc Profile.arc_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize) => nats x.val = arc p a.val k) _ _ _ _ (by simp) (by simp [arc, nats]) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < c.val := hi
    have : x.val.length = i.val := by rw [← nats_length, hx]; simp [arc]
    simp only [Profile.arc_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [hy, nats_append, hx]; simp [arc, List.range_succ, nats, hk, hj]⟩
  · intro it it' x e hx
    simp only [Profile.arc_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem makers_one (p : Profile) : Array.index_usize p.makers 1#usize ⦃ r => r.val = makers p 1 ⦄ := by
  obtain ⟨x, y, e⟩ := two p.makers
  simp [Array.index_usize, makers, e, nats]
theorem bit64 {U a : U64} {j : ℕ} (ha : a.val = U.val >>> j) : (a &&& 1#u64) = 1#u64 ↔ U.val.testBit j := by
  rw [UScalar.eq_equiv, UScalar.val_and, ha]
  show U.val >>> j &&& 1 = 1 ↔ _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
theorem numbers_spec (h : Row p) (S : U64) : Profile.numbers p S ⦃ r => nats r.val = numbers p S.val ⦄ := by
  have := sizes h; have := usize_big
  unfold Profile.numbers Profile.numbers_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = ((List.range k).filter S.val.testBit).map (p.m.val + ·)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' v hj e hv
    have hj : j.val < p.n.val := hj
    have hl : v.val.length ≤ j.val := by rw [← nats_length, hv, List.length_map]; exact (List.length_filter_le ..).trans (by simp)
    simp only [Profile.numbers_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    simp only [lift, bind_tc_ok, bit64 ha]
    split <;> rename_i d
    · step as ⟨k, hk⟩
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [hw, nats_append, hv]; simp [List.range_succ, List.filter_append, d, nats, hk]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [hv, List.range_succ, List.filter_append, d]⟩
  · intro it it' v e hv
    simp only [Profile.numbers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem filter_high {S n : ℕ} (hS : S < 2 ^ n) (k : ℕ) : (List.range (n + k)).filter S.testBit = (List.range n).filter S.testBit := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : S.testBit (n + k) = false := Nat.testBit_lt_two_pow (hS.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    rw [← Nat.add_assoc, List.range_succ, List.filter_append, ih]; simp [this]
theorem admits_spec (h : Row p) (S : U64) : Profile.admits p S ⦃ r => (r = true ↔ Admitted p S.val) ⦄ := by
  have := sizes h
  have big := usize_big
  unfold Profile.admits Admitted numbers
  step as ⟨c, hc⟩
  have le : c.val ≤ 64 := by rw [hc]; exact (List.length_filter_le ..).trans (by simp)
  have same : S.val < 2 ^ p.n.val → c.val = ((List.range p.n.val).filter S.val.testBit).length := fun x => by
    rw [hc, show 64 = p.n.val + (64 - p.n.val) by omega, filter_high x]
  simp only [lift, bind_tc_ok, List.length_map]
  have cast : (UScalar.cast .Usize c).val = c.val := by scalar_tac
  split <;> rename_i d
  · step as ⟨y, hy⟩
    have v : (UScalar.cast .U128 S).val = S.val := by scalar_tac
    rw [v, Nat.shiftRight_eq_div_pow] at hy
    rw [decide_eq_true_iff, UScalar.eq_equiv, hy]
    show S.val / 2 ^ p.n.val = 0 ↔ _
    rw [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    exact ⟨fun x => ⟨x, by rw [← same x, ← cast, d]⟩, fun x => x.1⟩
  · refine (spec_ok _).2 ⟨nofun, fun x => (d (UScalar.eq_of_val_eq ?_)).elim⟩
    rw [cast, same x.1, x.2]
theorem setOf_concat (l : List ℕ) (a : ℕ) : setOf (l ++ [a]) = setOf l ||| 2 ^ a := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [setOf, Nat.testBit_or, Frazil.Proof.testBit_sum, Nat.testBit_two_pow]
  by_cases e : a = j <;> simp [e, eq_comm]
theorem set_spec (l : Slice Usize) (hl : ∀ a ∈ nats l.val, a < 32) : profile.set l ⦃ r => r.val = setOf (nats l.val) ⦄ := by
  unfold profile.set profile.set_loop
  refine index_loop _ (fun k (x : U32) => x.val = setOf ((nats l.val).take k)) _ _ _ _ (by simp) (by simp [setOf]) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < l.val.length := by simpa using hi
    simp only [profile.set_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have lt : a.val < 32 := hl _ (by rw [ha]; exact List.mem_map_of_mem (List.getElem_mem _))
    step as ⟨b, hb⟩
    have hb : b.val = 2 ^ a.val := by
      rw [hb, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
      exact (Nat.pow_lt_pow_right one_lt_two lt).trans_le (by simp [U32.size, U32.numBits])
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi), Option.toList_some, setOf_concat, UScalar.val_or, hx, hb, ha]
    simp [nats]
  · intro it it' x e hx
    simp only [profile.set_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hx, List.take_of_length_le (by simp)]⟩
theorem arc_nodup (x c : ℕ) (hc : c ≤ p.m.val) : (arc p x c).Nodup := by
  refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
  have := List.mem_range.1 hi; have := List.mem_range.1 hj
  exact (Nat.ModEq.add_left_cancel' x e).eq_of_lt_of_lt (by omega) (by omega)

theorem numbers_holds : Numbers := fun W p h => by
  have := sizes h; have := umax W; have s := slots_eq h
  have kp := keepers_spec h
  have kv : keepers p = p.h.val + 1 := rfl
  refine ⟨by unfold Profile.parties parties; step*, (spec_ok _).2 s.1, kp, ?_, ?_, ?_, fun a b ha hb => ⟨arc_spec W h a b (by omega) hb, ?_, ?_, ?_⟩,
    fun S => ⟨?_, admits_spec h S, numbers_spec h S⟩, set_spec, fun x c hc => ⟨arc_nodup x c hc, fun a ha => ?_⟩, ?_, by omega, by omega, by omega, s.1, s.2⟩
  · unfold Profile.rows Profile.slots rows
    rw [bind_tc_ok]
    refine spec_mono (core.num.Usize.div_ceil_spec _ _ (by omega)) fun r hr => ?_
    rw [hr, s.1]; rfl
  · unfold Profile.wires
    step with kp as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step with kp as ⟨d, hd⟩
    step as ⟨e, he⟩
    step as ⟨f, hf⟩
    simp [IsLens, wireLens, nats, Array.make, *]
  · unfold Profile.products
    have three := (h.base.1.cells_three h.base.2.1).1
    step with kp as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step with kp as ⟨d, hd⟩
    step as ⟨e, he⟩
    step as ⟨g, hg⟩
    step as ⟨f, hf⟩
    simp [IsLens, productLens, nats, Array.make, *]
  · unfold Profile.makers_of makersOf
    step as ⟨i, hi⟩
    step with makers_one as ⟨j, hj⟩
    rw [← hi, ← hj]
    exact arc_spec W h i j (by omega) (by omega)
  · unfold Profile.keepers_of keepersOf
    step as ⟨i, hi⟩
    step with kp as ⟨j, hj⟩
    rw [← hi, ← hj]
    exact arc_spec W h i j (by omega) (by omega)
  · unfold Profile.senders sendersOf
    step as ⟨i, hi⟩
    step with kp as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨l, hl⟩
    rw [← hi, ← hj, ← hk, ← hl]
    exact arc_spec W h k l (by omega) (by omega)
  · unfold Profile.enrollers enrollers
    simp only [lift, bind_tc_ok]
    have c := usize_cast_u64 p.m
    step as ⟨i, hi⟩
    have lt : i.val < p.m.val := by rw [hi, c]; exact Nat.mod_lt _ (by omega)
    have c' : (UScalar.cast .Usize i).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := p.m.hBounds; omega)
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    rw [← c, ← hi, ← c', ← hj, ← hk]
    exact arc_spec W h _ k (by omega) (by omega)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact Nat.mod_lt _ (by omega)
  · unfold arc everyone
    conv_rhs => rw [← List.map_id (List.range _)]
    exact List.map_congr_left fun i hi => by simp [Nat.mod_eq_of_lt (List.mem_range.1 hi)]

end Refine.OutsideTables.Proof.Rows
