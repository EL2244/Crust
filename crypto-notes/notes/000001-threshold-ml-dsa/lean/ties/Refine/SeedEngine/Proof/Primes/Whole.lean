import Refine.SeedEngine.Proof.Primes.Base
import Refine.SeedEngine.Proof.Galois
/-! # Whole elements of the check ring over P -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Words.Primes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blend)
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

theorem node_spec (m : Usize) (h : m.val < 15) : prime.Six.Insts.Seed_engineCheckWhole.node m ⦃ r => IsSix r (nodeSix m.val) ⦄ := by
  unfold prime.Six.Insts.Seed_engineCheckWhole.node
  refine spec_bind one_spec fun s hs => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (scaleSix s _ hs (isP_of_val (usize_cast_u64 m) (by rw [wideP_eq]; omega))) fun r hr => ?_
  rwa [one_mul, inSix_nat] at hr

theorem unit_iff (y : Six) : ¬ IsUnit y ↔ y = 0 := by
  refine ⟨fun h => by_contra fun ne => ?_, fun e u => ?_⟩
  · obtain ⟨b, hb⟩ := isField_Six.mul_inv_cancel ne
    exact h (IsUnit.of_mul_eq_one _ hb)
  · obtain ⟨a, b, ne⟩ := isField_Six.exists_pair_ne
    rw [e, isUnit_zero_iff] at u
    exact ne (by rw [← one_mul a, ← one_mul b, ← u, zero_mul, zero_mul])
theorem six_eq (a b : prime.Six) : prime.Six.Insts.CoreCmpPartialEqSix.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold prime.Six.Insts.CoreCmpPartialEqSix.eq
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  rw [this] at h
  have e' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b = ok r := by
    simpa [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq] using e
  rw [e']
  exact (spec_ok _).2 h
theorem first_of_node {a : prime.Six} (ha : RedP a.val) {m : ℕ} (hm : m < 15) (e : elSix a = nodeSix m) : (a.val[0]!).val = m := by
  have lt : m < wideP := by rw [wideP_eq]; omega
  have := sixFrom_inj (nats_length_Six a) (b := [m, 0, 0, 0, 0, 0]) rfl (natsP_lt ha) (by simp [lt, wideP_pos])
    (by rw [← elSix_eq, e]; simp [sixFrom, sum_range_succ, nodeSix])
  rw [← nats_get, this]; rfl
theorem is_node_spec (a : prime.Six) (ha : RedP a.val) :
    prime.Six.Insts.Seed_engineCheckWhole.is_node a ⦃ r => (r = true ↔ Meets nodeSix (elSix a)) ⦄ := by
  unfold prime.Six.Insts.Seed_engineCheckWhole.is_node
  simp only [Meets, unit_iff, sub_eq_zero]
  refine spec_bind (at_spec a 0#usize (by simp)) fun i ei => ?_
  have ei : i = a.val[0]! := ei
  split <;> rename_i c
  · have c : i.val < 15 := c
    refine spec_bind (at_spec a 0#usize (by simp)) fun i1 e1 => ?_
    have e1 : i1 = i := e1.trans ei.symm
    subst e1
    simp only [lift, bind_tc_ok]
    have cast : (UScalar.cast .Usize i1).val = i1.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (c.trans_le (by rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]))
    refine spec_bind (node_spec _ (by omega)) fun s hs => spec_mono (six_eq a s) fun r hr => ?_
    rw [cast] at hs
    rw [hr]
    refine ⟨fun e => ⟨_, c, e ▸ hs.2⟩, fun ⟨m, hm, e⟩ => elSix_inj _ _ ha hs.1 ?_⟩
    rw [hs.2, e, ei, first_of_node ha hm e]
  · have c : ¬ i.val < 15 := c
    refine (spec_ok _).2 ⟨nofun, fun ⟨m, hm, e⟩ => (c ?_).elim⟩
    rw [ei, first_of_node ha hm e]; exact hm

theorem erase_succ {M : Type} [CommMonoid M] (f : ℕ → M) (s k : ℕ) :
    ∏ u ∈ (range (k + 1)).erase s, f u = (∏ u ∈ (range k).erase s, f u) * if k ≠ s then f k else 1 := by
  rw [← filter_ne', ← filter_ne', prod_filter, prod_filter, prod_range_succ]
theorem lag_eq {n i : ℕ} (hn : n ≤ 15) (hi : i < n) (z : Six) : (∏ k ∈ (range n).erase i, (z - nodeSix k)) *
    inSix (Ring.inverse (∏ k ∈ (range n).erase i, ((i : Fp) - k))) = lag nodeSix n i z := by
  have big : 15 < wideP := by rw [wideP_eq]; omega
  have unit : IsUnit (∏ k ∈ (range n).erase i, ((i : Fp) - k)) := prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one fun k hk =>
    isUnit_sub_P (by omega) (by have := mem_range.1 (mem_of_mem_erase hk); omega) (ne_of_mem_erase hk).symm
  have map : inSix (∏ k ∈ (range n).erase i, ((i : Fp) - k)) = ∏ k ∈ (range n).erase i, (nodeSix i - nodeSix k) := by
    rw [inSix, map_prod]; exact prod_congr rfl fun k _ => by rw [map_sub, map_natCast, map_natCast]; rfl
  rw [lag, prod_mul_distrib]
  congr 1
  have inv : Ring.inverse (inSix (∏ k ∈ (range n).erase i, ((i : Fp) - k))) = inSix (Ring.inverse (∏ k ∈ (range n).erase i, ((i : Fp) - k))) :=
    inverse_eq (by rw [← inSix_mul, Ring.mul_inverse_cancel _ unit, inSix_one])
  rw [← inv, map]
  refine inverse_eq ?_
  rw [← prod_mul_distrib]
  exact prod_eq_one fun k hk => Ring.mul_inverse_cancel _
    (nodes_Six i (by omega) k (by have := mem_range.1 (mem_of_mem_erase hk); omega) (ne_of_mem_erase hk).symm)
theorem weight_spec (n i : Usize) (a : prime.Six) {z} (ha : IsSix a z) (hn : n.val ≤ 15) (hi : i.val < n.val) :
    check.primes.weight n i a ⦃ r => IsSix r (lag nodeSix n.val i.val z) ⦄ := by
  have big : 15 < wideP := by rw [wideP_eq]; omega
  unfold check.primes.weight check.primes.weight_loop
  refine spec_bind one_spec fun one h1 => spec_bind (Pₘ := fun t => IsSix t.1 (∏ k ∈ (range n.val).erase i.val, (z - nodeSix k)) ∧
    IsP t.2 (∏ k ∈ (range n.val).erase i.val, ((i.val : Fp) - k))) ?_ ?_
  · refine index_loop _ (fun j (t : prime.Six × U64) => IsSix t.1 (∏ k ∈ (range j).erase i.val, (z - nodeSix k)) ∧
      IsP t.2 (∏ k ∈ (range j).erase i.val, ((i.val : Fp) - k))) _ _ _ _ (by simp) ⟨by simpa using h1, by simpa using isP_one⟩ ?_ ?_
    · rintro m it it' ⟨u, v⟩ hm e ⟨hu, hv⟩
      simp only [check.primes.weight_loop.body, e, bind_tc_ok, erase_succ]
      show (if _ then _ else _) ⦃ _ ⦄
      split <;> rename_i c
      · have ne : m.val ≠ i.val := by scalar_tac
        refine spec_bind (node_spec m (by omega)) fun s hs => spec_bind (minusSix a s ha hs) fun s1 h1 => spec_bind (timesSix u s1 hu h1) fun u' hu' => ?_
        simp only [lift, bind_tc_ok]
        refine spec_bind (subP _ _ (isP_of_val (usize_cast_u64 i) (by omega)) (isP_of_val (usize_cast_u64 m) (by omega))) fun d hd => ?_
        exact spec_bind (mulP v d hv hd) fun v' hv' => (spec_ok _).2 ⟨_, rfl, by rwa [if_pos ne], by rwa [if_pos ne]⟩
      · have ne : ¬ m.val ≠ i.val := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, by rwa [if_neg ne, mul_one], by rwa [if_neg ne, mul_one]⟩
    · rintro it it' ⟨u, v⟩ e h
      simp only [check.primes.weight_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    refine spec_bind (inverseP_spec v hv.1) fun w hw => spec_mono (scaleSix u w hu hw) fun r hr => ?_
    rwa [show resP v = _ from hv.2, lag_eq hn hi] at hr
theorem basis_spec (n : Usize) (a : prime.Six) (ha : RedP a.val) (hn : n.val ≤ 15) : prime.Six.Insts.Seed_engineCheckWhole.basis n a ⦃ r =>
    Grown [] r.val ((List.range n.val).map fun j => lag nodeSix n.val j (elSix a)) ⦄ := by
  have := @usize_big
  unfold prime.Six.Insts.Seed_engineCheckWhole.basis prime.Six.Insts.Seed_engineCheckWhole.basis_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec prime.Six) => Grown [] r.val ([] ++ (List.range k).map fun j => lag nodeSix n.val j (elSix a)))
    _ _ _ _ (by simp) (grown_self _) ?_ ?_
  · intro i it it' r hi e hr
    simp only [prime.Six.Insts.Seed_engineCheckWhole.basis_loop.body, e, bind_tc_ok]
    refine spec_bind (weight_spec n i a (isSix_self ha) hn hi) fun s hs => ?_
    exact spec_bind (push_next r s hr hs (by simp; omega)) fun r' h => (spec_ok _).2 ⟨_, rfl, h⟩
  · intro it it' r e hr
    simp only [prime.Six.Insts.Seed_engineCheckWhole.basis_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem wide_split {t a b i l j} (e : manyBelowWide t (a + b) i = some (l, j)) :
    ∃ k, manyBelowWide t a i = some (l.take a, k) ∧ manyBelowWide t b k = some (l.drop a, j) := by
  induction a generalizing i l with
  | zero => exact ⟨i, rfl, by simpa using e⟩
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega] at e
    obtain ⟨x, k, l', rfl, e1, e3⟩ := Pads.manyWide_cons e
    obtain ⟨m, h1, h2⟩ := ih e3
    exact ⟨m, by rw [manyBelowWide, e1, Option.bind_some, h1]; rfl, h2⟩
theorem sixFrom_take (l : List ℕ) : sixFrom (l.take 6) = sixFrom l := sum_congr rfl fun i hi => by
  simp [List.getElem!_eq_getElem?_getD, mem_range.1 hi]
theorem draws_split {t a b i l j} (e : drawSix t (a + b) i = some (l, j)) :
    l.length = a + b ∧ ∃ k, drawSix t a i = some (l.take a, k) ∧ drawSix t b k = some (l.drop a, j) := by
  obtain ⟨⟨u, j'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  rw [Nat.mul_add] at e1
  obtain ⟨k, h1, h2⟩ := wide_split e1
  refine ⟨by simp, k, Option.map_eq_some_iff.2 ⟨_, h1, ?_⟩, Option.map_eq_some_iff.2 ⟨_, h2, ?_⟩⟩ <;> refine Prod.ext ?_ rfl
  · refine List.ext_getElem (by simp) fun c h h' => ?_
    have hc : c < a := by simpa using h
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.drop_take]
    rw [← sixFrom_take, List.take_take, min_eq_left (by omega), sixFrom_take]
  · refine List.ext_getElem (by simp) fun c h h' => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop, List.drop_drop, Nat.mul_add]
theorem draw_many_spec (W : Words64) {t i l j} (st : mldsa.keccak.Stream) (n : Usize) (out : alloc.vec.Vec prime.Six) (hn : n.val < 2 ^ 40)
    (ho : out.val.length < 2 ^ 40) (g : Gives st t i) (e : drawSix t n.val i = some (l, j)) :
    prime.Six.Insts.Seed_engineCheckWhole.draw_many st n out ⦃ st' r => Grown out.val r.val l ∧ Gives st' t j ⦄ := by
  have := umax W
  obtain ⟨⟨u, j'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  unfold prime.Six.Insts.Seed_engineCheckWhole.draw_many prime.Six.Insts.Seed_engineCheckWhole.draw_many_loop
  refine index_loop _ (fun k (z : mldsa.keccak.Stream × alloc.vec.Vec prime.Six) => ∃ a, Gives z.1 t a ∧
    manyBelowWide t (6 * (n.val - k)) a = some (u.drop (6 * k), j') ∧
    Grown out.val z.2.val ([] ++ (List.range k).map fun c => sixFrom (u.drop (6 * c)))) _ _ _ _ (by simp) ⟨i, g, e1, grown_self _⟩ ?_ ?_
  · rintro k it it' ⟨s, r⟩ hk e ⟨a, h1, h2, h3⟩
    simp only [prime.Six.Insts.Seed_engineCheckWhole.draw_many_loop.body, e, bind_tc_ok]
    rw [show 6 * (n.val - k.val) = 6 + 6 * (n.val - (k.val + 1)) by omega] at h2
    obtain ⟨b, g1, g2⟩ := wide_split h2
    refine spec_bind (Refine.SeedEngine.Proof.drawSix s h1 g1) ?_
    rintro ⟨x, s'⟩ ⟨hx, g'⟩
    rw [sixFrom_take] at hx
    refine spec_bind (push_next r x h3 hx (by simp; omega)) fun r' h => (spec_ok _).2 ⟨_, rfl, b, g', ?_, h⟩
    rwa [List.drop_drop] at g2
  · rintro it it' ⟨s, r⟩ e ⟨a, h1, h2, h3⟩
    simp only [prime.Six.Insts.Seed_engineCheckWhole.draw_many_loop.body, e, bind_tc_ok]
    rw [Nat.sub_self] at h2
    exact (spec_ok _).2 ⟨_, rfl, h3, (Prod.mk.inj (Option.some.inj h2)).2 ▸ h1⟩

theorem dot_spec (a b : Slice prime.Six) (ha : RedSix a.val) (hb : RedSix b.val) (h : a.val.length = b.val.length) :
    prime.Six.Insts.Seed_engineCheckWhole.dot a b ⦃ r => IsSix r (dot (elsSix a.val) (elsSix b.val)) ⦄ := by
  unfold prime.Six.Insts.Seed_engineCheckWhole.dot prime.Six.Insts.Seed_engineCheckWhole.dot_loop
  refine spec_bind defaultSix_spec fun z hz => ?_
  refine index_loop _ (fun k r => IsSix r (∑ i ∈ range k, (elsSix a.val).getD i 0 * (elsSix b.val).getD i 0)) _ _ _ _ (by simp)
    (by simpa using hz) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < a.val.length := by simpa using hi
    simp only [prime.Six.Insts.Seed_engineCheckWhole.dot_loop.body, e, bind_tc_ok, sum_range_succ]
    refine spec_bind (slice_is (sixes_self ha) i hi) fun u hu => spec_bind (slice_is (sixes_self hb) i (h ▸ hi)) fun v hv => ?_
    exact spec_bind (timesSix u v hu hv) fun p hp => spec_bind (plusSix r p hr hp) fun r' h => (spec_ok _).2 ⟨_, rfl, h⟩
  · intro it it' r e hr
    simp only [prime.Six.Insts.Seed_engineCheckWhole.dot_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [dot_getD _ _ (n := a.len.val) (by simp [elsSix])]

theorem mix_spec (v w : Slice prime.Six) (size count : Usize) (hv : RedSix v.val) (hw : RedSix w.val) (h1 : 1 ≤ w.val.length)
    (hl : (w.val.length - 1) * size.val + count.val ≤ v.val.length) :
    prime.Six.Insts.Seed_engineCheckWhole.mix v w size count ⦃ r => Sixes r.val (mixed (elsSix v.val) (elsSix w.val) size.val count.val) ⦄ := by
  unfold prime.Six.Insts.Seed_engineCheckWhole.mix prime.Six.Insts.Seed_engineCheckWhole.mix_loop0
  have lw : w.len.val = w.val.length := by simp
  have := v.property
  refine index_loop _ (fun k (x : Slice prime.Six) => Sixes x.val (mixed (elsSix v.val) (elsSix w.val) size.val k)) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨hv, List.ext_getElem (by simp [mixed, elsSix]) fun i _ _ => by simp [mixed, elsSix]⟩
  · rintro i it it' x hi e hx
    have lx : x.val.length = v.val.length := by simpa [mixed, elsSix] using hx.length
    have same : ∀ j, i.val ≤ j → (mixed (elsSix v.val) (elsSix w.val) size.val i.val).getD j 0 = (elsSix v.val).getD j 0 := fun j hj => by
      by_cases c : j < v.val.length
      · simp [mixed, elsSix, List.getD_eq_getElem?_getD, c, Nat.not_lt.2 hj]
      · rw [getD_past (by simp [mixed, elsSix]; omega), getD_past (by simp [elsSix]; omega)]
    simp only [prime.Six.Insts.Seed_engineCheckWhole.mix_loop0.body, e, bind_tc_ok]
    refine spec_bind defaultSix_spec fun s hs => ?_
    have inner : prime.Six.Insts.Seed_engineCheckWhole.mix_loop0_loop0 ⟨0#usize, w.len⟩ x w size i s ⦃ r => IsSix r
        (∑ m ∈ range w.val.length, (elsSix w.val).getD m 0 * (elsSix v.val).getD (m * size.val + i.val) 0) ⦄ := by
      unfold prime.Six.Insts.Seed_engineCheckWhole.mix_loop0_loop0
      refine index_loop _ (fun k t => IsSix t (∑ m ∈ range k, (elsSix w.val).getD m 0 * (elsSix v.val).getD (m * size.val + i.val) 0))
        _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
      · intro m it it' t hm e ht
        have hm : m.val < w.val.length := lw ▸ hm
        have : m.val * size.val ≤ (w.val.length - 1) * size.val := Nat.mul_le_mul_right _ (by omega)
        simp only [prime.Six.Insts.Seed_engineCheckWhole.mix_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        refine spec_bind (slice_is hx i2 (by omega)) fun f hf => spec_bind (slice_is (sixes_self hw) m hm) fun u hu => ?_
        refine spec_bind (timesSix f u hf hu) fun p hp => spec_bind (plusSix t p ht hp) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rwa [sum_range_succ, ← e1, ← e2, ← same _ (by omega), mul_comm ((elsSix w.val).getD _ 0)]
      · intro it it' t e ht
        simp only [prime.Six.Insts.Seed_engineCheckWhole.mix_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, lw ▸ ht⟩
    refine spec_bind inner fun f hf => ?_
    have : 0 ≤ (w.val.length - 1) * size.val := Nat.zero_le _
    refine spec_bind (Slice.update_spec x i f (by show _ < x.val.length; omega)) fun y ey => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := hx.set (c := f) hf i.val
    rw [ey, Slice.set_val_eq]
    convert this using 1
    refine List.ext_getElem (by simp [mixed]) fun j _ _ => ?_
    simp only [mixed, List.getElem_mapIdx, List.getElem_set, elsSix, List.length_map]
    by_cases c : i.val = j
    · subst c; simp
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [prime.Six.Insts.Seed_engineCheckWhole.mix_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

theorem of_spec (d : store.Data) : prime.Six.Insts.Seed_engineCheckWhole.of d ⦃ r => r.val = sixOf d ⦄ := six_spec d

theorem wholeSix_holds : WholeSix := fun W =>
  ⟨fun a b ha hb => ⟨plusSix a b (isSix_self ha) (isSix_self hb), minusSix a b (isSix_self ha) (isSix_self hb),
      timesSix a b (isSix_self ha) (isSix_self hb), is_node_spec a ha, fun n hn => basis_spec n a ha hn⟩, node_spec,
    fun st _ _ n out _ _ => draw_many_spec W st n out, fun v => ⟨(spec_ok _).2 rfl, of_spec (.Six v)⟩,
    fun v w hv hw => ⟨dot_spec v w hv hw, fun size count h1 _ hl => spec_mono (mix_spec v w size count hv hw h1 hl) fun _ => grown_nil⟩⟩

end Refine.SeedEngine.Batch.Words.Primes
