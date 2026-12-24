import Refine.SeedEngine.Proof.Check.Base
import Refine.SeedEngine.Proof.Large
import Refine.SeedEngine.Proof.Large.Bytes
import Refine.SeedEngine.Proof.Galois
/-! # Whole elements of the check ring over the large prime -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Big
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof (inverse_eq)
open Refine.SeedEngine.Large
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

abbrev Red6 : large.Six → Prop := fun a => Large.RedP a.val
/-- The words l are the elements y, and r is old with words for y after it. -/
abbrev Sixes (l : List large.Six) (y : List Large.Six) : Prop := Are Red6 Large.elSix l y
def Grown (old r : List large.Six) (y : List Large.Six) : Prop := ∃ v, r = old ++ v ∧ Sixes v y
theorem grown_self (l : List large.Six) : Grown l l [] := ⟨[], by simp, are_nil⟩
theorem Grown.length {old r : List large.Six} {y : List Large.Six} (h : Grown old r y) : r.length = old.length + y.length := by
  obtain ⟨v, rfl, h⟩ := h
  rw [List.length_append, h.length]
theorem Grown.trans {a b c : List large.Six} {x y : List Large.Six} (h : Grown a b x) (h' : Grown b c y) : Grown a c (x ++ y) := by
  obtain ⟨v, rfl, h⟩ := h
  obtain ⟨w, rfl, h'⟩ := h'
  exact ⟨v ++ w, by simp, h.append h'⟩
theorem Grown.sixes {r : List large.Six} {y : List Large.Six} (h : Grown [] r y) : Sixes r y := by
  obtain ⟨v, rfl, h⟩ := h
  exact h
/-- Pushes the next item of a list that is given by a function. -/
theorem push_next {old : List large.Six} {f : ℕ → Large.Six} {k : ℕ} (v : alloc.vec.Vec large.Six) (c : large.Six)
    (h : Grown old v.val ((List.range k).map f)) (hc : Large.IsSix c (f k)) (hl : old.length + k < Usize.max) :
    alloc.vec.Vec.push v c ⦃ r => Grown old r.val ((List.range (k + 1)).map f) ⦄ := by
  have := h.length
  simp only [List.length_map, List.length_range] at this
  refine spec_mono (alloc.vec.Vec.push_spec v c (by omega)) fun r e => ?_
  rw [e, List.range_succ, List.map_append]
  exact h.trans ⟨[c], rfl, by simpa using hc.1, by simp [hc.2]⟩

theorem embed_is {c : U64} {y} (h : Large.IsP c y) : large.Six.embed c ⦃ r => Large.IsSix r (Large.inSix y) ⦄ := h.2 ▸ embedSix_spec c h.1
theorem embed_small (m : Usize) (h : m.val < 15) : large.Six.embed (UScalar.cast .U64 m) ⦃ r => Large.IsSix r (Large.nodeSix m.val) ⦄ :=
  spec_mono (embed_is (Large.isP_of_val (usize_cast_u64 m) (by rw [P_eq]; omega))) fun r hr => by rwa [Large.inSix_nat] at hr
theorem node_spec (m : Usize) (h : m.val < 15) : large.Six.Insts.Seed_engineCheckWhole.node m ⦃ r => Large.IsSix r (Large.nodeSix m.val) ⦄ := by
  unfold large.Six.Insts.Seed_engineCheckWhole.node
  simp only [lift, bind_tc_ok]
  exact embed_small m h

theorem unit_iff (y : Large.Six) : ¬ IsUnit y ↔ y = 0 := by
  refine ⟨fun h => by_contra fun ne => ?_, fun e u => ?_⟩
  · obtain ⟨b, hb⟩ := Large.isField_Six.mul_inv_cancel ne
    exact h (IsUnit.of_mul_eq_one _ hb)
  · obtain ⟨a, b, ne⟩ := Large.isField_Six.exists_pair_ne
    rw [e, isUnit_zero_iff] at u
    exact ne (by rw [← one_mul a, ← one_mul b, ← u, zero_mul, zero_mul])
theorem node_from (m : ℕ) : Large.sixFrom [m, 0, 0, 0, 0, 0] = Large.nodeSix m := by simp [Large.sixFrom, sum_range_succ, Large.nodeSix]
theorem is_node_spec (a : large.Six) (ha : Large.RedP a.val) :
    large.Six.Insts.Seed_engineCheckWhole.is_node a ⦃ r => (r = true ↔ Meets Large.nodeSix (Large.elSix a)) ⦄ := by
  unfold large.Six.Insts.Seed_engineCheckWhole.is_node
  simp only [Meets, unit_iff, sub_eq_zero]
  have six : nats a.val = (List.range 6).map fun i => (a.val[i]!).val :=
    List.ext_getElem (by simp) fun i h _ => by
      have h : i < a.val.length := by simpa using h
      simp only [nats, List.getElem_map, List.getElem_range, getElem!_pos a.val i h]
  have get := Refine.SeedEngine.Proof.Residue.at_spec a
  refine spec_bind (get 0#usize (by simp)) fun a0 e0 => spec_bind (get 1#usize (by simp)) fun a1 e1 => spec_bind (get 2#usize (by simp)) fun a2 e2 => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (get 3#usize (by simp)) fun a3 e3 => spec_bind (get 4#usize (by simp)) fun a4 e4 => spec_bind (get 5#usize (by simp)) fun a5 e5 => ?_
  have six : nats a.val = [a0.val, a1.val, a2.val, a3.val, a4.val, a5.val] := by rw [six, e0, e1, e2, e3, e4, e5]; rfl
  refine (spec_ok _).2 ?_
  have or0 : ∀ x y : U64, (x ||| y) = 0#u64 ↔ x.val = 0 ∧ y.val = 0 := fun x y => by
    rw [UScalar.eq_equiv, UScalar.val_or]; simp
  have val0 : ∀ x y : U64, (x ||| y).val = 0 ↔ x.val = 0 ∧ y.val = 0 := fun x y => by rw [UScalar.val_or]; simp
  simp only [Bool.and_eq_true, decide_eq_true_eq, or0, val0]
  refine ⟨fun ⟨h0, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨a0.val, h0, ?_⟩, fun ⟨m, hm, e⟩ => ?_⟩
  · rw [← node_from, Large.elSix_eq, six, h1, h2, h3, h4, h5]
  · have lt : m < Large.P := by rw [P_eq]; omega
    have := Large.sixFrom_inj (Large.nats_length_Six _) (b := [m, 0, 0, 0, 0, 0]) rfl (Large.natsP_lt ha) (by simpa [P_pos] using Nat.le_of_lt_succ lt)
      (by rw [← Large.elSix_eq, e, node_from])
    simp only [six, List.cons.injEq, and_true] at this
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := this
    exact ⟨show a0.val < 15 by omega, ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩

theorem erase_succ {M : Type} [CommMonoid M] (f : ℕ → M) (s k : ℕ) :
    ∏ u ∈ (range (k + 1)).erase s, f u = (∏ u ∈ (range k).erase s, f u) * if k ≠ s then f k else 1 := by
  rw [← filter_ne', ← filter_ne', prod_filter, prod_filter, prod_range_succ]
theorem lag_eq {n i : ℕ} (hn : n ≤ 15) (hi : i < n) (z : Large.Six) : (∏ k ∈ (range n).erase i, (z - Large.nodeSix k)) *
    Large.inSix (Ring.inverse (∏ k ∈ (range n).erase i, ((i : Large.Fp) - k))) = lag Large.nodeSix n i z := by
  have big : 15 < Large.P := by rw [P_eq]; omega
  have unit : IsUnit (∏ k ∈ (range n).erase i, ((i : Large.Fp) - k)) := prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one fun k hk =>
    Large.isUnit_sub_P (by omega) (by have := mem_range.1 (mem_of_mem_erase hk); omega) (ne_of_mem_erase hk).symm
  have map : Large.inSix (∏ k ∈ (range n).erase i, ((i : Large.Fp) - k)) = ∏ k ∈ (range n).erase i, (Large.nodeSix i - Large.nodeSix k) := by
    rw [Large.inSix, map_prod]; exact prod_congr rfl fun k _ => by rw [map_sub, map_natCast, map_natCast]; rfl
  rw [lag, prod_mul_distrib]
  congr 1
  have inv : Ring.inverse (Large.inSix (∏ k ∈ (range n).erase i, ((i : Large.Fp) - k))) =
      Large.inSix (Ring.inverse (∏ k ∈ (range n).erase i, ((i : Large.Fp) - k))) :=
    inverse_eq (by rw [← Large.inSix_mul, Ring.mul_inverse_cancel _ unit, Large.inSix_one])
  rw [← inv, map]
  refine inverse_eq ?_
  rw [← prod_mul_distrib]
  exact prod_eq_one fun k hk => Ring.mul_inverse_cancel _
    (Large.nodes_Six i (by omega) k (by have := mem_range.1 (mem_of_mem_erase hk); omega) (ne_of_mem_erase hk).symm)
theorem weight_spec (n i : Usize) (a : large.Six) {z} (ha : Large.IsSix a z) (hn : n.val ≤ 15) (hi : i.val < n.val) :
    check.large.weight n i a ⦃ r => Large.IsSix r (lag Large.nodeSix n.val i.val z) ⦄ := by
  have big : 15 < Large.P := by rw [P_eq]; omega
  unfold check.large.weight check.large.weight_loop
  refine spec_bind (embed_is Large.isP_one) fun one h1 => spec_bind
    (Pₘ := fun t => Large.IsSix t.1 (∏ k ∈ (range n.val).erase i.val, (z - Large.nodeSix k)) ∧
      Large.IsP t.2 (∏ k ∈ (range n.val).erase i.val, ((i.val : Large.Fp) - k))) ?_ ?_
  · refine index_loop _ (fun j (t : large.Six × U64) => Large.IsSix t.1 (∏ k ∈ (range j).erase i.val, (z - Large.nodeSix k)) ∧
      Large.IsP t.2 (∏ k ∈ (range j).erase i.val, ((i.val : Large.Fp) - k))) _ _ _ _ (by simp)
      ⟨by simpa [Large.inSix_one] using h1, by simpa using Large.isP_one⟩ ?_ ?_
    · rintro m it it' ⟨u, v⟩ hm e ⟨hu, hv⟩
      simp only [check.large.weight_loop.body, e, bind_tc_ok, erase_succ]
      show (if _ then _ else _) ⦃ _ ⦄
      split <;> rename_i c
      · have ne : m.val ≠ i.val := by scalar_tac
        simp only [lift, bind_tc_ok]
        refine spec_bind (embed_small m (by omega)) fun s hs => spec_bind (Large.minusSix a s ha hs) fun s1 h1 =>
          spec_bind (Large.timesSix u s1 hu h1) fun u' hu' => ?_
        refine spec_bind (Large.subP _ _ (Large.isP_of_val (usize_cast_u64 i) (by omega)) (Large.isP_of_val (usize_cast_u64 m) (by omega))) fun d hd => ?_
        exact spec_bind (Large.mulP v d hv hd) fun v' hv' => (spec_ok _).2 ⟨_, rfl, by rwa [if_pos ne], by rwa [if_pos ne]⟩
      · have ne : ¬ m.val ≠ i.val := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, by rwa [if_neg ne, mul_one], by rwa [if_neg ne, mul_one]⟩
    · rintro it it' ⟨u, v⟩ e h
      simp only [check.large.weight_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    refine spec_bind (Large.inverseP_spec v hv.1) fun w hw => spec_mono (Large.scaleSix u w hu hw) fun r hr => ?_
    rwa [show Large.resP v = _ from hv.2, lag_eq hn hi] at hr
theorem basis_spec (n : Usize) (a : large.Six) (hn : n.val ≤ 15) (ha : Large.RedP a.val) : large.Six.Insts.Seed_engineCheckWhole.basis n a ⦃ r =>
    Sixes r.val ((List.range n.val).map fun j => lag Large.nodeSix n.val j (Large.elSix a)) ⦄ := by
  have := @usize_big
  unfold large.Six.Insts.Seed_engineCheckWhole.basis large.Six.Insts.Seed_engineCheckWhole.basis_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec large.Six) => Grown [] r.val ((List.range k).map fun j => lag Large.nodeSix n.val j (Large.elSix a)))
    _ _ _ _ (by simp) (grown_self _) ?_ ?_
  · intro i it it' r hi e hr
    simp only [large.Six.Insts.Seed_engineCheckWhole.basis_loop.body, e, bind_tc_ok]
    refine spec_bind (weight_spec n i a (Large.isSix_self ha) hn hi) fun s hs => ?_
    exact spec_bind (push_next r s hr hs (by simp; omega)) fun r' h => (spec_ok _).2 ⟨_, rfl, h⟩
  · intro it it' r e hr
    simp only [large.Six.Insts.Seed_engineCheckWhole.basis_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr.sixes⟩

theorem many_split {t a b i l j} (e : Large.manyBelowP t (a + b) i = some (l, j)) :
    ∃ k, Large.manyBelowP t a i = some (l.take a, k) ∧ Large.manyBelowP t b k = some (l.drop a, j) := by
  induction a generalizing i l with
  | zero => exact ⟨i, rfl, by simpa using e⟩
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega] at e
    obtain ⟨x, k, l', rfl, e1, e3⟩ := Large.manyWide_cons e
    obtain ⟨m, h1, h2⟩ := ih e3
    exact ⟨m, by rw [Large.manyBelowP, e1, Option.bind_some, h1]; rfl, h2⟩
theorem sixFrom_take (l : List ℕ) : Large.sixFrom (l.take 6) = Large.sixFrom l := sum_congr rfl fun i hi => by
  simp [List.getElem!_eq_getElem?_getD, mem_range.1 hi]
theorem draws_split {t a b i l j} (e : checkLarge.draw t (a + b) i = some (l, j)) :
    l.length = a + b ∧ ∃ k, checkLarge.draw t a i = some (l.take a, k) ∧ checkLarge.draw t b k = some (l.drop a, j) := by
  obtain ⟨⟨u, j'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  rw [Nat.mul_add] at e1
  obtain ⟨k, h1, h2⟩ := many_split e1
  refine ⟨by simp, k, Option.map_eq_some_iff.2 ⟨_, h1, ?_⟩, Option.map_eq_some_iff.2 ⟨_, h2, ?_⟩⟩ <;> refine Prod.ext ?_ rfl
  · refine List.ext_getElem (by simp) fun c h h' => ?_
    have hc : c < a := by simpa using h
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.drop_take]
    rw [← sixFrom_take, List.take_take, min_eq_left (by omega), sixFrom_take]
  · refine List.ext_getElem (by simp) fun c h h' => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop, List.drop_drop, Nat.mul_add]
theorem draw_many_spec (W : Words64) {t i l j} (st : mldsa.keccak.Stream) (n : Usize) (out : alloc.vec.Vec large.Six) (hn : n.val < 2 ^ 40)
    (ho : out.val.length < 2 ^ 40) (g : Gives st t i) (e : checkLarge.draw t n.val i = some (l, j)) :
    large.Six.Insts.Seed_engineCheckWhole.draw_many st n out ⦃ st' r => Grown out.val r.val l ∧ Gives st' t j ⦄ := by
  have := umax W
  obtain ⟨⟨u, j'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  unfold large.Six.Insts.Seed_engineCheckWhole.draw_many large.Six.Insts.Seed_engineCheckWhole.draw_many_loop
  refine index_loop _ (fun k (z : mldsa.keccak.Stream × alloc.vec.Vec large.Six) => ∃ a, Gives z.1 t a ∧
    Large.manyBelowP t (6 * (n.val - k)) a = some (u.drop (6 * k), j') ∧
    Grown out.val z.2.val ((List.range k).map fun c => Large.sixFrom (u.drop (6 * c)))) _ _ _ _ (by simp) ⟨i, g, e1, grown_self _⟩ ?_ ?_
  · rintro k it it' ⟨s, r⟩ hk e ⟨a, h1, h2, h3⟩
    simp only [large.Six.Insts.Seed_engineCheckWhole.draw_many_loop.body, e, bind_tc_ok]
    rw [show 6 * (n.val - k.val) = 6 + 6 * (n.val - (k.val + 1)) by omega] at h2
    obtain ⟨b, g1, g2⟩ := many_split h2
    refine spec_bind (Large.drawSix s h1 g1) ?_
    rintro ⟨x, s'⟩ ⟨hx, g'⟩
    rw [sixFrom_take] at hx
    refine spec_bind (push_next r x h3 hx (by omega)) fun r' h => (spec_ok _).2 ⟨_, rfl, b, g', ?_, h⟩
    rwa [List.drop_drop] at g2
  · rintro it it' ⟨s, r⟩ e ⟨a, h1, h2, h3⟩
    simp only [large.Six.Insts.Seed_engineCheckWhole.draw_many_loop.body, e, bind_tc_ok]
    rw [Nat.sub_self] at h2
    exact (spec_ok _).2 ⟨_, rfl, h3, (Prod.mk.inj (Option.some.inj h2)).2 ▸ h1⟩

theorem dot_spec (a b : Slice large.Six) (ha : ∀ x ∈ a.val, Red6 x) (hb : ∀ x ∈ b.val, Red6 x) (h : a.val.length = b.val.length) :
    large.Six.Insts.Seed_engineCheckWhole.dot a b ⦃ r => Large.IsSix r (dot (a.val.map Large.elSix) (b.val.map Large.elSix)) ⦄ := by
  unfold large.Six.Insts.Seed_engineCheckWhole.dot large.Six.Insts.Seed_engineCheckWhole.dot_loop
  refine spec_bind Large.defaultSix_spec fun z hz => ?_
  refine index_loop _ (fun k r => Large.IsSix r (∑ i ∈ range k, (a.val.map Large.elSix).getD i 0 * (b.val.map Large.elSix).getD i 0)) _ _ _ _ (by simp)
    (by simpa using hz) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < a.val.length := by simpa using hi
    simp only [large.Six.Insts.Seed_engineCheckWhole.dot_loop.body, e, bind_tc_ok, sum_range_succ]
    refine spec_bind (slice_is (are_self (el := Large.elSix) ha) i hi) fun u hu =>
      spec_bind (slice_is (are_self (el := Large.elSix) hb) i (h ▸ hi)) fun v hv => ?_
    exact spec_bind (Large.timesSix u v hu hv) fun p hp => spec_bind (Large.plusSix r p hr hp) fun r' h => (spec_ok _).2 ⟨_, rfl, h⟩
  · intro it it' r e hr
    simp only [large.Six.Insts.Seed_engineCheckWhole.dot_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [dot_getD _ _ (n := a.len.val) (by simp)]

theorem mixed_spec (x w : Slice large.Six) (size i : Usize) {y : List Large.Six} (hx : Sixes x.val y) (hw : ∀ a ∈ w.val, Red6 a)
    (hl : (w.val.length - 1) * size.val + i.val < x.val.length) : check.large.mixed x w size i ⦃ r =>
      Large.IsSix r (∑ m ∈ range w.val.length, (w.val.map Large.elSix).getD m 0 * y.getD (m * size.val + i.val) 0) ⦄ := by
  have lw : w.len.val = w.val.length := by simp
  have := x.property
  unfold check.large.mixed check.large.mixed_loop
  refine spec_bind Large.defaultSix_spec fun s hs => ?_
  refine index_loop _ (fun k t => Large.IsSix t (∑ m ∈ range k, (w.val.map Large.elSix).getD m 0 * y.getD (m * size.val + i.val) 0))
    _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
  · intro m it it' t hm e ht
    have hm : m.val < w.val.length := lw ▸ hm
    have : m.val * size.val ≤ (w.val.length - 1) * size.val := Nat.mul_le_mul_right _ (by omega)
    simp only [check.large.mixed_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (slice_is hx i2 (by omega)) fun f hf => spec_bind (slice_is (are_self (el := Large.elSix) hw) m hm) fun u hu => ?_
    refine spec_bind (Large.timesSix f u hf hu) fun p hp => spec_bind (Large.plusSix t p ht hp) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [sum_range_succ, ← e1, ← e2, mul_comm ((w.val.map Large.elSix).getD _ 0)]
  · intro it it' t e ht
    simp only [check.large.mixed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lw ▸ ht⟩
theorem mix_spec (v w : Slice large.Six) (size count : Usize) (hv : ∀ a ∈ v.val, Red6 a) (hw : ∀ a ∈ w.val, Red6 a)
    (hl : (w.val.length - 1) * size.val + count.val ≤ v.val.length) : large.Six.Insts.Seed_engineCheckWhole.mix v w size count ⦃ r =>
      Sixes r.val (mixed (v.val.map Large.elSix) (w.val.map Large.elSix) size.val count.val) ⦄ := by
  unfold large.Six.Insts.Seed_engineCheckWhole.mix large.Six.Insts.Seed_engineCheckWhole.mix_loop
  refine index_loop _ (fun k (x : Slice large.Six) => Sixes x.val (mixed (v.val.map Large.elSix) (w.val.map Large.elSix) size.val k))
    _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨hv, List.ext_getElem (by simp [mixed]) fun i _ _ => by simp [mixed]⟩
  · rintro i it it' x hi e hx
    have lx : x.val.length = v.val.length := by simpa [mixed] using hx.length
    have same : ∀ j, i.val ≤ j → (mixed (v.val.map Large.elSix) (w.val.map Large.elSix) size.val i.val).getD j 0 =
        (v.val.map Large.elSix).getD j 0 := fun j hj => by
      by_cases c : j < v.val.length
      · simp [mixed, List.getD_eq_getElem?_getD, c, Nat.not_lt.2 hj]
      · rw [getD_past (by simp [mixed]; omega), getD_past (by simp; omega)]
    simp only [large.Six.Insts.Seed_engineCheckWhole.mix_loop.body, e, bind_tc_ok]
    refine spec_bind (mixed_spec x w size i hx hw (by omega)) fun f hf => ?_
    rw [sum_congr rfl fun m _ => by rw [same _ (Nat.le_add_left ..)]] at hf
    have : 0 ≤ (w.val.length - 1) * size.val := Nat.zero_le _
    refine spec_bind (Slice.update_spec x i f (by show _ < x.val.length; omega)) fun y ey => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := hx.set (c := f) hf i.val
    rw [ey, Slice.set_val_eq]
    convert this using 1
    refine List.ext_getElem (by simp [mixed]) fun j _ _ => ?_
    simp only [mixed, List.getElem_mapIdx, List.getElem_set, List.length_map]
    by_cases c : i.val = j
    · subst c; simp
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [large.Six.Insts.Seed_engineCheckWhole.mix_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

theorem of_spec {m planes count d v} (h : IsVec m planes .Large6 count d v) (t : v.There) :
    store.Data.large d ⦃ r => Sixes r.val v.large6s ∧ r.val.length = count ⦄ := by
  obtain ⟨a, b, c⟩ := h.largeOf
  exact spec_mono (large_spec d) fun r e => e ▸ ⟨⟨b, a⟩, c t⟩

theorem wholeLarge (W : Words64) : WholeLaws checkLarge Red6 Large.elSix large.Six.Insts.Seed_engineCheckWhole where
  clone _ := rfl
  clone' _ := rfl
  zero := ⟨_, Large.defaultSix_eq, Large.isSix_zero⟩
  plus := Large.plusSix_spec
  minus := Large.minusSix_spec
  times := Large.timesSix_spec
  draw st _ _ n out _ _ := draw_many_spec W st n out
  draws _ _ _ _ _ _ := draws_split
  none _ _ := rfl
  nodes := ⟨Large.nodes_Six, Nat.cast_one⟩
  node := node_spec
  is_node := is_node_spec
  basis := basis_spec
  dot := dot_spec
  of _ _ _ _ _ := of_spec
  wrap _ _ v hv _ := (spec_ok _).2 ⟨rfl, rfl, hv, rfl⟩
  mix v w size count hv hw _ _ _ := mix_spec v w size count hv hw

end Refine.SeedEngine.Batch.Check.Proof.Big
