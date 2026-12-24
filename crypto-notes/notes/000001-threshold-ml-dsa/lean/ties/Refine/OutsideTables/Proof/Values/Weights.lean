import Refine.OutsideTables.Proof.Values.Base
import Refine.SeedEngine.Proof.Small
import Refine.Frazil.Proof.Profile
/-! # Weights -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open Finset
open _root_.SeedEngine (lag)

theorem mem_setOf {O : List ℕ} {j : ℕ} : (setOf O).testBit j ↔ j ∈ O := by
  rw [setOf, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow, List.mem_toFinset]
theorem setOf_lt {O : List ℕ} {n : ℕ} (h : ∀ a ∈ O, a < n) : setOf O < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    by_contra c
    have := h i (mem_setOf.1 (by simpa using c)); omega
theorem members_setOf {O : List ℕ} (h : ∀ a ∈ O, a < 32) : members (setOf O) = O.toFinset := by
  ext j; rw [mem_members, mem_setOf, List.mem_toFinset]; exact ⟨And.right, fun c => ⟨h j c, c⟩⟩
theorem prod_take {R α : Type} [CommRing R] (g : α → R) (l : List α) {i : ℕ} (hi : i < l.length) :
    ((l.take (i + 1)).map g).prod = ((l.take i).map g).prod * g l[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, List.prod_append]; simp
theorem phi_at (W : Words64) (U : U32) (j s : Usize) (hj : j.val < 32) (hs : s.val ≤ 32) :
    streams.phi U j s ⦃ r => IsP r (phi pointP (-(s.val : Fp)) U.val j.val) ⦄ := by
  have M := umax W
  unfold streams.phi streams.phi_loop
  refine spec_bind (Frazil.Proof.rising_spec U) fun l hl => ?_
  have small : ∀ i (h : i < l.val.length), l.val[i].val < 32 := fun i h => by
    have : l.val[i].val ∈ Frazil.rising U.val := hl ▸ List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩
    exact List.mem_range.1 (List.mem_filter.1 this).1
  refine spec_bind (index_loop _ (fun k (x : U64 × U64) => IsP x.1 (((nats l.val).take k).map fun u : ℕ => (u : Fp) - j.val).prod ∧
      IsP x.2 (((nats l.val).take k).map fun u => ((u + 1 + s.val : ℕ) : Fp)).prod)
    (fun x : U64 × U64 => IsP x.1 ((nats l.val).map fun u : ℕ => (u : Fp) - j.val).prod ∧
      IsP x.2 ((nats l.val).map fun u => ((u + 1 + s.val : ℕ) : Fp)).prod) _ _ _ (by simp) ⟨isP_one, isP_one⟩ ?_ ?_) ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨ha, hb⟩
    have hi : i.val < l.val.length := by simpa using hi
    have := small _ hi
    simp only [streams.phi_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨u, eu⟩
    refine spec_bind (subP _ _ (isP_small (usize_cast_u64 u) (by rw [eu]; omega)) (isP_small (usize_cast_u64 j) (by omega))) fun d hd => ?_
    refine spec_bind (mulP _ _ ha hd) fun a' ha' => ?_
    step as ⟨u', eu'⟩
    step as ⟨v, ev⟩
    step as ⟨w, ew⟩
    refine spec_bind (mulP _ _ hb (isP_small (usize_cast_u64 w) (by rw [ew, ev, eu']; omega))) fun b' hb' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [prod_take _ _ (by simpa using hi), prod_take _ _ (by simpa using hi)]
    simp only [nats, List.getElem_map]
    exact ⟨eu ▸ ha', by rwa [ew, ev, eu'] at hb'⟩
  · rintro it it' ⟨a, b⟩ e h
    simp only [streams.phi_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ← nats_length, List.take_length] using h⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  refine spec_bind (inverseP b hb) fun i hi => spec_mono (mulP _ _ ha hi) fun r hr => ?_
  convert hr using 1
  have nd : (Frazil.rising U.val).Nodup := List.nodup_range.filter _
  rw [hl, ← List.prod_toFinset _ nd, ← List.prod_toFinset _ nd, phi, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr (by ext; simp [Frazil.rising, members]) fun u _ => ?_
  rw [Ring.inverse_eq_inv', ← neg_mul_neg, ← inv_neg, pointP, pointP]; push_cast; congr 2 <;> ring

variable (W : Words64) {p : Profile} (h : Row p)
include h
theorem inner_n : p.inner.n.val = p.m.val ∧ p.inner.f.val = p.h.val := by have := h.base.2.2.2; simp [nats] at this; omega
theorem room_E : Degree (deg p.inner) ∧ p.m.val + p.inner.slots.val - 1 < 2 ^ deg p.inner := (inner_n h).1 ▸ h.base.1.toTabled.degree
include W
theorem weight_at (U : U32) (a s : Usize) {O} (ha : a.val < p.m.val) (hs : s.val < slots p) (e : U.val = setOf O) (hO : ∀ l ∈ O, l < p.m.val) :
    streams.weight p U a s ⦃ r => IsWeight r (weightAt p O a.val s.val) ⦄ := by
  have z := sizes h; have k := inner_slots W h; have d := (room_E h).2
  unfold streams.weight
  refine spec_bind (Frazil.Proof.small_spec h.base.1) fun E hE => ?_
  step as ⟨i, ei, _⟩
  have ei' : i.val = 2 ^ a.val := by
    rw [ei, Nat.shiftLeft_eq, U32.size, U32.numBits]
    simpa using Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two (by omega : a.val < 32))
  simp only [lift, bind_tc_ok]
  refine spec_bind (phi_at W _ a s (by omega) (by omega)) fun f hf => spec_bind (inverseP f hf) fun r hr => ?_
  refine spec_bind (Frazil.Proof.slot_spec s h.base.1 (by omega)) fun t ht => ?_
  refine spec_bind (lagrange_atE_spec p.m.val E U a t hE ht.2 (by omega) (e ▸ setOf_lt hO) ha (by omega)) fun w hw => ?_
  refine spec_bind (embedK_spec E w hE hw) fun y hy => (spec_ok _).2 ⟨?_, by rw [e] at hy; exact hy⟩
  show IsP r (weight pointP _ (setOf O) _)
  convert hr using 1
  rw [← e, phi, weight, Residue.members_without U (by omega) ei', ← prod_inv_distrib]
  refine prod_congr rfl fun u _ => ?_
  rw [Ring.inverse_eq_inv', mul_inv, inv_inv, mul_comm]
theorem indicator_at (s a : Usize) (ha : a.val < p.m.val) (hs : s.val < slots p) :
    streams.indicator p s a ⦃ r => IsWeight r (indicator p s.val a.val) ⦄ := by
  have z := sizes h; have k := inner_slots W h; have d := (room_E h).2; have M := umax W
  unfold streams.indicator streams.indicator_loop
  refine spec_bind (Frazil.Proof.small_spec h.base.1) fun E hE => spec_bind (slots_spec W h) fun n hn => ?_
  let m := deg p.inner
  let I (k : ℕ) (x : Array U64 2#usize × Array U8 2#usize) : Prop := ∃ x0 x1 y0 y1, x.1.val = [x0, x1] ∧ x.2.val = [y0, y1] ∧
    IsP x0 (∏ t ∈ (range k).erase s.val, (pointP a.val - -(t : Fp))) ∧ IsP x1 (∏ t ∈ (range k).erase s.val, (-(s.val : Fp) - -(t : Fp))) ∧
    IsE m y0 (∏ t ∈ (range k).erase s.val, (pointE m a.val - slotK p.inner t)) ∧
    IsE m y1 (∏ t ∈ (range k).erase s.val, (slotK p.inner s.val - slotK p.inner t))
  refine spec_bind (index_loop _ I (I n.val) _ _ _ (by simp)
    ⟨_, _, _, _, rfl, rfl, isP_one, isP_one, isE_one hE.1, isE_one hE.1⟩ ?_ ?_) ?_
  · rintro t it it' ⟨x, y⟩ ht e ⟨x0, x1, y0, y1, ex, ey, a0, a1, b0, b1⟩
    dsimp only at ex ey
    simp only [streams.indicator_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    split <;> rename_i c
    · have ne : t.val ≠ s.val := by scalar_tac
      have st : ∀ {R : Type} [CommRing R] (f : ℕ → R), ∏ u ∈ (range (t.val + 1)).erase s.val, f u = (∏ u ∈ (range t.val).erase s.val, f u) * f t.val :=
        fun f => by rw [range_add_one, erase_insert_of_ne ne, prod_insert (by simp), mul_comm]
      step as ⟨u0, e0⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      simp only [ex, List.getElem_cons_zero] at e0
      refine spec_bind (mulP _ _ (e0 ▸ a0) (isP_small (usize_cast_u64 i2) (by omega))) fun v0 h0 => ?_
      step as ⟨u1, e1'⟩
      simp only [ex, List.getElem_cons_succ, List.getElem_cons_zero] at e1'
      refine spec_bind (subP _ _ (isP_small (usize_cast_u64 t) (by omega)) (isP_small (usize_cast_u64 s) (by omega))) fun g hg => ?_
      refine spec_bind (mulP _ _ (e1' ▸ a1) hg) fun v1 h1 => ?_
      step as ⟨w0, f0⟩
      simp only [ey, List.getElem_cons_zero] at f0
      have ca : (UScalar.cast .U8 a).val = a.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
      step as ⟨pt, ept⟩
      refine spec_bind (Frazil.Proof.slot_spec t h.base.1 (by omega)) fun q hq => ?_
      refine spec_bind (mulE_spec E _ _ hE (f0 ▸ b0) ((isE_point (n := p.m.val) (u := a.val) (by omega) ha (by omega)).xor hq.2)) fun z0 g0 => ?_
      step as ⟨w1, f1⟩
      simp only [ey, List.getElem_cons_succ, List.getElem_cons_zero] at f1
      refine spec_bind (Frazil.Proof.slot_spec s h.base.1 (by omega)) fun q' hq' => ?_
      refine spec_bind (Frazil.Proof.slot_spec t h.base.1 (by omega)) fun q'' hq'' => ?_
      refine spec_bind (mulE_spec E _ _ hE (f1 ▸ b1) (hq'.2.xor hq''.2)) fun z1 g1 => (spec_ok _).2 ⟨_, rfl, v0, v1, z0, z1, rfl, rfl, ?_⟩
      simp only [st, CharTwo.sub_eq_add (R := K)] at *
      refine ⟨?_, ?_, g0, g1⟩
      · convert h0 using 2; rw [e2, e1, pointP]; push_cast; ring
      · convert h1 using 2; ring
    · have : t.val = s.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, x0, x1, y0, y1, ex, ey, ?_⟩
      rw [range_add_one, this, erase_insert (by simp)]
      rw [this, erase_eq_of_notMem (by simp)] at a0 a1 b0 b1
      exact ⟨a0, a1, b0, b1⟩
  · rintro it it' ⟨x, y⟩ e hI
    simp only [streams.indicator_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  rintro ⟨x, y⟩ ⟨x0, x1, y0, y1, ex, ey, a0, a1, b0, b1⟩
  dsimp only at ex ey
  simp only [uncurry_apply_pair]
  step as ⟨u0, e0⟩
  step as ⟨u1, e1⟩
  simp only [ex, List.getElem_cons_succ, List.getElem_cons_zero] at e0 e1
  refine spec_bind (inverseP _ (e1 ▸ a1)) fun i hi => spec_bind (mulP _ _ (e0 ▸ a0) hi) fun r hr => ?_
  step as ⟨w0, f0⟩
  step as ⟨w1, f1⟩
  simp only [ey, List.getElem_cons_succ, List.getElem_cons_zero] at f0 f1
  refine spec_bind (inverseE_spec E _ hE (f1 ▸ b1)) fun j hj => spec_bind (mulE_spec E _ _ hE (f0 ▸ b0) hj) fun w hw => ?_
  refine spec_bind (embedK_spec E w hE hw) fun y hy => (spec_ok _).2 ⟨?_, ?_⟩
  · simp only [indicator, scalar, lag, prod_mul_distrib, ← inverse_prod, ← hn]
    rwa [Ring.inverse_eq_inv']
  · simp only [indicator, scalar, lag, prod_mul_distrib, ← inverse_prod, ← hn]
    exact hy
omit h W in
theorem weights_all : Weights := fun W => ⟨phi_at W, fun _ h a s ha hs => ⟨indicator_at W h s a ha hs, fun U _ => weight_at W h U a s ha hs⟩⟩

end Refine.OutsideTables.Proof
