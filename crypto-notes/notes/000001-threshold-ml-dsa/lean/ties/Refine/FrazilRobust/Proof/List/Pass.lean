import Refine.FrazilRobust.Proof.List.Base
/-! # What one pass over the seeds asks for, and what a position takes -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.list (Seeds Pass)
open Refine.Frazil.Proof.Lists (Spot spot kSpots pSpots flat_split flat_length kSpots_length pSpots_length nats_take_succ kitAt_lt seedAt_spec
  keeperKeyAt_spec keeperBlindAt_spec bit_spec slice_mid own_pair isSix_at elK_at)

variable [X : Ext]
theorem add_spec (W : Words64) (x : Pass) (all : Slice Usize) (keepers i index slot : Usize) (ha : ∀ a ∈ all.val, a.val < 32)
    (hl : all.val.length ≤ 32) (hk : keepers.val ≤ all.val.length) (hy : index.val < 2 ^ 20) (h1 : x.over_k.val.length < 2 ^ 20)
    (h2 : x.over_p.val.length < 2 ^ 20) (h3 : x.these.val.length < 2 ^ 20) : Pass.add x all keepers i (index, slot) ⦃ r =>
      r.over_k.val.map spot = x.over_k.val.map spot ++ kSpots (nats all.val) index.val slot.val ∧
      r.over_p.val.map spot = x.over_p.val.map spot ++ pSpots ((nats all.val).take keepers.val) index.val (i.val = 0) ∧
      r.these.val = x.these.val ++ [i] ⦄ := by
  have hu := umax W
  unfold Pass.add Pass.add_loop0 Pass.add_loop1 Pass.add_loop2
  refine spec_bind (Pₘ := fun r : Pass => r.over_k.val.map spot = x.over_k.val.map spot ++ kSpots (nats all.val) index.val slot.val ∧
    r.over_p = x.over_p ∧ r.these = x.these) ?_ fun a ⟨a1, a2, a3⟩ => ?_
  · refine index_loop _ (fun k (r : Pass) => r.over_k.val.map spot = x.over_k.val.map spot ++ kSpots ((nats all.val).take k) index.val slot.val ∧
      r.over_p = x.over_p ∧ r.these = x.these) _ _ _ _ (by simp) ⟨by simp [kSpots], rfl, rfl⟩ ?_ ?_
    · rintro k it it' r hk e ⟨e1, e2, e3⟩
      have hk : k.val < all.val.length := by simpa using hk
      have hb := ha _ (List.getElem_mem hk)
      have len := congrArg List.length e1
      simp only [List.length_map, List.length_append, kSpots_length, List.length_take, nats_length] at len
      have := kitAt_lt hy
      simp only [Pass.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hk]
      refine spec_bind (seedAt_spec W _ _ hy hb) fun b eb => spec_bind (bit_spec _ hb) fun o eo => ?_
      have : b.val < 2 ^ 35 := by rw [eb, seedAt]; omega
      step as ⟨v, hv⟩
      step as ⟨c, hc⟩
      have : v.val.length < Usize.max := by rw [hv]; simp; omega
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, ?_, e2, e3⟩
      rw [nats_take_succ hk]
      simp only [hv', hv, List.map_append, e1, kSpots, List.flatMap_append]
      simp [spot, eb, eo, hc]
    · rintro it it' r e h
      simp only [Pass.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
  refine spec_bind (Pₘ := fun r : Pass => r.over_p.val.map spot = x.over_p.val.map spot ++
    ((nats all.val).take keepers.val).map (fun g => (keeperBlindAt index.val g, 0, 0)) ∧ r.over_k = a.over_k ∧ r.these = x.these) ?_
    fun b ⟨b1, b2, b3⟩ => ?_
  · refine index_loop _ (fun k (r : Pass) => r.over_p.val.map spot = x.over_p.val.map spot ++
      ((nats all.val).take k).map (fun g => (keeperBlindAt index.val g, 0, 0)) ∧ r.over_k = a.over_k ∧ r.these = x.these) _ _ _ _ (by simp)
      ⟨by simp [a2], rfl, a3⟩ ?_ ?_
    · rintro k it it' r hk' e ⟨e1, e2, e3⟩
      have hk' : k.val < all.val.length := by omega
      have hb := ha _ (List.getElem_mem hk')
      have len := congrArg List.length e1
      simp only [List.length_map, List.length_append, List.length_take, nats_length] at len
      simp only [Pass.add_loop1.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hk']
      refine spec_bind (keeperBlindAt_spec W _ _ hy hb) fun c ec => ?_
      step as ⟨v, hv⟩
      refine ⟨_, rfl, ?_, e2, e3⟩
      rw [nats_take_succ hk']
      simp only [hv, List.map_append, e1]
      simp [spot, ec]
    · rintro it it' r e h
      simp only [Pass.add_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, h⟩
  refine spec_bind (Pₘ := fun n : Usize => n.val = if i.val = 0 then keepers.val else 0) (by
    by_cases c : i = 0#usize
    · simp [c]
    · have : i.val ≠ 0 := fun e => c (by scalar_tac)
      simp [c, this]) fun n hn => ?_
  have lb := congrArg List.length b1
  simp only [List.length_map, List.length_append, List.length_take, nats_length] at lb
  refine spec_bind (Pₘ := fun r : Pass => r.over_p.val.map spot = b.over_p.val.map spot ++
    ((nats all.val).take n.val).map (fun g => (keeperKeyAt index.val g, 0, 2 ^ g)) ∧ r.over_k = a.over_k ∧ r.these = x.these) ?_
    fun c ⟨c1, c2, c3⟩ => ?_
  · refine index_loop _ (fun k (r : Pass) => r.over_p.val.map spot = b.over_p.val.map spot ++
      ((nats all.val).take k).map (fun g => (keeperKeyAt index.val g, 0, 2 ^ g)) ∧ r.over_k = a.over_k ∧ r.these = x.these) _ _ _ _ (by simp)
      ⟨by simp, b2, b3⟩ ?_ ?_
    · rintro k it it' r hk' e ⟨e1, e2, e3⟩
      have hk' : k.val < all.val.length := by split at hn <;> omega
      have hb := ha _ (List.getElem_mem hk')
      have len := congrArg List.length e1
      simp only [List.length_map, List.length_append, List.length_take, nats_length] at len
      simp only [Pass.add_loop2.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hk']
      refine spec_bind (keeperKeyAt_spec W _ _ hy hb) fun c ec => spec_bind (bit_spec _ hb) fun o eo => ?_
      step as ⟨v, hv⟩
      refine ⟨_, rfl, ?_, e2, e3⟩
      rw [nats_take_succ hk']
      simp only [hv, List.map_append, e1]
      simp [spot, ec, eo]
    · rintro it it' r e h
      simp only [Pass.add_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, h⟩
  have : c.these.val.length < Usize.max := by rw [c3]; omega
  step as ⟨v, hv⟩
  refine ⟨by rw [c2, a1], ?_, by rw [hv, c3]⟩
  rw [c1, b1, hn, pSpots]
  split <;> simp

theorem take_spec (W : Words64) (x : Seeds) (p : Profile) (d : Expanded) (rank k n : Usize) (first : Bool) (hf : p.f.val < 32)
    (h1 : 2 * p.t.val * (k.val + 1) ≤ d.k.val.length) (h2 : 2 * (p.t.val * k.val + rank.val) + 2 ≤ d.own_k.val.length)
    (ht : p.t.val < 32) (hk : k.val < 2 ^ 20) (h3 : n.val + (p.f.val + 1) * (1 + first.toNat) ≤ d.p.val.length)
    (h4 : d.own_p.val.length = d.p.val.length) : Seeds.take x p d rank (k, n, first) ⦃ len r =>
      len.val = (p.f.val + 1) * (1 + first.toNat) ∧ r.points.val = (d.k.val.drop (2 * p.t.val * k.val)).take (2 * p.t.val) ∧
      r.own.val = (d.own_k.val.drop (2 * (p.t.val * k.val + rank.val))).take 2 ∧ r.blinds.val = (d.p.val.drop n.val).take len.val ∧
      (first → rank.val ≤ p.f.val → d.own_p.val[n.val + p.f.val + 1 + rank.val]? = some r.own_key) ⦄ := by
  have hu := umax W
  have l1 := d.k.property
  have l2 := d.own_k.property
  have l3 := d.p.property
  have hb : first.toNat ≤ 1 := by cases first <;> simp
  have hm : (p.f.val + 1) * (1 + first.toNat) ≤ 64 := by nlinarith
  have e1 : 2 * p.t.val * (k.val + 1) = 2 * p.t.val * k.val + 2 * p.t.val := by ring
  have e2 : 2 * (p.t.val * k.val) = 2 * p.t.val * k.val := by ring
  unfold Seeds.take
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  have hc : (UScalar.cast_fromBool .Usize first).val = first.toNat := by cases first <;> simp
  step as ⟨i, hi⟩
  step as ⟨i2, hi2⟩
  have : i.val * i2.val ≤ Usize.max := by rw [hi, hi2, hc]; omega
  step as ⟨len, hlen⟩
  have hlen : len.val = (p.f.val + 1) * (1 + first.toNat) := by rw [hlen, hi, hi2, hc]
  step as ⟨i3, hi3⟩
  have : i3.val * k.val ≤ Usize.max := by rw [hi3]; omega
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have : i5.val * i6.val ≤ Usize.max := by rw [hi5, hi6]; omega
  step as ⟨i7, hi7⟩
  have hi4 : i4.val = 2 * p.t.val * k.val := by rw [hi4, hi3]
  have hi7 : i7.val = 2 * p.t.val * k.val + 2 * p.t.val := by rw [hi7, hi5, hi6, e1]
  step as ⟨s, hs, hs'⟩
  refine spec_bind (copy_eq _ (fun _ => rfl) s) fun v hv => ?_
  simp only [Array.to_slice_mut]
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  step as ⟨s2, hs2, hs2'⟩
  have : 2 ≤ s2.length := by rw [hs2']; show _ ≤ d.own_k.val.length - _; omega
  step as ⟨s3, hs3, hs3'⟩
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ s3 (by simp [hs3'])) fun s4 hs4 => ?_
  step as ⟨i11, hi11⟩
  step as ⟨s5, hs5, hs5'⟩
  refine spec_bind (copy_eq _ (fun _ => rfl) s5) fun v1 hv1 => ?_
  have a1 : v.val = (d.k.val.drop (2 * p.t.val * k.val)).take (2 * p.t.val) := by
    rw [hv, hs, List.slice, hi4, hi7, Nat.add_sub_cancel_left]
  have a2 : (x.own.from_slice s4).val = (d.own_k.val.drop (2 * (p.t.val * k.val + rank.val))).take 2 := by
    rw [Array.from_slice_val _ _ (by rw [hs4]; simpa using hs3'), hs4, hs3, hs2, hi10, hi9, hi8]; simp [List.slice]
  have a3 : v1.val = (d.p.val.drop n.val).take len.val := by rw [hv1, hs5, List.slice, hi11, Nat.add_sub_cancel_left]
  split
  · split
    · rename_i c c'
      have c' : rank.val ≤ p.f.val := by scalar_tac
      subst c
      simp only [Bool.toNat_true] at h3 hm
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      have hc' : c.val < d.own_p.val.length := by omega
      simp only [index_eq' _ _ hc', bind_tc_ok]
      exact (spec_ok _).2 ⟨hlen, a1, a2, a3, fun _ => by rw [← ha, ← hb, ← hc, List.getElem?_eq_getElem hc']⟩
    · rename_i c c'
      exact (spec_ok _).2 ⟨hlen, a1, a2, a3, fun _ h => absurd (by scalar_tac) c'⟩
  · rename_i c
    exact (spec_ok _).2 ⟨hlen, a1, a2, a3, fun h => absurd h c⟩

end Refine.FrazilRobust.Proof.Lists
