import Refine.Frazil.Proof.List.Seeds.Defs
/-! # One pass over the seeds of a batch -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)

/-- The block, the slot and the owner of a wanted value. -/
abbrev Spot := ℕ × ℕ × ℕ
def spot (w : sources.Want) : Spot := (w.block.val, w.slot.val, w.owner.val)
def kSpots (all : List ℕ) (y slot : ℕ) : List Spot := all.flatMap fun l => [(seedAt y l, slot, 2 ^ l), (seedAt y l + 2, slot, 2 ^ l)]
def pSpots (G : List ℕ) (y : ℕ) (first : Prop) : List Spot :=
  G.map (fun g => (keeperBlindAt y g, 0, 0)) ++ if first then G.map fun g => (keeperKeyAt y g, 0, 2 ^ g) else []

theorem flat_split {α β : Type} (f : α → List β) (T : List α) {k : ℕ} (h : k < T.length) :
    T.flatMap f = (T.take k).flatMap f ++ (f T[k] ++ (T.drop (k + 1)).flatMap f) := by
  conv_lhs => rw [← List.take_append_drop k T, List.drop_eq_getElem_cons h]
  rw [List.flatMap_append, List.flatMap_cons]
theorem flat_length {α β : Type} (f : α → List β) (n : ℕ) (h : ∀ a, (f a).length = n) (T : List α) : (T.flatMap f).length = n * T.length := by
  induction T with
  | nil => rfl
  | cons a b ih => simp only [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; ring
theorem kSpots_length (all : List ℕ) (y slot : ℕ) : (kSpots all y slot).length = 2 * all.length := flat_length _ 2 (fun _ => rfl) _
theorem pSpots_length (G : List ℕ) (y : ℕ) (first : Prop) : (pSpots G y first).length = G.length * (1 + if first then 1 else 0) := by
  unfold pSpots; split <;> simp; ring
theorem nats_take_succ {l : List Usize} {i : ℕ} (h : i < l.length) : (nats l).take (i + 1) = (nats l).take i ++ [l[i].val] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]; simp [nats]

variable [X : Ext]
theorem kitAt_spec (W : Words64) (y : Usize) (h : y.val < 2 ^ 20) : sources.kit y ⦃ r => r.val = kitAt y.val ⦄ := by
  have hu := umax W
  have hw : System.Platform.numBits = 64 := W
  unfold sources.kit
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ 20 := by rw [hi]; simp [Usize.size, Usize.numBits, hw]
  step as ⟨a, ha⟩
  have r : sources.ROOM.val = 4352 := by simp [sources.ROOM]
  step as ⟨b, hb⟩
  rw [hb, ha, hi, r, kitAt]
theorem kitAt_lt {y : ℕ} (h : y < 2 ^ 20) : kitAt y < 2 ^ 34 := by unfold kitAt; omega
theorem seedAt_spec (W : Words64) (y i : Usize) (h : y.val < 2 ^ 20) (hi : i.val < 32) : sources.seed y i ⦃ r => r.val = seedAt y.val i.val ⦄ := by
  have hu := umax W
  have := kitAt_lt h
  unfold sources.seed
  step with kitAt_spec W y h as ⟨a, ha⟩
  step*
  unfold seedAt; omega
theorem keeperKeyAt_spec (W : Words64) (y i : Usize) (h : y.val < 2 ^ 20) (hi : i.val < 32) :
    sources.keeper_key y i ⦃ r => r.val = keeperKeyAt y.val i.val ⦄ := by
  have hu := umax W
  have := kitAt_lt h
  unfold sources.keeper_key
  step with kitAt_spec W y h as ⟨a, ha⟩
  step*
  unfold keeperKeyAt; omega
theorem keeperBlindAt_spec (W : Words64) (y i : Usize) (h : y.val < 2 ^ 20) (hi : i.val < 32) :
    sources.keeper_blind y i ⦃ r => r.val = keeperBlindAt y.val i.val ⦄ := by
  have hu := umax W
  have := kitAt_lt h
  unfold sources.keeper_blind
  step with kitAt_spec W y h as ⟨a, ha⟩
  step*
  unfold keeperBlindAt; omega
theorem bit_spec (i : Usize) (h : i.val < 32) : (1#u32 <<< i : Result U32) ⦃ r => r.val = 2 ^ i.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq]
  simp only [UScalar.ofNatCore_val_eq, one_mul, U32.size, U32.numBits, UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)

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
      simp only [Pass.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Shelf.slice_index_eq _ _ hk]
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
      simp only [Pass.add_loop1.body, e, bind_tc_ok, uncurry_apply_pair, Shelf.slice_index_eq _ _ hk']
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
      simp only [Pass.add_loop2.body, e, bind_tc_ok, uncurry_apply_pair, Shelf.slice_index_eq _ _ hk']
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

theorem copy_eq {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (s : Slice T) :
    alloc.slice.Slice.to_vec inst s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec inst s fun x _ => h x)
  simp [e]

theorem take_spec (W : Words64) (x : Seeds) (p : Profile) (d : sources.Expanded) (rank k n : Usize) (first : Bool) (hf : late p < 32)
    (h1 : 2 * p.t.val * (k.val + 1) ≤ d.k.val.length) (h2 : 2 * (p.t.val * k.val + rank.val) + 2 ≤ d.own_k.val.length)
    (ht : p.t.val < 32) (hk : k.val < 2 ^ 20) (h3 : n.val + (late p + 1) * (1 + first.toNat) ≤ d.p.val.length)
    (h4 : d.own_p.val.length = d.p.val.length) : Seeds.take x p d rank (k, n, first) ⦃ len r =>
      len.val = (late p + 1) * (1 + first.toNat) ∧ r.points.val = (d.k.val.drop (2 * p.t.val * k.val)).take (2 * p.t.val) ∧
      r.own.val = (d.own_k.val.drop (2 * (p.t.val * k.val + rank.val))).take 2 ∧ r.blinds.val = (d.p.val.drop n.val).take len.val ∧
      (first → rank.val ≤ late p → d.own_p.val[n.val + late p + 1 + rank.val]? = some r.own_key) ⦄ := by
  have hu := umax W
  have l1 := d.k.property
  have l2 := d.own_k.property
  have l3 := d.p.property
  have hb : first.toNat ≤ 1 := by cases first <;> simp
  have hm : (late p + 1) * (1 + first.toNat) ≤ 64 := by nlinarith
  have e1 : 2 * p.t.val * (k.val + 1) = 2 * p.t.val * k.val + 2 * p.t.val := by ring
  have e2 : 2 * (p.t.val * k.val) = 2 * p.t.val * k.val := by ring
  unfold Seeds.take
  have hl := lateWord_val p
  simp only [lift, late_run, bind_tc_ok, uncurry_apply_pair]
  have hc : (UScalar.cast_fromBool .Usize first).val = first.toNat := by cases first <;> simp
  step as ⟨i, hi⟩
  step as ⟨i2, hi2⟩
  have : i.val * i2.val ≤ Usize.max := by rw [hi, hi2, hc, hl]; omega
  step as ⟨len, hlen⟩
  have hlen : len.val = (late p + 1) * (1 + first.toNat) := by rw [hlen, hi, hi2, hc, hl]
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
      have c' : rank.val ≤ late p := by scalar_tac
      subst c
      simp only [Bool.toNat_true] at h3 hm
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      have hc' : c.val < d.own_p.val.length := by omega
      simp only [Shelf.index_eq' _ _ hc', bind_tc_ok]
      exact (spec_ok _).2 ⟨hlen, a1, a2, a3, fun _ => by rw [← hl, ← ha, ← hb, ← hc, List.getElem?_eq_getElem hc']⟩
    · rename_i c c'
      exact (spec_ok _).2 ⟨hlen, a1, a2, a3, fun _ h => absurd (by scalar_tac) c'⟩
  · rename_i c
    exact (spec_ok _).2 ⟨hlen, a1, a2, a3, fun h => absurd h c⟩

end Refine.Frazil.Proof.Lists
