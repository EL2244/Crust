import Refine.GlazeJoined.Proof.Coord.Start
import Refine.GlazeJoined.Proof.Coord.Finish
import Refine.Glaze.Proof.Combine
/-! # Combine -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze (Vec Ints Small unpack nats_get list_set_get setOf ip_get!)
open Mldsa (par intProduct)
namespace Coord

theorem add_response_spec (w64 : Words64) (acc : Slice I64) (b : Slice U8) (n : ℕ) (hn : acc.val.length = n ∧ n < 2 ^ 32 ∧ 8 ∣ n * 20) (hb : b.length < 2 ^ 56)
    (B : ℤ) (hB : B < 2 ^ 40) (ha : ∀ i < n, 0 ≤ acc.val[i]!.val ∧ acc.val[i]!.val ≤ B) : coordinator.add_response acc b ⦃ r s => s.val.length = n ∧
      (∀ i < n, 0 ≤ s.val[i]!.val ∧ s.val[i]!.val ≤ B + 2 ^ 20) ∧ (r = true ↔ ∃ v ∈ unpack 20 n (bytes b.val), ∀ y ∈ v, y < 1048573) ∧
      ∀ v ∈ unpack 20 n (bytes b.val), ∀ i < n, s.val[i]!.val = acc.val[i]!.val + (v[i]! : ℕ) ⦄ := by
  have w : wire.RESPONSE_BITS.val = 20 := by simp [wire.RESPONSE_BITS]
  have p : rows.RESPONSE_PRIME.val = 1048573 := by simp [rows.RESPONSE_PRIME]
  have ln : acc.len.val = n := hn.1
  unfold coordinator.add_response
  step with unpack_bits_spec w64 b wire.RESPONSE_BITS (by omega) acc.len (by rw [w, ln]; exact hn.2) hb as ⟨o, ho⟩
  rw [w, ln] at ho
  rw [← ho]
  cases o with
  | none => exact (spec_ok _).2 ⟨hn.1, fun i hi => by have := ha i hi; omega, by simp, by simp⟩
  | some v =>
    obtain ⟨lv, bv⟩ := unpack_good ho.symm
    have bv' (i : ℕ) (hi : i < n) : (nats v.val)[i]! < 2 ^ 20 := bv _ (getElem!_pos (nats v.val) i (by rw [lv]; exact hi) ▸ List.getElem_mem _)
    have lv' : v.val.length = n := by simpa using lv
    refine spec_mono (show _ ⦃ (r : Bool × Slice I64) => r.2.val.length = n ∧ (r.1 = true ↔ ∀ i < n, (nats v.val)[i]! < 1048573) ∧
      ∀ i < n, r.2.val[i]!.val = acc.val[i]!.val + ((nats v.val)[i]! : ℕ) ⦄ from ?_) ?_
    · unfold coordinator.add_response_loop
      refine index_loop _ (fun k (s : Slice I64 × Bool) => s.1.val.length = n ∧ (s.2 = true ↔ ∀ i < k, (nats v.val)[i]! < 1048573) ∧ ∀ i < n, s.1.val[i]!.val =
        if i < k then acc.val[i]!.val + ((nats v.val)[i]! : ℕ) else acc.val[i]!.val) _ _ _ _ (by simp) ⟨hn.1, by simp, by simp⟩ ?_ ?_
      · rintro i it it' ⟨s, o⟩ hi e ⟨h1, h2, h3⟩
        have hi : i.val < n := ln ▸ hi
        dsimp only at h1 h2 h3
        simp only [coordinator.add_response_loop.body, e, bind_tc_ok, lift]
        step as ⟨y, ey⟩; step as ⟨y', ey2⟩
        obtain rfl : y' = y := ey2.trans ey.symm
        have ey' : (nats v.val)[i.val]! = y'.val := by rw [nats_get _ (by omega), ey, getElem!_pos]
        have by' := ey' ▸ bv' _ hi
        have c : (UScalar.hcast .I64 y').val = y'.val := by
          rw [UScalar.hcast_val_eq, Int.bmod_def]; simp only [IScalarTy.I64_numBits_eq]; split_ifs <;> omega
        step as ⟨a, ea⟩
        have ea' : a.val = acc.val[i.val]!.val := by rw [ea, ← getElem!_pos s.val _ (by omega), h3 _ hi, if_neg (by omega)]
        have := ha _ hi
        step as ⟨t, et⟩; step as ⟨s1, es⟩
        refine ⟨_, rfl, by rw [es]; simpa using h1, ?_, fun j hj => ?_⟩ <;> dsimp only
        · rw [Bool.and_eq_true, h2, decide_eq_true_eq, Nat.forall_lt_succ_right, ey']
          exact and_congr_right fun _ => by scalar_tac
        · rw [es, Slice.set_val_eq, list_set_get _ _ _ _ (by omega)]
          split
          · rename_i k; rw [k, if_pos (by omega), et, ea', c, ey']
          · rw [h3 j hj]; exact if_congr (by omega) rfl rfl
      · rintro it it' ⟨s, o⟩ e ⟨h1, h2, h3⟩
        simp only [coordinator.add_response_loop.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, h1, ln ▸ h2, fun i hi => by rw [h3 i hi, if_pos (ln ▸ hi)]⟩
    · rintro ⟨r, s⟩ ⟨h1, h2, h3⟩
      refine ⟨h1, fun i hi => by have := ha i hi; have := bv' i hi; have := h3 i hi; dsimp only at *; omega, h2.trans ?_, by rintro _ ⟨⟩; exact h3⟩
      simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
      refine ⟨fun k y m => ?_, fun k i hi => k _ (getElem!_pos (nats v.val) i (by rw [lv]; exact hi) ▸ List.getElem_mem _)⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      exact getElem!_pos (nats v.val) i hi ▸ k i (lv ▸ hi)
theorem responses_spec (w64 : Words64) (x : Replies) (hx : x.val.length ≤ 25 ∧ ∀ y ∈ x.val, y.length < 2 ^ 32) (n : ℕ) (hn : n < 2 ^ 32 ∧ 8 ∣ n * 20)
    (a : Vec I64) (ha : a.val.length = n ∧ ∀ i < n, a.val[i]!.val = 0) : coordinator.combined_loop0 ⟨0#usize, x.len⟩ x a true ⦃ s r => s.val.length = n ∧
      (r = true ↔ ∃ v ∈ (owned x.val).mapM (unpack 20 n), ∀ u ∈ v, ∀ y ∈ u, y < 1048573) ∧ ∀ i < n, 0 ≤ s.val[i]!.val ∧ s.val[i]!.val < 2 ^ 26 ∧
      ∀ v ∈ (owned x.val).mapM (unpack 20 n), s.val[i]!.val = ((v.map (·[i]!)).sum : ℕ) ⦄ := by
  unfold coordinator.combined_loop0
  refine index_loop _ (fun k (s : Vec I64 × Bool) => s.1.val.length = n ∧ (∀ i < n, 0 ≤ s.1.val[i]!.val ∧ s.1.val[i]!.val ≤ k * 2 ^ 20) ∧
    (s.2 = true ↔ ∃ v ∈ ((owned x.val).take k).mapM (unpack 20 n), ∀ u ∈ v, ∀ y ∈ u, y < 1048573) ∧
    ∀ v ∈ ((owned x.val).take k).mapM (unpack 20 n), ∀ i < n, s.1.val[i]!.val = ((v.map (·[i]!)).sum : ℕ)) _ _ _ _ (by simp)
    ⟨ha.1, fun i hi => by rw [ha.2 i hi]; simp, by simp, by rintro _ ⟨⟩ i hi; simpa using ha.2 i hi⟩ ?_ ?_
  · rintro l it it' ⟨s, o⟩ hl e ⟨h1, h2, h3, h4⟩
    have hl : l.val < x.val.length := by simpa using hl
    dsimp only at h1 h2 h3 h4
    simp only [coordinator.combined_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨y, ey⟩
    have hy : y.val.length < 2 ^ 32 := hx.2 y (ey ▸ List.getElem_mem hl)
    step with add_response_spec w64 s.slice y.deref n ⟨h1, hn⟩ (by simp; omega) (l.val * 2 ^ 20) (by omega) h2 as ⟨b, s3, g1, g2, g3, g4⟩
    rw [deref_val, ← text] at g3 g4
    refine ⟨_, rfl, g1, fun i hi => by have := g2 i hi; push_cast; dsimp only [vec_mk_val]; omega, ?_, ?_⟩ <;> dsimp only <;> rw [owned_take _ hl, ← ey, mapM_snoc]
    · rw [Bool.and_eq_true, h3, g3]
      generalize List.mapM (m := Option) _ _ = o1
      cases o1 <;> cases unpack 20 n (text y) <;> simp [or_imp, forall_and]
    · intro v m i hi
      rw [Option.mem_def, Option.bind_eq_some_iff] at m
      obtain ⟨p, m1, m2⟩ := m
      obtain ⟨q, m3, rfl⟩ := Option.map_eq_some_iff.1 m2
      rw [vec_mk_val, g4 q m3 i hi, show s.slice.val = s.val from rfl, h4 p m1 i hi]; simp
  · rintro it it' ⟨s, o⟩ e ⟨h1, h2, h3, h4⟩
    simp only [coordinator.combined_loop0.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [owned])] at h3 h4
    exact (spec_ok _).2 ⟨_, rfl, h1, h3, fun i hi => ⟨(h2 i hi).1, by have := (h2 i hi).2; scalar_tac, fun v m => h4 v m i hi⟩⟩
theorem row_spec (u : Vec Ints) (sum : Vec I64) (z : Vec Ints) (one : U32) (h1 : one.val = 1) (j : Usize) (off : Ints) (l : ℕ) (hl : l ≤ 8)
    (hj : j.val < l) (hu : u.val.length = l ∧ ∀ y ∈ u.val, Small 23 (ip y)) (hs : sum.val.length = l * 256 ∧ ∀ i < l * 256, 0 ≤ sum.val[i]!.val ∧ sum.val[i]!.val < 2 ^ 26)
    (hz : z.val.length = l) (ho : Small 49 (ip off)) : coordinator.combined_loop1_loop0 ⟨0#usize, glaze.ring.N⟩ u sum z one j off ⦃ r => ∃ a : Ints,
      r.val = z.val.set j.val a ∧ ∀ i < 256, a.val[i]!.val = ZMod.valMinAbs (n := 1048573) (sum.val[j.val * 256 + i]!.val - off.val[i]!.val + u.val[j.val]!.val[i]!.val : ℤ) ⦄ := by
  have hN : glaze.ring.N.val = 256 := by simp [glaze.ring.N]
  have := usize_big
  unfold coordinator.combined_loop1_loop0
  refine index_loop _ (fun k (r : Vec Ints) => ∃ a : Ints, r.val = z.val.set j.val a ∧ ∀ i < k, a.val[i]!.val =
    ZMod.valMinAbs (n := 1048573) (sum.val[j.val * 256 + i]!.val - off.val[i]!.val + u.val[j.val]!.val[i]!.val : ℤ)) _ _ _ _ (by simp)
    ⟨z.val[j.val]'(by omega), by simp, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨a, k1, k2⟩
    have hi : i.val < 256 := hN ▸ hi
    have lr : r.val.length = l := by rw [k1]; simpa using hz
    simp only [coordinator.combined_loop1_loop0.body, e, bind_tc_ok]
    step with Mldsa.read_spec off i hi as ⟨o, eo⟩
    have bo := ho.get i.val hi
    rw [← eo] at bo
    step with reduce_signed_spec o (bo.trans (by norm_num)) as ⟨o2, e2⟩
    step with prime_mul_spec o2 one as ⟨o3, e3⟩
    step as ⟨o4, e4⟩
    have e4' : o4.val = o.val % 1048573 := by
      rw [e4, UScalar.hcast_val_eq, Int.bmod_def, e3, h1]; simp only [IScalarTy.I64_numBits_eq]; split_ifs <;> omega
    step as ⟨i4, f4⟩; rw [hN] at f4
    step as ⟨i5, f5⟩; step as ⟨s, es⟩
    have es' : s = sum.val[j.val * 256 + i.val]! := by rw [es, getElem!_pos _ _ (by omega)]; simp only [f5, f4]
    have bs := es' ▸ hs.2 (j.val * 256 + i.val) (by omega)
    step as ⟨t, et⟩; step as ⟨w, ew⟩
    step with Mldsa.read_spec w i hi as ⟨y, ey⟩
    have by' := (hu.2 w (ew ▸ List.getElem_mem _)).get i.val hi
    rw [← ey, abs_lt] at by'
    step as ⟨t2, et2⟩
    step with reduce_signed_spec t2 (by rw [abs_lt]; omega) as ⟨m, em⟩
    step with prime_centre_spec m (by omega) as ⟨c, ec⟩
    step as ⟨a1, back, ha, hback⟩; step as ⟨a2, ea⟩
    refine ⟨_, rfl, a2, by rw [hback, alloc.vec.Vec.set_val_eq, k1, List.set_set], fun i' hi' => ?_⟩
    rw [ea, Array.set_val_eq, list_set_get _ _ _ _ (by simp; omega)]
    split
    · rename_i k
      rw [k, ec, ← es', ← eo, getElem!_pos u.val _ (by omega), ← ew, ← ey, ← Int.cast_natCast, em, et2, et, e4']
      congr 1
      exact (ZMod.intCast_eq_intCast_iff' _ _ 1048573).2 (by push_cast; omega)
    · rw [ha]; simp only [k1, List.getElem_set_self]; exact k2 i' (by omega)
  · intro it it' r e hr
    simp only [coordinator.combined_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hN] at hr⟩

variable [Ext] {g : keys.Group} {A Φ} (h : Made g A Φ)
include h
theorem moved_spec (c : Ints) (hc : Small 1 (ip c)) (j : Usize) (hj : j.val < (par (setOf g.row.core.format)).l) : coordinator.moved g c j ⦃ r =>
    Small 49 (ip r) ∧ ∀ i (hi : i < 256), r.val[i]!.val = (g.centre.map (·.val.map ip)).elim (0 : ℤ) fun u => (intProduct u[j.val]! (ip c))[i] ⦄ := by
  have hu := h.centre.2
  unfold coordinator.moved
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok]
  cases e : g.centre with
  | none =>
    refine (spec_ok _).2 ⟨fun v hv => ?_, fun i hi => Glaze.Comb.zeros_get i hi⟩
    obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
    rw [← getElem!_pos _ i hi, ip_get! _ _ hi, Glaze.Comb.zeros_get i hi]; decide
  | some u =>
    obtain ⟨h1, h2⟩ := hu u.val (by rw [e]; rfl)
    have h1 : j.val < u.val.length := by rw [h1, Glaze.Dealer.polys]; omega
    dsimp only
    step as ⟨a, ea⟩
    step with Glaze.mul_sparse_spec c a hc (fun v m => (h2 a (ea ▸ List.getElem_mem _) v m).trans (by norm_num)) as ⟨r, r1, r2⟩
    refine ⟨r2, fun i hi => ?_⟩
    rw [← ip_get! _ _ hi, r1, getElem!_pos _ i hi, ea]
    simp only [Option.map_some, Option.elim_some]
    rw [Base.map_at ip _ _ h1]
theorem combined_spec (w64 : Words64) (y : steer.Pick) (hy : (pickOf y).Ok (setting g A Φ).S.P.l (setting g A Φ).S.P.k) (x : Replies)
    (hx : x.val.length ≤ 25 ∧ ∀ y ∈ x.val, y.length < 2 ^ 32) (D : Desk) (k : ℕ) (hD : D.picks[k]?.join = some (pickOf y)) (hl : (owned x.val).length = D.cms.length) :
    coordinator.combined g y x ⦃ r => r.map text = D.combine (setting g A Φ) A (text g.public.pk) (g.centre.map (·.val.map ip)) k (owned x.val) ⦄ := by
  have big := w64.max; have s := h.sizes.1; have hN : glaze.ring.N.val = 256 := by simp [glaze.ring.N]
  obtain ⟨y1, y2, y3, -, y5⟩ := hy
  unfold coordinator.combined Desk.combine
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, hD, Option.bind_eq_bind, Option.bind_some, guard, if_pos hl]
  step as ⟨l, el⟩
  have el' : l.val = (setting g A Φ).S.P.l := by rw [el, h.params]
  have l8 : l.val ≤ 8 := by omega
  step as ⟨n, en⟩; rw [hN] at en
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun a0 ⟨e0, l0⟩ => ?_
  step with responses_spec w64 x hx n.val ⟨by omega, by rw [en]; omega⟩ a0 ⟨l0, fun i hi => by rw [e0, getElem!_pos _ _ (by simpa using hi)]; simp⟩
    as ⟨sum, b, g1, g2, g3⟩
  rw [show (setting g A Φ).S.P.l * 256 = n.val by rw [en, el']]
  split <;> rename_i gb
  swap
  · rw [spec_ok]
    cases e : (owned x.val).mapM (unpack 20 n.val) with
    | none => rfl
    | some v => rw [e] at g2; simp only [pure, Option.bind_some]; rw [if_neg fun c => gb (g2.2 ⟨v, rfl, c⟩)]; rfl
  obtain ⟨v, e, gv⟩ := g2.1 gb
  rw [show (owned x.val).mapM (unpack 20 n.val) = some v from e]
  simp only [pure, Option.bind_some, if_pos gv]
  have cl : (core.clone.CloneArray 256#usize core.clone.CloneI64).clone (Array.repeat 256#usize 0#i64) = ok (Array.repeat 256#usize 0#i64) := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 (Array.repeat 256#usize 0#i64) fun x _ => rfl)
    exact e
  refine spec_bind (alloc.vec.from_elem_spec _ _ l cl) fun z0 ⟨_, lz⟩ => ?_
  step with grid_bits_spec h.row.2 as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have e3' : i3.val = 1 := by rw [e3, e2]; simp [I64.size, I64.numBits]
  step with prime_inverse_spec i3 (by rw [e3']; norm_num) as ⟨one, o1, o2⟩
  have o3 : one.val = 1 := by
    rw [e3', Int.cast_one, inv_one] at o2
    rw [← ZMod.val_cast_of_lt o1, o2]; rfl
  let Z (j i : ℕ) (hi : i < 256) : ℤ := ZMod.valMinAbs (n := 1048573) ((((v.map (·[j * 256 + i]!)).sum : ℕ) -
    ((g.centre.map (·.val.map ip)).elim (0 : ℤ) fun u => (intProduct u[j]! (ip y.c))[i]) + ((pickOf y).offset[j]!)[i] : ℤ))
  have lo : y.offset.val.length = l.val := by rw [el', ← y1]; simp [pickOf]
  refine spec_bind (Pₘ := fun r => r.1 = y ∧ r.2.val.length = l.val ∧ ∀ j < l.val, ∀ i (hi : i < 256), r.2.val[j]!.val[i]!.val = Z j i hi) ?_ ?_
  · unfold coordinator.combined_loop1
    refine index_loop _ (fun t (z : Vec Ints) => z.val.length = l.val ∧ ∀ j < t, ∀ i (hi : i < 256), z.val[j]!.val[i]!.val = Z j i hi) _ _ _ _ (by simp)
      ⟨lz, by simp⟩ ?_ ?_
    · intro j it it' z hj e' ⟨k1, k2⟩
      simp only [coordinator.combined_loop1.body, e', bind_tc_ok]
      step with moved_spec h y.c y5 j (el ▸ hj) as ⟨off, f1, f2⟩
      step with row_spec y.offset sum z one o3 j off l.val l8 hj ⟨lo, fun u m => y2 _ (List.mem_map_of_mem m)⟩
        ⟨en ▸ g1, fun i hi => ⟨(g3 i (en ▸ hi)).1, (g3 i (en ▸ hi)).2.1⟩⟩ k1 f1 as ⟨z1, a, r1, r2⟩
      refine ⟨_, rfl, by rw [r1]; simpa using k1, fun t ht i hi => ?_⟩
      rw [r1, list_set_get _ _ _ _ (by omega)]
      split
      · rename_i c
        rw [c, r2 i hi, f2 i hi, (g3 _ (by omega)).2.2 v e]
        have eo : (pickOf y).offset[j.val]! = ip y.offset.val[j.val]! := by
          rw [getElem!_pos y.offset.val _ (by omega)]; exact Base.map_at ip _ _ (by omega)
        exact congrArg (fun t : ℤ => ZMod.valMinAbs (n := 1048573) ((_ - _ + t : ℤ))) ((congrArg (·[i]) eo).trans (Glaze.ip_get _ i hi)).symm
      · exact k2 t (by omega) i hi
    · intro it it' z e' hz
      simp only [coordinator.combined_loop1.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hz⟩
  rintro ⟨y', z⟩ ⟨k0, k1, k2⟩
  dsimp only at k0 k1 k2 ⊢
  subst y'
  step with hash_bytes_spec h as ⟨m, m1, m2⟩
  have : m.val ≤ 64 := by omega
  step as ⟨t, t1, t2⟩
  have et : bytes t.val = (pickOf y).ct.take (setting g A Φ).hb := by rw [Glaze.Argument.head_of t1, m1]; rfl
  have lw : y.w1.val.length = (setting g A Φ).S.P.k := by rw [← y3]; simp [pickOf]
  generalize eZ : Fips204.modq (Vector.ofFn _ : Vector Fips204.R (setting g A Φ).S.P.l) = W
  have eW (j : ℕ) (hj : j < (setting g A Φ).S.P.l) (i : ℕ) (hi : i < 256) : (Mldsa.centre1 W[j])[i] = Common.modpm ((Z j i hi : Common.Fq).val) Common.q := by
    rw [← eZ]
    simp only [Mldsa.centre1, Fips204.modq, Fips204.toRq, Vector.getElem_map, Vector.getElem_ofFn]; rfl
  refine spec_mono (Glaze.Joined.finish_spec w64 g.public _ rfl A (text g.public.pk) t z.deref y.w1.deref W h.key.1.matrix h.key.1.t1.1 h.key.1.t1.2
    (by rw [show t.val.length = m.val from t2, m1]; rfl) (by rw [deref_val, k1, el']; rfl) (fun j hj => ?_) (by rw [deref_val, lw]; rfl)) fun r hr => ?_
  · have hj' : j < l.val := el' ▸ hj
    refine Glaze.ip_ext fun i hi => ?_
    have b := ZMod.natAbs_valMinAbs_le (n := 1048573) ((((v.map (·[j * 256 + i]!)).sum : ℕ) -
      ((g.centre.map (·.val.map ip)).elim (0 : ℤ) fun u => (intProduct u[j]! (ip y.c))[i]) + ((pickOf y).offset[j]!)[i] : ℤ) : ZMod 1048573)
    rw [deref_val, k2 j hj' i hi]
    refine Eq.trans ?_ (eW j hj i hi).symm
    change (Z j i hi).natAbs ≤ _ at b
    generalize Z j i hi = c at b ⊢
    rw [Common.modpm, ZMod.val_intCast]; simp only [Common.q]; split_ifs <;> omega
  · have small := Glaze.Steer.ball_small Fips204.real Mldsa.used _ (Glaze.Steer.tau_le g.public.format) ((pickOf y).ct.take (setting g A Φ).hb)
    have c1 : ∀ c : Fips204.R, Small 1 c → Mldsa.centre1 (Fips204.toRq c) = c := fun c hc => Vector.ext fun j hj => by
      simp only [Mldsa.centre1, Fips204.toRq, Vector.getElem_map]; exact Glaze.Steer.centre_small _ (Glaze.small_iff.1 hc j hj)
    have w1 : (Vector.ofFn fun r : Fin (setting g A Φ).S.P.k => (pickOf y).w1[r.val]!) = Mldsa.vi y.w1.val _ := Vector.ext fun r hr => by
      simp only [Mldsa.vi, Vector.getElem_ofFn, pickOf]
      rw [Base.map_at Mldsa.ri _ _ (lw ▸ hr), getElem!_pos _ r (lw ▸ hr)]
    rw [hr, w1, deref_val, et]
    rw [List.take_take]
    erw [Nat.min_self, c1 _ small]; rfl

end Coord
end Refine.GlazeJoined
