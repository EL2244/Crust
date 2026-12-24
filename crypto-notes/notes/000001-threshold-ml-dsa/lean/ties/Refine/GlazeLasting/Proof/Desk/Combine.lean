import Refine.GlazeLasting.Proof.Use.Group
import Refine.GlazeJoined.Proof.Coord.Calls
/-! # Combine of glaze-joined on a group in the plain or the tossed form -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze (Vec Ints Small unpack nats_get list_set_get setOf ip_get!)
open Mldsa (par intProduct)
open GlazeJoined GlazeJoined.Coord
namespace Inner

variable [Ext] {g : keys.Group} {A Φ} (h : Built g A Φ)
include h
theorem grid_bits : grid.bits g.row ⦃ b => b.val = 0 ⦄ := by
  have := h.row.2.1
  unfold grid.bits form.LATE
  rw [if_neg (by scalar_tac)]; simp
theorem seed_bytes : wire.seed_bytes g ⦃ r => r.val = (setting g A Φ).secret ⦄ := by rw [h.seed_eq, h.secret]; exact (spec_ok _).2 rfl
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
  have big := w64.max; have s := h.shape.1; have hN : glaze.ring.N.val = 256 := by simp [glaze.ring.N]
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
  step with grid_bits h as ⟨i2, e2⟩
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
  step with Built.hash_bytes h as ⟨m, m1, m2⟩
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

end Inner
end Refine.GlazeLasting
