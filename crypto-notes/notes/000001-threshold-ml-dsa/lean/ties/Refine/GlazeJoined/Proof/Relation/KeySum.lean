import Refine.GlazeJoined.Proof.Relation.Sum
import Refine.GlazeJoined.Proof.Relation.Placed
/-! # One combination of the laws of a key block -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument
attribute [local irreducible] Glaze.Runs

abbrev KeyHolding (x : argument.Sum) (g : Law) : Prop := Parts x.lin.val x.quad.val x.target 76 keyPairs g
def kappaAt (t : ℕ) : Law := ranged entry (reach t).1 (reach t).2.1 (2 * (reach t).2.2) - const (reach t).2.2
theorem key_spot {k : ℕ} (h : k < 1292) : spot keyPairs k = (k, k) := by
  have : keyPairs[k / 17]! = (k / 17, k / 17) := by
    rw [keyPairs, getElem!_pos (List.map _ _) _ (by rw [List.length_map, List.length_range]; omega), List.getElem_map, List.getElem_range]
  rw [spot, this, Nat.div_add_mod]
theorem key_length : keyPairs.length = 76 := by simp [keyPairs]
theorem key_bits : keyblock.BITS = ok 1286#usize := by
  have : keyblock.BITS ⦃ r => r.val = 1286 ⦄ := by
    unfold keyblock.BITS
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    omega
  obtain ⟨r, e, h⟩ := spec_imp_exists this
  rw [e, UScalar.eq_of_val_eq (i := r) (j := 1286#usize) h]
theorem lin_sum {n : ℕ} {d : ℕ → Law} {p : ℕ} (h : ∀ i < n, (d i).1 p = 0) : (∑ i ∈ range n, d i).1 p = 0 := by
  rw [Prod.fst_sum, Finset.sum_apply]; exact sum_eq_zero fun i m => h i (mem_range.1 m)
theorem quad_sum {n : ℕ} {d : ℕ → Law} {p : ℕ × ℕ} (h : ∀ i < n, (d i).2.1 p = 0) : (∑ i ∈ range n, d i).2.1 p = 0 := by
  rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]; exact sum_eq_zero fun i m => h i (mem_range.1 m)
/-- The weight of kappa_t in a combination. -/
def onKappa (w : ℕ → F) (t : ℕ) : F := if t = 0 then w 0 else w t - w (256 - t)
theorem kappa_eq (g : ℕ → F) (U : ℕ → ℕ → F) (K : ℕ → Law) :
    ∑ t ∈ range 128, onKappa (fun t => ∑ i ∈ range 256, (if i < 128 then ∑ j ∈ range 4, g j * U j i else 0) * zeta i ^ t) t • K t =
      ∑ j ∈ range 4, g j • ∑ i ∈ range 128, U j i • (K 0 + ∑ t ∈ Ico 1 128, (zeta i ^ t + (zeta i)⁻¹ ^ t) • K t) := by
  have cut (t : ℕ) : ∑ i ∈ range 256, (if i < 128 then ∑ j ∈ range 4, g j * U j i else 0) * zeta i ^ t = ∑ i ∈ range 128, (∑ j ∈ range 4, g j * U j i) * zeta i ^ t := by
    rw [show 256 = 128 + 128 from rfl, sum_range_add, sum_eq_zero (s := range 128) (f := fun x => ite (128 + x < 128) _ _ * _) fun i _ => by rw [if_neg (by omega), zero_mul],
      add_zero]
    exact sum_congr rfl fun i m => by rw [if_pos (mem_range.1 m)]
  have back (i t : ℕ) (ht : t ≤ 256) : zeta i ^ (256 - t) = -(zeta i)⁻¹ ^ t := by
    have z : zeta i ≠ 0 := fun e => by have := zeta_pow i; rw [e, zero_pow (by norm_num)] at this; exact absurd this (by decide)
    rw [pow_sub₀ _ z ht, zeta_pow, inv_pow, neg_one_mul]
  simp only [cut]
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by norm_num), ← range_eq_Ico, onKappa, if_pos rfl,
    sum_congr rfl (s₁ := Ico (0 + 1) 128) (g := fun t => (∑ i ∈ range 128, (∑ j ∈ range 4, g j * U j i) * (zeta i ^ t + (zeta i)⁻¹ ^ t)) • K t) fun t m => by
      have := mem_Ico.1 m
      rw [onKappa, if_neg (by omega), ← sum_sub_distrib]
      exact congrArg (fun x : F => x • K t) (sum_congr rfl fun i _ => by rw [back i t (by omega)]; ring)]
  simp only [smul_add, smul_sum, smul_smul, sum_add_distrib, sum_smul, sum_mul, pow_zero, mul_one, mul_assoc]
  refine congrArg₂ (· + ·) sum_comm ?_
  rw [sum_comm, sum_comm (s := range 4)]
  exact sum_congr rfl fun i _ => sum_comm
theorem mixed_key (U : List (List F)) (t : Four) (γ : List F) : mixed (keyLaws U t) γ =
    ∑ i ∈ range 1286, γ.getD i 0 • (times (4 + i) (4 + i) - entry (4 + i)) + ∑ j ∈ range 4, γ.getD (1286 + j) 0 • (entry j + ∑ i ∈ range 128, (U[j]!).getD i 0 •
      (kappaAt 0 + ∑ t ∈ Ico 1 128, (zeta i ^ t + (zeta i)⁻¹ ^ t) • kappaAt t) - const (t (Fin.ofNat 4 j))) := by
  rw [keyLaws, mixed_append, List.range'_eq_map_range, List.map_map, mixed_range, mixed_four, sum_range (n := 4)]
  simp only [getD_drop, List.length_map, List.length_range, Fin.ofNat_val_eq_self, Function.comp_apply, kappaAt]

theorem key_sum_spec {su S} (hu : SetupIs su S keyPairs) (hS : S.rows = 76) (U : Upsilon) (hU : RowWords U) (tie : Fours) (ht : Words tie.val)
    (g : Slice Fp) (Γ : List F) (hΓ : Holds g.val Γ ∧ Γ.length = 1290) :
    keyblock.sum su U tie g ⦃ o => SumIs o (mixed (keyLaws (rowsOf U) (fourOf tie)) Γ) S.rows keyPairs ⦄ := by
  unfold keyblock.sum keyblock.sum_loop0 keyblock.sum_loop1 keyblock.sum_loop2
  have hg := Has.of_holds' hΓ.1 hΓ.2
  generalize eγ : (Γ.getD · 0) = γ at hg
  have f4 : keyblock.FIRST.val = 4 := by simp [keyblock.FIRST]
  have kl := key_length
  simp only [key_bits, bind_tc_ok]
  step with sum_new hu as ⟨o0, q0⟩
  rw [sumIs_iff, hS] at q0
  let A (k : ℕ) : Law := ∑ i ∈ range k, γ i • (times (4 + i) (4 + i) - entry (4 + i))
  refine spec_bind (index_loop _ (fun k o => KeyHolding o (A k)) (fun o => KeyHolding o (A 1286)) _ _ _ (by simp) q0 ?_ ?_) fun o1 q1 => ?_
  · intro i it it' w hi e q
    have hi : i.val < 1286 := hi
    simp only [keyblock.sum_loop0.body, e, bind_tc_ok]
    step with slice_get g i hg (by omega) as ⟨f, c, v⟩
    step as ⟨p, hp⟩
    step with vec_at w.quad p q.quad (by omega) as ⟨x, back, o⟩
    have hp : p.val = 4 + i.val := by omega
    have z : fp x = 0 := by
      rw [o.val, Function.comp_apply, key_spot (by omega), hp]
      exact quad_sum fun j hj => by simp [times, entry, Pi.single_apply, hj.ne']
    have q := q.on_quad (a := γ i) (p := 4 + i.val) (q := 4 + i.val) ((o.bump f _ c (by rw [z, zero_add, v])).congr fun k hk => by
      simp [A, Pi.single_apply, key_spot (show k < 1292 by omega), hp])
    step with slice_get g i hg (by omega) as ⟨f1, c1, v1⟩
    step as ⟨f2, c2, v2⟩
    step as ⟨p2, hp2⟩
    step with vec_at w.lin p2 q.lin (by omega) as ⟨y, back1, o1⟩
    have hp2 : p2.val = 4 + i.val := by omega
    have z : fp y = 0 := by
      rw [o1.val, hp2, Prod.fst_add, Pi.add_apply, lin_sum fun j hj => by simp [times, entry, Pi.single_apply, hj.ne']]
      simp [times]
    refine ⟨_, rfl, (q.on_lin (p := 4 + i.val) (hp2 ▸ o1.bump f2 (-γ i) c2 (by rw [z, zero_add, v2, v1]))).of_eq ?_⟩
    simp only [A, sum_range_succ]
    module
  · intro it it' w e q
    simp only [keyblock.sum_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, q⟩
  have zA : ∀ k, ∀ j < 4, (A k).1 j = 0 := fun k j hj => lin_sum fun i _ => by simp [times, entry, Pi.single_apply, show j ≠ 4 + i by omega]
  replace zA := zA 1286
  generalize eA : A 1286 = A' at q1 zA
  step with zeros_spec 256#usize as ⟨h0, hh⟩
  let u (j i : ℕ) : F := ((rowsOf U)[j]!).getD i 0
  let B (k : ℕ) : Law := ∑ j ∈ range k, γ (1286 + j) • (entry j - const (fourOf tie (Fin.ofNat 4 j)))
  let I (k : ℕ) (w : argument.Sum × Fps) : Prop := KeyHolding w.1 (A' + B k) ∧ Has w.2.val 256 fun i => if i < 128 then ∑ j ∈ range k, γ (1286 + j) * u j i else 0
  refine spec_bind (index_loop _ I (I 4) _ _ _ (by simp) ⟨q1.of_eq (add_zero _).symm, hh.congr fun i _ => by simp⟩ ?_ ?_) ?_
  · rintro j it it' ⟨w, h⟩ hj e ⟨q, qh⟩
    have hj : j.val < 4 := hj
    dsimp only at q qh
    simp only [keyblock.sum_loop1.body, e, bind_tc_ok, key_bits, keyblock.sum_loop1_loop0]
    step as ⟨i1, h1⟩
    step with slice_get g i1 hg (by omega) as ⟨f, c, v⟩
    rw [h1] at v
    step with vec_at w.lin j q.lin (by omega) as ⟨y, back, o⟩
    have z : fp y = 0 := by
      rw [o.val, Prod.fst_add, Pi.add_apply, zA _ hj,
        lin_sum fun i hi => by simp [const, entry, Pi.single_apply, hi.ne'], add_zero]
    have q := q.on_lin (o.bump f (fp f) c (by rw [z, zero_add]))
    step with four_at tie ht j hj as ⟨f1, c1, v1⟩
    step as ⟨f2, c2, v2⟩
    step with Glaze.add_assign_spec w.target f2 q.canon c2 as ⟨f3, c3, v3⟩
    have q := q.on_target c3 v3
    refine spec_bind (bump_loop (fun v : Fps => v.val) _ _ _ (fun i => fp f * u j i) id 128#usize h qh ?_ ?_) fun h' qh' => ?_
    · intro p it it' w g hp e hw
      have hp' : p.val < 128 := hp
      simp only [keyblock.sum_loop1_loop0.body, e, bind_tc_ok]
      step with vec_at w p hw (by omega) as ⟨x, back, o⟩
      have := o.canon
      step with row_at hU j hj as ⟨a1, ha⟩
      step with array_get a1 p ha hp as ⟨x1, cu, vu⟩
      step as ⟨u2, c2, v2⟩
      step as ⟨u3, c3, v3⟩
      exact ⟨_, rfl, o.bump u3 _ c3 (by rw [v3, v2, vu])⟩
    · intro it it' w e
      simp [keyblock.sum_loop1_loop0.body, e]
    refine (spec_ok _).2 ⟨_, rfl, q.of_eq ?_, qh'.congr fun i _ => ?_⟩
    · simp only [B, sum_range_succ, v2, v1, v, show Fin.ofNat 4 j.val = ⟨j.val, hj⟩ from Fin.ext (Nat.mod_eq_of_lt hj)]
      rw [const_smul (fourOf tie ⟨j.val, hj⟩)]
      module
    · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, id, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range,
        show (128#usize).val = 128 from rfl, sum_range_succ _ j.val, v]
      split <;> simp
  · rintro it it' ⟨w, h⟩ e q
    simp only [keyblock.sum_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
  rintro ⟨o2, h1⟩ ⟨q2, qh⟩
  dsimp only at q2 qh
  step with back_from_roots_spec h1 _ qh (by simp) as ⟨w, hw⟩
  let W (t : ℕ) : F := ∑ i ∈ range 256, (if i < 128 then ∑ j ∈ range 4, γ (1286 + j) * u j i else 0) * zeta i ^ t
  have hw : Has w.val 256 W := Has.congr (n := 256) hw fun t _ => sum_congr rfl fun i m => by rw [getD_map_range _ (mem_range.1 m)]
  refine spec_mono (law_loop KeyHolding id _ _ (fun t => onKappa W t • kappaAt t) _ o2 q2 ?_ ?_) ?_
  · intro t it it' o G ht e q
    have ht : t.val < 128 := ht
    simp only [keyblock.sum_loop2.body, e, bind_tc_ok, keyblock.sum_loop2_loop0]
    refine spec_bind (Pₘ := fun x => Canon x ∧ fp x = onKappa W t.val) ?_ fun x ⟨cx, vx⟩ => ?_
    · unfold onKappa
      split <;> rename_i c
      · rw [if_pos (by rw [c]; rfl)]
        step with vec_get w 0#usize hw (by decide) as ⟨f, c, v⟩
        exact ⟨c, v⟩
      · have : t.val ≠ 0 := fun z => c (UScalar.eq_of_val_eq z)
        rw [if_neg this]
        step with vec_get w t hw (by omega) as ⟨f, c, v⟩
        step as ⟨i, hi⟩
        step with vec_get w i hw (by omega) as ⟨f1, c1, v1⟩
        step as ⟨r, cr, vr⟩
        exact ⟨cr, by rw [vr, v, v1, hi]⟩
    step with places_spec' t ht as ⟨a, n, b, p1, p2, p3⟩
    have rb : a.val + n.val ≤ 1290 ∧ n.val ≤ 16 ∧ (reach t.val).2.2 ≤ 29524 := by
      rw [p1, p2]; unfold reach; split <;> dsimp only <;> omega
    refine spec_bind (law_loop KeyHolding id _ G (fun i => (fp x * (weight (2 * (reach t.val).2.2) i : ℕ)) • entry (a.val + i)) n o q ?_ ?_) ?_
    · intro i it it' o G hi e q
      simp only [keyblock.sum_loop2_loop0.body, e, bind_tc_ok]
      step as ⟨p, hp⟩
      step with vec_at o.lin p q.lin (by omega) as ⟨y, back, r⟩
      have := r.canon
      step as ⟨b1, e1⟩
      have : b1.val = (reach t.val).2.2 := by rw [e1, IScalar.hcast_val_eq, p3]; simp only [UScalarTy.numBits]; omega
      step as ⟨b2, e2⟩
      step with weight_spec b2 i (by omega) (by omega) as ⟨k, hk⟩
      step as ⟨f1, c1, v1⟩
      step as ⟨f2, c2, v2⟩
      step as ⟨f3, c3, v3⟩
      exact ⟨_, rfl, q.on_lin (hp ▸ r.bump f3 _ c3 (by rw [v3, v2, v1, hk, e2, this]))⟩
    · intro it it' w e
      simp [keyblock.sum_loop2_loop0.body, e]
    rintro o' ⟨o1, eo, q⟩
    obtain rfl : o1 = o' := eo.symm
    step with Glaze.from_i64_spec b (by rw [abs_lt]; omega) as ⟨f, c, v⟩
    step as ⟨f1, c1, v1⟩
    step with Glaze.add_assign_spec o1.target f1 q.canon c1 as ⟨f2, c2, v2⟩
    refine ⟨_, rfl, (q.on_target c2 v2).of_eq ?_⟩
    rw [v1, v, p3, vx, p1, p2, kappaAt, ranged, const_smul ((reach t.val).2.2 : F), Int.cast_natCast]
    simp only [mul_smul, ← smul_sum]
    module
  · intro it it' w e
    simp [keyblock.sum_loop2.body, e]
  · rintro o' ⟨o, eo, q⟩
    obtain rfl : o = o' := eo.symm
    rw [sumIs_iff, hS, mixed_key]
    refine q.of_eq ?_
    rw [show (128#usize).val = 128 from rfl, kappa_eq]
    simp only [← eA, A, B, u, ← eγ, smul_sub, smul_add, sum_add_distrib, sum_sub_distrib]
    abel

end Refine.GlazeJoined.Rel
