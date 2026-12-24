-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Own.Primes
import Refine.Flat.Proof.Loops
import Refine.Flat.Proof.Math.Fold
import Refine.Flat.Proof.Math.Table
/-! # The field F' -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat Rust aggregate_flat_verify_registered
open Aggregate.Flat (eqR)
variable {a b : fp.Fp} {x y : Fp}

theorem IsG.coord (h : IsG a x) {t : ℕ} (ht : t < dp) : B.coord x t = a.val[t]!.val := by
  rw [← h.1]; exact coord_of B_ok h.2 ht
theorem IsG.inj (ha : IsG a x) (hb : IsG b y) : a = b ↔ x = y := by
  refine ⟨fun e => by rw [← ha.1, ← hb.1, e], fun e => Std.Array.ext _ _ (List.ext_getElem ((G_length a).trans (G_length b).symm) fun t h1 h2 => ?_)⟩
  have := of_inj B_ok ha.2 hb.2 (ha.1.trans (e.trans hb.1.symm)) t (h1.trans_eq (G_length a))
  rw [getElem!_pos a.val t h1, getElem!_pos b.val t h2] at this
  exact UScalar.eq_of_val_eq this
theorem fp_cast_mod (n : ℕ) : ((n % Aggregate.Flat.p : ℕ) : Fp) = n := cast_mod n
theorem Fp_index (a : fp.Fp) (i : Usize) (h : i.val < dp) : Array.index_usize a i ⦃ r => r = a.val[i.val]! ⦄ := by
  have := G_length a
  step as ⟨r, hr⟩
  rw [hr, getElem!_pos]
theorem Fp_update (a : fp.Fp) (i : Usize) (v : U64) (h : i.val < dp) : Array.update a i v ⦃ r => r = a.set i v ⦄ := by
  have := G_length a
  step as ⟨r, hr⟩
  exact hr
theorem Fp_ZERO_get (t : ℕ) : (fp.Fp.ZERO.val[t]!).val = 0 := by
  unfold fp.Fp.ZERO
  rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl
theorem IsG.zero : IsG fp.Fp.ZERO 0 :=
  ⟨(of_single (j := 0) (c := 0) (by decide) fun t _ => by rw [Fp_ZERO_get, ite_self]).trans (by simp), fun t _ => by rw [Fp_ZERO_get]; decide⟩
theorem IsG.single {j : Usize} {c : U64} (hj : j.val < dp) (hc : c.val < Aggregate.Flat.p) :
    IsG (fp.Fp.ZERO.set j c) (c.val * B.x ^ j.val) := by
  have e (t : ℕ) : ((fp.Fp.ZERO.set j c).val[t]!).val = if t = j.val then c.val else 0 := by
    rw [Array.set_val_eq, set_get (G_length _ ▸ hj), apply_ite UScalar.val, Fp_ZERO_get]
  refine ⟨of_single hj fun t _ => e t, fun t _ => ?_⟩
  rw [e]; split
  · exact hc
  · decide
theorem fp_base_spec (k : U64) (hk : k.val < Aggregate.Flat.p) : fp.Fp.base k ⦃ r => IsG r (k.val : Fp) ⦄ := by
  have h0 : (0#usize).val < dp := by decide
  have := IsG.single h0 hk
  unfold fp.Fp.ZERO at this
  unfold fp.Fp.base
  step with Fp_update _ _ _ h0 as ⟨r, hr⟩
  simpa [hr] using this
theorem fp_ONE_spec : fp.Fp.ONE ⦃ r => IsG r 1 ⦄ := by
  unfold fp.Fp.ONE
  simpa using fp_base_spec 1#u64 (by decide)
theorem fp_clone (a : fp.Fp) : fp.Fp.Insts.CoreCloneClone.clone a = ok a := rfl
theorem BITS_val : fp.BITS.val = 41 := by simp [fp.BITS]
theorem GAP_val : fp.GAP.val = 1318911 := by simp [fp.GAP]
theorem one_shl_BITS : (1#u64 <<< fp.BITS : Result U64) ⦃ r => r.val = 2 ^ 41 ⦄ := by
  have := BITS_val
  step as ⟨i, hi⟩
  rw [hi, BITS_val]; simp [U64.size, U64.numBits]
theorem P_spec : fp.P ⦃ r => r.val = Aggregate.Flat.p ⦄ := by
  unfold fp.P
  have := GAP_val
  step with one_shl_BITS as ⟨i, hi⟩
  step as ⟨j, hj⟩
  rw [p_val]; omega
theorem subp_spec (u v : U64) (hu : u.val < Aggregate.Flat.p) (hv : v.val < Aggregate.Flat.p) :
    fp.subp u v ⦃ r => r.val < Aggregate.Flat.p ∧ (r.val : Fp) = u.val - v.val ⦄ := by
  unfold fp.subp
  have := p_val
  split
  · step as ⟨r, h1, h2⟩
    exact ⟨by omega, by rw [h1, Nat.cast_sub h2]⟩
  · step with P_spec as ⟨q, hq⟩
    step as ⟨i, hi⟩
    step as ⟨r, h1, h2⟩
    refine ⟨by scalar_tac, ?_⟩
    rw [h1, Nat.cast_sub h2, hi, hq, Nat.cast_add, cast_self (m := Aggregate.Flat.p), add_zero]
theorem reduce_LOW_spec : fp.reduce.LOW ⦃ r => r.val = 2 ^ 41 - 1 ⦄ := by
  unfold fp.reduce.LOW
  step with one_shl_BITS as ⟨i, hi⟩
  step as ⟨j, hj⟩
  omega
theorem fold_wide (u : U128) (h : folded u.val < 2 ^ 64) {β : Type} (k : U64 → Result β) (post : β → Prop)
    (hk : ∀ r : U64, r.val = folded u.val → k r ⦃ post ⦄) :
    (do let i ← u >>> fp.BITS; let i1 ← lift (UScalar.cast .U64 i); let j ← i1 * fp.GAP; let i2 ← lift (UScalar.cast .U64 u)
        let l ← fp.reduce.LOW; let m ← lift (i2 &&& l); let r ← j + m; k r) ⦃ post ⦄ := by
  have hb := BITS_val
  rw [folded] at h
  step as ⟨i, hi⟩
  rw [BITS_val, Nat.shiftRight_eq_div_pow] at hi
  step as ⟨i1, hi1⟩
  have e1 : i1.val = u.val / 2 ^ 41 := by
    rw [hi1, UScalar.cast_val_eq, hi]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)
  have e2 : i1.val * fp.GAP.val = u.val / 2 ^ 41 * 1318911 := by rw [e1, GAP_val]
  step as ⟨j, hj⟩
  step as ⟨i2, hi2⟩
  step with reduce_LOW_spec as ⟨l, hl⟩
  step as ⟨m, hm⟩
  have e3 : m.val = u.val % 2 ^ 41 := by
    rw [hm, Scalar.and_low hl, hi2, UScalar.cast_val_eq]
    exact Nat.mod_mod_of_dvd _ (by decide : 2 ^ 41 ∣ 2 ^ UScalarTy.U64.numBits)
  step as ⟨r, hr⟩
  exact hk r (by rw [hr, hj, e2, e3, folded])
theorem fold_word (u : U64) (h : folded u.val < 2 ^ 64) {β : Type} (k : U64 → Result β) (post : β → Prop)
    (hk : ∀ r : U64, r.val = folded u.val → k r ⦃ post ⦄) :
    (do let i ← u >>> fp.BITS; let j ← i * fp.GAP; let l ← fp.reduce.LOW; let m ← lift (u &&& l); let r ← j + m; k r)
      ⦃ post ⦄ := by
  have hb := BITS_val
  rw [folded] at h
  step as ⟨i, hi⟩
  rw [BITS_val, Nat.shiftRight_eq_div_pow] at hi
  have e2 : i.val * fp.GAP.val = u.val / 2 ^ 41 * 1318911 := by rw [hi, GAP_val]
  step as ⟨j, hj⟩
  step with reduce_LOW_spec as ⟨l, hl⟩
  step as ⟨m, hm⟩
  have e3 : m.val = u.val % 2 ^ 41 := by rw [hm, Scalar.and_low hl]
  step as ⟨r, hr⟩
  exact hk r (by rw [hr, hj, e2, e3, folded])
theorem fp_reduce_spec (u : U128) (h : u.val < 2 ^ 104) : fp.reduce u ⦃ r => r.val = u.val % Aggregate.Flat.p ⦄ := by
  unfold fp.reduce
  have hb := BITS_val
  have b1 : folded u.val < 2 ^ 84 := folded_lt (k := 63) h (by norm_num)
  have b0 : u.val / 2 ^ 41 < 2 ^ 64 := Nat.div_lt_of_lt_mul (h.trans (by norm_num))
  step as ⟨i, hi⟩
  rw [BITS_val, Nat.shiftRight_eq_div_pow] at hi
  step as ⟨i1, hi1⟩
  have e1 : i1.val = u.val / 2 ^ 41 := by rw [hi1, UScalar.cast_val_eq, hi]; exact Nat.mod_eq_of_lt b0
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have e2 : i2.val = u.val / 2 ^ 41 := by rw [hi2, ← e1]; simp
  have e3 : i3.val = 1318911 := by rw [hi3, ← GAP_val]; simp
  have e4 : i2.val * i3.val = u.val / 2 ^ 41 * 1318911 := by rw [e2, e3]
  have b1' := b1
  rw [folded] at b1'
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step with reduce_LOW_spec as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have e7 : i7.val = u.val % 2 ^ 41 := by
    rw [hi7, Scalar.and_low hi6, hi5, UScalar.cast_val_eq]
    exact Nat.mod_mod_of_dvd _ (by decide : 2 ^ 41 ∣ 2 ^ UScalarTy.U64.numBits)
  step as ⟨i8, hi8⟩
  have e8 : i8.val = u.val % 2 ^ 41 := by rw [hi8, ← e7]; simp
  step as ⟨x1, hx1⟩
  have f1 : x1.val = folded u.val := by rw [hx1, hi4, e4, e8, folded]
  clear * - f1 b1
  refine fold_wide x1 (folded_lt (k := 43) (f1 ▸ b1) (by norm_num)) _ _ fun x2 f2 => ?_
  have b3 : folded x2.val < 2 ^ 44 := folded_lt (k := 23) x2.hBounds (by norm_num)
  refine fold_word x2 (b3.trans (by norm_num)) _ _ fun x3 f3 => ?_
  have b4 : folded x3.val < 2 * Aggregate.Flat.p := folded_lt (k := 3) (f3 ▸ b3) (by rw [p_val]; norm_num)
  refine fold_word x3 (b4.trans (by rw [p_val]; norm_num)) _ _ fun x4 f4 => ?_
  have e : u.val % Aggregate.Flat.p = x4.val % Aggregate.Flat.p := by
    rw [f4, folded_mod, f3, folded_mod, f2, folded_mod, f1, folded_mod]
  rw [e, reduced (f4 ▸ b4)]
  clear * -
  step with P_spec as ⟨q, hq⟩
  split
  · step with P_spec as ⟨q', hq'⟩
    step as ⟨r, hr⟩
    rw [if_pos (by scalar_tac), hr, hq']
  · simp only [WP.spec_ok]
    rw [if_neg (by scalar_tac)]
theorem mulp_spec (u v : U64) (hu : u.val < 2 ^ 52) (hv : v.val < 2 ^ 52) :
    fp.mulp u v ⦃ r => r.val = u.val * v.val % Aggregate.Flat.p ⦄ := by
  unfold fp.mulp
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have e1 : i.val = u.val := by rw [hi]; simp
  have e2 : j.val = v.val := by rw [hj]; simp
  have h : i.val * j.val < 2 ^ 52 * 2 ^ 52 := by rw [e1, e2]; exact Nat.mul_lt_mul'' hu hv
  step as ⟨w, hw⟩
  exact WP.spec_mono (fp_reduce_spec w (by omega)) fun r hr => by rw [hr, hw, e1, e2]
theorem fp_sub_spec (ha : IsG a x) (hb : IsG b y) :
    fp.Fp.Insts.CoreOpsArithSubFpFp.sub a b ⦃ r => IsG r (x - y) ⦄ := by
  unfold fp.Fp.Insts.CoreOpsArithSubFpFp.sub fp.Fp.Insts.CoreOpsArithSubFpFp.sub_loop
  refine WP.spec_bind (fill_packed (fun o => (a, b, o)) _
    (fun t v => v.val < Aggregate.Flat.p ∧ (v.val : Fp) = a.val[t]!.val - b.val[t]!.val) _ _ (fp_DEGREE.trans_le le_rfl) ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    rw [fp_DEGREE] at hi
    simp only [fp.Fp.Insts.CoreOpsArithSubFpFp.sub_loop.body, e, bind_tc_ok]
    step with Fp_index a i hi as ⟨u, hs⟩
    subst hs
    step with Fp_index b i hi as ⟨v, hs⟩
    subst hs
    step with subp_spec _ _ (ha.2 _ hi) (hb.2 _ hi) as ⟨w, h1, h2⟩
    step with Fp_update o i w hi as ⟨z, hs⟩
    subst hs
    exact ⟨w, h1, h2, rfl⟩
  · intro it it' o e
    simp [fp.Fp.Insts.CoreOpsArithSubFpFp.sub_loop.body, e]
  · rw [fp_DEGREE] at h
    exact (WP.spec_ok _).2 ⟨ha.1 ▸ hb.1 ▸ of_sub fun t ht => (h t ht).2, fun t ht => (h t ht).1⟩
theorem fp_coordinate_spec (ha : RedG a) (hb : RedG b) (t : Usize) (ht : t.val < dp) : fp.coordinate a b t ⦃ r =>
    r.val = (∑ u ∈ range dp, a.val[u]!.val * shifted dp np u (fun s => b.val[s]!.val) t.val) % Aggregate.Flat.p ⦄ := by
  unfold fp.coordinate fp.coordinate_loop
  have hd := dp_range
  have hn := np_le
  refine WP.spec_bind (index_loop _ (fun k s => a = s.1 ∧ b = s.2.1 ∧ s.2.2.val ≤ k * (7 * Aggregate.Flat.p * Aggregate.Flat.p) ∧
      s.2.2.val = ∑ u ∈ range k, a.val[u]!.val * shifted dp np u (fun s => b.val[s]!.val) t.val)
    (fun r => r.val ≤ dp * (7 * Aggregate.Flat.p * Aggregate.Flat.p) ∧
      r.val = ∑ u ∈ range dp, a.val[u]!.val * shifted dp np u (fun s => b.val[s]!.val) t.val)
    _ _ _ (by simp) (by simp) ?_ ?_) fun r h => ?_
  · rintro u it it' ⟨_, _, s⟩ hu e ⟨rfl, rfl, h1, h2⟩
    rw [fp_DEGREE] at hu
    dsimp only at h1 h2
    simp only [fp.coordinate_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (Pₘ := fun v : U64 => v.val = shifted dp np u.val (fun s => b.val[s]!.val) t.val ∧ v.val ≤ 7 * Aggregate.Flat.p)
      ?_ fun v hv => ?_
    · split
      · step as ⟨i, hi⟩
        step with Fp_index b i (by omega) as ⟨v, hs⟩
        subst hs
        have := hb i.val (by omega)
        exact ⟨by rw [shifted, if_pos (by scalar_tac), hi], by omega⟩
      · have := fp_DEGREE
        step as ⟨i, hi⟩
        step as ⟨j, hj⟩
        step with Fp_index b j (by scalar_tac) as ⟨v, hs⟩
        subst hs
        have h3 := hb j.val (by scalar_tac)
        have h4 : fp.NONRESIDUE.val * b.val[j.val]!.val ≤ 7 * Aggregate.Flat.p :=
          Nat.mul_le_mul (fp_NONRESIDUE.trans_le (by omega)) h3.le
        step as ⟨w, hw⟩
        exact ⟨by rw [shifted, if_neg (by scalar_tac), hw, fp_NONRESIDUE, hj, hi, fp_DEGREE], hw ▸ h4⟩
    · step with Fp_index a u hu as ⟨z, hs⟩
      subst hs
      have h3 : a.val[u.val]!.val * v.val ≤ 7 * Aggregate.Flat.p * Aggregate.Flat.p := by
        rw [mul_comm]; exact Nat.mul_le_mul hv.2 (ha _ hu).le
      have h4 : u.val * (7 * Aggregate.Flat.p * Aggregate.Flat.p) ≤ 8 * (7 * Aggregate.Flat.p * Aggregate.Flat.p) := Nat.mul_le_mul_right _ (by omega)
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have e1 : i1.val = a.val[u.val]!.val := by rw [hi1]; simp
      have e2 : i2.val = v.val := by rw [hi2]; simp
      have h5 : i1.val * i2.val ≤ 7 * Aggregate.Flat.p * Aggregate.Flat.p := by rw [e1, e2]; exact h3
      step as ⟨i3, hi3⟩
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
      · show s'.val ≤ _
        rw [add_mul]; omega
      · show s'.val = _
        rw [sum_range_succ, hs', h2, hi3, e1, e2, hv.1]
  · rintro it it' ⟨_, _, s⟩ e ⟨rfl, rfl, h⟩
    rw [fp_DEGREE] at h
    simp only [fp.coordinate_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
  · have : dp * (7 * Aggregate.Flat.p * Aggregate.Flat.p) ≤ 5 * (7 * Aggregate.Flat.p * Aggregate.Flat.p) := Nat.mul_le_mul_right _ hd.2
    exact WP.spec_mono (fp_reduce_spec r (h.1.trans_lt (this.trans_lt (by decide)))) fun _ e => h.2 ▸ e
theorem fp_mul_spec (ha : IsG a x) (hb : IsG b y) :
    fp.Fp.Insts.CoreOpsArithMulFpFp.mul a b ⦃ r => IsG r (x * y) ⦄ := by
  unfold fp.Fp.Insts.CoreOpsArithMulFpFp.mul fp.Fp.Insts.CoreOpsArithMulFpFp.mul_loop
  refine WP.spec_bind (fill_packed id _ (fun t v =>
    v.val = (∑ u ∈ range dp, a.val[u]!.val * shifted dp np u (fun s => b.val[s]!.val) t) % Aggregate.Flat.p) _ _
    (fp_DEGREE.trans_le le_rfl) ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    rw [fp_DEGREE] at hi
    simp only [fp.Fp.Insts.CoreOpsArithMulFpFp.mul_loop.body, e, bind_tc_ok, id]
    step with fp_coordinate_spec ha.2 hb.2 i hi as ⟨w, h1⟩
    step with Fp_update o i w hi as ⟨z, hs⟩
    subst hs
    exact ⟨w, h1, rfl⟩
  · intro it it' o e
    simp [fp.Fp.Insts.CoreOpsArithMulFpFp.mul_loop.body, e]
  · rw [fp_DEGREE] at h
    exact (WP.spec_ok _).2 ⟨ha.1 ▸ hb.1 ▸ of_mul B_pow fun t ht => by rw [h t ht, fp_cast_mod]; rfl,
      fun t ht => h t ht ▸ Nat.mod_lt _ (by decide)⟩
theorem fp_scale_spec (ha : IsG a x) (k : U64) (hk : k.val < Aggregate.Flat.p) : a.scale k ⦃ r => IsG r (x * (k.val : Fp)) ⦄ := by
  unfold fp.Fp.scale fp.Fp.scale_loop
  refine WP.spec_bind (fill_packed (fun o => (a, o)) _ (fun t v => v.val = a.val[t]!.val * k.val % Aggregate.Flat.p) _ _
    (fp_DEGREE.trans_le le_rfl) ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    rw [fp_DEGREE] at hi
    simp only [fp.Fp.scale_loop.body, e, bind_tc_ok]
    step with Fp_index a i hi as ⟨u, hs⟩
    subst hs
    step with mulp_spec _ k ((ha.2 _ hi).trans (by decide)) (hk.trans (by decide)) as ⟨w, h1⟩
    step with Fp_update o i w hi as ⟨z, hs⟩
    subst hs
    exact ⟨w, h1, rfl⟩
  · intro it it' o e
    simp [fp.Fp.scale_loop.body, e]
  · rw [fp_DEGREE] at h
    exact (WP.spec_ok _).2 ⟨ha.1 ▸ of_scale fun t ht => by rw [h t ht, fp_cast_mod, Nat.cast_mul],
      fun t ht => h t ht ▸ Nat.mod_lt _ (by decide)⟩
theorem times_x_spec (ha : IsG a x) : a.times_x ⦃ r => IsG r (B.x * x) ⦄ := by
  unfold fp.Fp.times_x fp.Fp.times_x_loop
  have hd := dp_range
  have hn := np_le
  refine WP.spec_bind (fill_packed (fun o => (a, o)) _
    (fun t v => v.val = shifted dp np 1 (fun s => a.val[s]!.val) t % Aggregate.Flat.p) _ _ (fp_DEGREE.trans_le le_rfl) ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    rw [fp_DEGREE] at hi
    simp only [fp.Fp.times_x_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (Pₘ := fun v : U64 => v.val = shifted dp np 1 (fun s => a.val[s]!.val) i.val % Aggregate.Flat.p) ?_ fun v hv => ?_
    · split
      · have := fp_DEGREE
        have h0 : i.val = 0 := by scalar_tac
        step as ⟨j, hj⟩
        step with Fp_index a j (by omega) as ⟨v, hs⟩
        subst hs
        step with mulp_spec _ _ (fp_NONRESIDUE.trans_lt (by omega)) ((ha.2 j.val (by omega)).trans (by decide)) as ⟨w, hw⟩
        rw [shifted, if_neg (by omega), hw, fp_NONRESIDUE, hj, h0, fp_DEGREE, zero_add]
      · have h0 : i.val ≠ 0 := by scalar_tac
        step as ⟨j, hj⟩
        step with Fp_index a j (by omega) as ⟨v, hs⟩
        subst hs
        rw [shifted, if_pos (by omega), ← hj, Nat.mod_eq_of_lt (ha.2 _ (by omega))]
    · step with Fp_update o i v hi as ⟨z, hs⟩
      subst hs
      exact ⟨v, hv, rfl⟩
  · intro it it' o e
    simp [fp.Fp.times_x_loop.body, e]
  · rw [fp_DEGREE] at h
    refine (WP.spec_ok _).2 ⟨?_, fun t ht => h t ht ▸ Nat.mod_lt _ (by decide)⟩
    rw [← ha.1, mul_comm, ← pow_one B.x]
    exact (of_congr fun t ht => by rw [h t ht, fp_cast_mod]; rfl).trans (of_shifted B_pow (B_d ▸ by omega) _)
theorem fp_from_words_spec (w) : fp.Fp.from_words w ⦃ r =>
    IsG r (B.read fun i => wd w.val[i.val]!) ∧ IsG r (B.draw fun i => wd w.val[i.val]!) ∧ IsG r (B.of fun t => w.val[t]!.val) ⦄ := by
  unfold fp.Fp.from_words fp.Fp.from_words_loop
  refine WP.spec_bind (fill_packed id _ (fun t v => v.val = w.val[t]!.val % Aggregate.Flat.p) _ _
    (fp_DEGREE.trans_le le_rfl) ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    rw [fp_DEGREE] at hi
    simp only [fp.Fp.from_words_loop.body, e, bind_tc_ok, id]
    step with Fp_index w i hi as ⟨u, hs⟩
    subst hs
    step with P_spec as ⟨q, hq⟩
    have h0 : q.val ≠ 0 := by rw [hq]; decide
    step as ⟨v, hv⟩
    step with Fp_update o i v hi as ⟨z, hs⟩
    subst hs
    exact ⟨v, hq ▸ hv, rfl⟩
  · intro it it' o e
    simp [fp.Fp.from_words_loop.body, e]
  · rw [fp_DEGREE] at h
    have h1 : IsG r (B.of fun t => w.val[t]!.val) :=
      ⟨of_congr fun t ht => by rw [h t ht, fp_cast_mod], fun t ht => h t ht ▸ Nat.mod_lt _ (by decide)⟩
    have h2 : (B.read fun i => wd w.val[i.val]!) = B.of fun t => w.val[t]!.val := (B_read _).trans (of_congr fun t ht => by
      have e : Inner.point (fun i : Fin B.reads => wd w.val[i.val]!) t = wd w.val[t]! := dif_pos ht
      exact congrArg (fun z : Word => (z.val : Fp)) e)
    exact (WP.spec_ok _).2 ⟨h2 ▸ h1, (h2 ▸ h1 : IsG r (B.read _)), h1⟩

theorem fp_split_spec {N k : ℕ} {p : ℕ → Fp} (t : Slice fp.Fp) (half : Usize) (hh : half.val = 2 ^ k) (hN : 2 ^ (k + 1) ≤ N)
    (ha : IsG a (p k)) (h : Doubling IsG t.val N x p k 0) : fp.split t half a ⦃ r => Doubling IsG r.val N x p (k + 1) 0 ⦄ := by
  unfold fp.split fp.split_loop
  refine index_loop _ (fun i t => Doubling IsG t.val N x p k i) _ _ _ _ (by simp) h ?_ ?_
  · intro i it it' t hi e h
    have hl := h.length
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    have hv := h.rest i.val le_rfl (hh ▸ hi)
    rw [getElem!_pos t.val i.val (by omega)] at hv
    simp only [fp.split_loop.body, e, bind_tc_ok]
    step as ⟨u, hs⟩
    subst hs
    step as ⟨u', hs⟩
    subst hs
    step with fp_mul_spec hv ha as ⟨hi', h3⟩
    step with fp_sub_spec hv h3 as ⟨lo, h4⟩
    step as ⟨t1, hs⟩
    subst hs
    step as ⟨j, hj⟩
    step as ⟨t2, hs⟩
    subst hs
    refine ⟨_, rfl, ?_⟩
    rw [Slice.set_val_eq, Slice.set_val_eq, hj, hh]
    exact h.step (hh ▸ hi) hN h4 h3
  · intro it it' t e h
    simp only [fp.split_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, (hh ▸ h).next⟩
theorem fp_eq_table_scaled_spec {n : ℕ} {p : ℕ → Fp} (v : Slice fp.Fp) (hv : Pt IsG v.val n p) (ha : IsG a x) (hn : n ≤ 31) :
    fp.eq_table_scaled v a ⦃ r => Pt IsG r.val (2 ^ n) fun j => x * eqR n p j ⦄ := by
  unfold fp.eq_table_scaled fp.eq_table_scaled_loop
  have hl : v.len.val = n := by simpa using hv.1
  refine WP.spec_bind (shl_one _ (hl ▸ hn)) fun N hN => ?_
  refine WP.spec_bind (alloc.vec.from_elem_spec _ _ N rfl) fun t ht => ?_
  have hp : 0 < 2 ^ n := Nat.two_pow_pos _
  have htl : t.val.length = 2 ^ n := by rw [ht.1, List.length_replicate, hN, hl]
  step as ⟨_, back, _, hb⟩
  refine index_loop _ (fun k t => Doubling IsG t.val (2 ^ n) x p k 0) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [hb, alloc.vec.Vec.set_val_eq]
    exact Doubling.start htl hp ha
  · intro k it it' t hk e h
    rw [hl] at hk
    have := hv.1
    simp only [fp.eq_table_scaled_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    step with shl_one k (by omega) as ⟨half, hh⟩
    step as ⟨f, hs⟩
    subst hs
    step with fp_split_spec _ half hh (Nat.pow_le_pow_right (by omega) hk) (hv.get (by omega)) h as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · intro it it' t e h
    simp only [fp.eq_table_scaled_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, (hl ▸ h).done⟩
theorem fp_eq_table_spec {n : ℕ} {p : ℕ → Fp} (v : Slice fp.Fp) (hv : Pt IsG v.val n p) (hn : n ≤ 31) :
    fp.eq_table v ⦃ r => Pt IsG r.val (2 ^ n) (eqR n p) ⦄ := by
  unfold fp.eq_table
  step with fp_ONE_spec as ⟨f, hf⟩
  exact WP.spec_mono (fp_eq_table_scaled_spec v hv hf hn) fun r h => h.congr fun _ _ => one_mul _

end Refine.FlatRegistered.Code
