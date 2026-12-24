-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Own.Primes
import Refine.Flat.Proof.Loops
import Refine.Flat.Proof.Math.Table
/-! # The field F -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat Rust aggregate_flat_verify_registered
open Aggregate.Flat (eqR)
variable {a b : fq.F} {x y : Fq}

theorem IsF.coord (h : IsF a x) {t : ℕ} (ht : t < dq) : A.coord x t = a.val[t]!.val := by
  rw [← h.1]; exact coord_of A_ok h.2 ht
theorem IsF.inj (ha : IsF a x) (hb : IsF b y) : a = b ↔ x = y := by
  refine ⟨fun e => by rw [← ha.1, ← hb.1, e], fun e => Std.Array.ext _ _ (List.ext_getElem ((F_length a).trans (F_length b).symm) fun t h1 h2 => ?_)⟩
  have := of_inj A_ok ha.2 hb.2 (ha.1.trans (e.trans hb.1.symm)) t (h1.trans_eq (F_length a))
  rw [getElem!_pos a.val t h1, getElem!_pos b.val t h2] at this
  exact UScalar.eq_of_val_eq this
theorem fq_cast_mod (n : ℕ) : ((n % 8380417 : ℕ) : Fq) = n := cast_mod n
theorem F_index (a : fq.F) (i : Usize) (h : i.val < dq) : Array.index_usize a i ⦃ r => r = a.val[i.val]! ⦄ := by
  have := F_length a
  step as ⟨r, hr⟩
  rw [hr, getElem!_pos]
theorem F_update (a : fq.F) (i : Usize) (v : U32) (h : i.val < dq) : Array.update a i v ⦃ r => r = a.set i v ⦄ := by
  have := F_length a
  step as ⟨r, hr⟩
  exact hr
theorem F_ZERO_get (t : ℕ) : (fq.F.ZERO.val[t]!).val = 0 := by
  unfold fq.F.ZERO
  rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl
theorem IsF.zero : IsF fq.F.ZERO 0 :=
  ⟨(of_single (j := 0) (c := 0) (by decide) fun t _ => by rw [F_ZERO_get, ite_self]).trans (by simp), fun t _ => by rw [F_ZERO_get]; decide⟩
theorem IsF.single {j : Usize} {c : U32} (hj : j.val < dq) (hc : c.val < 8380417) :
    IsF (fq.F.ZERO.set j c) (c.val * A.x ^ j.val) := by
  have e (t : ℕ) : ((fq.F.ZERO.set j c).val[t]!).val = if t = j.val then c.val else 0 := by
    rw [Array.set_val_eq, set_get (F_length _ ▸ hj), apply_ite UScalar.val, F_ZERO_get]
  refine ⟨of_single hj fun t _ => e t, fun t _ => ?_⟩
  rw [e]; split
  · exact hc
  · decide
theorem fq_base_spec (k : U32) (hk : k.val < 8380417) : fq.F.base k ⦃ r => IsF r (k.val : Fq) ⦄ := by
  have h0 : (0#usize).val < dq := by decide
  have := IsF.single h0 hk
  unfold fq.F.ZERO at this
  unfold fq.F.base
  step with F_update _ _ _ h0 as ⟨r, hr⟩
  simpa [hr] using this
theorem fq_ONE_spec : fq.F.ONE ⦃ r => IsF r 1 ⦄ := by
  unfold fq.F.ONE
  simpa using fq_base_spec 1#u32 (by decide)
theorem fq_clone (a : fq.F) : fq.F.Insts.CoreCloneClone.clone a = ok a := rfl
theorem Q_val : fq.Q.val = 8380417 := by simp [fq.Q]
theorem subq_spec (u v : U32) (hu : u.val < 8380417) (hv : v.val < 8380417) :
    fq.subq u v ⦃ r => r.val < 8380417 ∧ (r.val : Fq) = u.val - v.val ⦄ := by
  unfold fq.subq
  have := Q_val
  split
  · step as ⟨r, h1, h2⟩
    exact ⟨by omega, by rw [h1, Nat.cast_sub h2]⟩
  · step as ⟨i, hi⟩
    step as ⟨r, h1, h2⟩
    refine ⟨by scalar_tac, ?_⟩
    rw [h1, Nat.cast_sub h2, hi, Q_val, Nat.cast_add, cast_self (m := 8380417), add_zero]
theorem mulq_spec (u v : U32) : fq.mulq u v ⦃ r => r.val = u.val * v.val % 8380417 ⦄ := by
  unfold fq.mulq
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have e1 : i.val = u.val := by rw [hi]; simp
  have e2 : j.val = v.val := by rw [hj]; simp
  have : i.val * j.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  step as ⟨w, hw⟩
  step as ⟨q, hq⟩
  have e : q.val = 8380417 := by rw [hq, ← Q_val]; simp
  step as ⟨r, hr⟩
  rw [UScalar.cast_val_eq, hr, hw, e, e1, e2]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide)).trans (by decide))
theorem powq_spec (u : U32) (k : U64) : fq.powq u k ⦃ r => r.val = u.val ^ k.val % 8380417 ⦄ := by
  unfold fq.powq fq.powq_loop
  refine loop.spec_decr_nat (fun s => s.2.1.val)
    (fun s => s.2.2.val < 8380417 ∧ s.2.2.val * s.1.val ^ s.2.1.val % 8380417 = u.val ^ k.val % 8380417) _ _ _ ?_ (by simp)
  rintro ⟨a, e, r⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [fq.powq_loop.body]
  split
  · step as ⟨i, hi⟩
    have hi' : i.val = e.val % 2 := by rw [hi]; exact Scalar.and_low (k := 1) rfl
    refine WP.spec_bind (Pₘ := fun r' : U32 => r'.val = r.val * a.val ^ (e.val % 2) % 8380417) ?_ fun r' hr => ?_
    · split
      · have : e.val % 2 = 1 := by rw [← hi']; scalar_tac
        simpa [this] using mulq_spec r a
      · have : e.val % 2 = 0 := by have : i.val ≠ 1 := by scalar_tac
                                   omega
        simp [this, Nat.mod_eq_of_lt h1]
    · step with mulq_spec as ⟨a', ha'⟩
      step as ⟨e', he'⟩
      have he : e'.val = e.val / 2 := by rw [he', Nat.shiftRight_eq_div_pow]
      refine ⟨hr ▸ Nat.mod_lt _ (by decide), ?_, by scalar_tac⟩
      rw [← h2, hr, ha', he, Nat.mod_mul_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← sq,
        ← pow_mul, mul_assoc, ← pow_add, Nat.mod_add_div]
  · have : e.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    rw [← h2, this, pow_zero, mul_one, Nat.mod_eq_of_lt h1]
theorem fq_sub_spec (ha : IsF a x) (hb : IsF b y) :
    fq.F.Insts.CoreOpsArithSubFF.sub a b ⦃ r => IsF r (x - y) ⦄ := by
  unfold fq.F.Insts.CoreOpsArithSubFF.sub fq.F.Insts.CoreOpsArithSubFF.sub_loop
  refine WP.spec_bind (fill_packed (fun o => (a, b, o)) _
    (fun t v => v.val < 8380417 ∧ (v.val : Fq) = a.val[t]!.val - b.val[t]!.val) _ _ (fq_DEGREE.trans_le le_rfl) ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    rw [fq_DEGREE] at hi
    simp only [fq.F.Insts.CoreOpsArithSubFF.sub_loop.body, e, bind_tc_ok]
    step with F_index a i hi as ⟨u, hs⟩
    subst hs
    step with F_index b i hi as ⟨v, hs⟩
    subst hs
    step with subq_spec _ _ (ha.2 _ hi) (hb.2 _ hi) as ⟨w, h1, h2⟩
    step with F_update o i w hi as ⟨z, hs⟩
    subst hs
    exact ⟨w, h1, h2, rfl⟩
  · intro it it' o e
    simp [fq.F.Insts.CoreOpsArithSubFF.sub_loop.body, e]
  · rw [fq_DEGREE] at h
    exact (WP.spec_ok _).2 ⟨ha.1 ▸ hb.1 ▸ of_sub fun t ht => (h t ht).2, fun t ht => (h t ht).1⟩
theorem fq_coordinate_spec (ha : RedF a) (hb : RedF b) (t : Usize) (ht : t.val < dq) : fq.coordinate a b t ⦃ r =>
    r.val = (∑ u ∈ range dq, a.val[u]!.val * shifted dq nq u (fun s => b.val[s]!.val) t.val) % 8380417 ⦄ := by
  unfold fq.coordinate fq.coordinate_loop
  have hd := dq_range
  have hn := nq_le
  refine WP.spec_bind (index_loop _ (fun k s => a = s.1 ∧ b = s.2.1 ∧ s.2.2.val ≤ k * (7 * 8380417 * 8380417) ∧
      s.2.2.val = ∑ u ∈ range k, a.val[u]!.val * shifted dq nq u (fun s => b.val[s]!.val) t.val)
    (fun r => r.val ≤ dq * (7 * 8380417 * 8380417) ∧
      r.val = ∑ u ∈ range dq, a.val[u]!.val * shifted dq nq u (fun s => b.val[s]!.val) t.val)
    _ _ _ (by simp) (by simp) ?_ ?_) fun r h => ?_
  · rintro u it it' ⟨_, _, s⟩ hu e ⟨rfl, rfl, h1, h2⟩
    rw [fq_DEGREE] at hu
    dsimp only at h1 h2
    simp only [fq.coordinate_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (Pₘ := fun v : U32 => v.val = shifted dq nq u.val (fun s => b.val[s]!.val) t.val ∧ v.val ≤ 7 * 8380417)
      ?_ fun v hv => ?_
    · split
      · step as ⟨i, hi⟩
        step with F_index b i (by omega) as ⟨v, hs⟩
        subst hs
        have := hb i.val (by omega)
        exact ⟨by rw [shifted, if_pos (by scalar_tac), hi], by omega⟩
      · have := fq_DEGREE
        step as ⟨i, hi⟩
        step as ⟨j, hj⟩
        step with F_index b j (by scalar_tac) as ⟨v, hs⟩
        subst hs
        have h3 := hb j.val (by scalar_tac)
        have h4 : fq.NONRESIDUE.val * b.val[j.val]!.val ≤ 7 * 8380417 :=
          Nat.mul_le_mul (fq_NONRESIDUE.trans_le (by omega)) h3.le
        step as ⟨w, hw⟩
        exact ⟨by rw [shifted, if_neg (by scalar_tac), hw, fq_NONRESIDUE, hj, hi, fq_DEGREE], hw ▸ h4⟩
    · step with F_index a u hu as ⟨z, hs⟩
      subst hs
      have h3 : a.val[u.val]!.val * v.val ≤ 7 * 8380417 * 8380417 := by
        rw [mul_comm]; exact Nat.mul_le_mul hv.2 (ha _ hu).le
      have h4 : u.val * (7 * 8380417 * 8380417) ≤ 8 * (7 * 8380417 * 8380417) := Nat.mul_le_mul_right _ (by omega)
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have e1 : i1.val = a.val[u.val]!.val := by rw [hi1]; simp
      have e2 : i2.val = v.val := by rw [hi2]; simp
      have h5 : i1.val * i2.val ≤ 7 * 8380417 * 8380417 := by rw [e1, e2]; exact h3
      step as ⟨i3, hi3⟩
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
      · show s'.val ≤ _
        rw [add_mul]; omega
      · show s'.val = _
        rw [sum_range_succ, hs', h2, hi3, e1, e2, hv.1]
  · rintro it it' ⟨_, _, s⟩ e ⟨rfl, rfl, h⟩
    rw [fq_DEGREE] at h
    simp only [fq.coordinate_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
  · have hq : fq.Q.val = 8380417 := by simp [fq.Q]
    step as ⟨q, hq'⟩
    have e : q.val = 8380417 := by rw [hq', ← hq]; simp
    step as ⟨i, hi⟩
    rw [UScalar.cast_val_eq, hi, e, h.2]
    exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide)).trans (by decide))
theorem fq_mul_spec (ha : IsF a x) (hb : IsF b y) :
    fq.F.Insts.CoreOpsArithMulFF.mul a b ⦃ r => IsF r (x * y) ⦄ := by
  unfold fq.F.Insts.CoreOpsArithMulFF.mul fq.F.Insts.CoreOpsArithMulFF.mul_loop
  refine WP.spec_bind (fill_packed id _ (fun t v =>
    v.val = (∑ u ∈ range dq, a.val[u]!.val * shifted dq nq u (fun s => b.val[s]!.val) t) % 8380417) _ _
    (fq_DEGREE.trans_le le_rfl) ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    rw [fq_DEGREE] at hi
    simp only [fq.F.Insts.CoreOpsArithMulFF.mul_loop.body, e, bind_tc_ok, id]
    step with fq_coordinate_spec ha.2 hb.2 i hi as ⟨w, h1⟩
    step with F_update o i w hi as ⟨z, hs⟩
    subst hs
    exact ⟨w, h1, rfl⟩
  · intro it it' o e
    simp [fq.F.Insts.CoreOpsArithMulFF.mul_loop.body, e]
  · rw [fq_DEGREE] at h
    exact (WP.spec_ok _).2 ⟨ha.1 ▸ hb.1 ▸ of_mul A_pow fun t ht => by rw [h t ht, fq_cast_mod]; rfl,
      fun t ht => h t ht ▸ Nat.mod_lt _ (by decide)⟩
theorem fq_scale_spec (ha : IsF a x) (k : U32) (_hk : k.val < 8380417) : a.scale k ⦃ r => IsF r (x * (k.val : Fq)) ⦄ := by
  unfold fq.F.scale fq.F.scale_loop
  refine WP.spec_bind (fill_packed (fun o => (a, o)) _ (fun t v => v.val = a.val[t]!.val * k.val % 8380417) _ _
    (fq_DEGREE.trans_le le_rfl) ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    rw [fq_DEGREE] at hi
    simp only [fq.F.scale_loop.body, e, bind_tc_ok]
    step with F_index a i hi as ⟨u, hs⟩
    subst hs
    step with mulq_spec as ⟨w, h1⟩
    step with F_update o i w hi as ⟨z, hs⟩
    subst hs
    exact ⟨w, h1, rfl⟩
  · intro it it' o e
    simp [fq.F.scale_loop.body, e]
  · rw [fq_DEGREE] at h
    exact (WP.spec_ok _).2 ⟨ha.1 ▸ of_scale fun t ht => by rw [h t ht, fq_cast_mod, Nat.cast_mul],
      fun t ht => h t ht ▸ Nat.mod_lt _ (by decide)⟩
theorem times_power_of_x_spec (ha : IsF a x) (k : Usize) (hk : k.val ≤ dq) :
    a.times_power_of_x k ⦃ r => IsF r (x * A.x ^ k.val) ⦄ := by
  unfold fq.F.times_power_of_x fq.F.times_power_of_x_loop
  have hd := dq_range
  refine WP.spec_bind (fill_packed (fun o => (a, o)) _
    (fun t v => v.val = shifted dq nq k.val (fun s => a.val[s]!.val) t % 8380417) _ _ (fq_DEGREE.trans_le le_rfl) ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    rw [fq_DEGREE] at hi
    simp only [fq.F.times_power_of_x_loop.body, e, bind_tc_ok]
    refine WP.spec_bind (Pₘ := fun v : U32 => v.val = shifted dq nq k.val (fun s => a.val[s]!.val) i.val % 8380417) ?_ fun v hv => ?_
    · split
      · step as ⟨j, hj⟩
        step with F_index a j (by omega) as ⟨v, hs⟩
        subst hs
        rw [shifted, if_pos (by scalar_tac), ← hj, Nat.mod_eq_of_lt (ha.2 _ (by omega))]
      · have := fq_DEGREE
        step as ⟨j, hj⟩
        step as ⟨j', hj'⟩
        step with F_index a j' (by scalar_tac) as ⟨v, hs⟩
        subst hs
        step with mulq_spec as ⟨w, hw⟩
        rw [shifted, if_neg (by scalar_tac), hw, fq_NONRESIDUE, hj', hj, fq_DEGREE]
    · step with F_update o i v hi as ⟨z, hs⟩
      subst hs
      exact ⟨v, hv, rfl⟩
  · intro it it' o e
    simp [fq.F.times_power_of_x_loop.body, e]
  · rw [fq_DEGREE] at h
    exact (WP.spec_ok _).2 ⟨ha.1 ▸ (of_congr fun t ht => by rw [h t ht, fq_cast_mod]; rfl).trans (of_shifted A_pow hk _),
      fun t ht => h t ht ▸ Nat.mod_lt _ (by decide)⟩
theorem LOW_spec : fq.F.from_draw.LOW ⦃ r => r.val = 2 ^ 23 - 1 ⦄ := by
  unfold fq.F.from_draw.LOW
  step as ⟨i, hi⟩
  have : i.val = 2 ^ 23 := by rw [hi]; simp [U64.size, U64.numBits]
  step as ⟨j, hj⟩
  omega
theorem from_draw_spec (w) : fq.F.from_draw w ⦃ r => IsF r (A.draw fun i => wd w.val[i.val]!) ⦄ := by
  unfold fq.F.from_draw fq.F.from_draw_loop
  have hw : w.val.length = dq := by simp
  refine WP.spec_bind (fill_packed id _
    (fun t v => v.val = (w.val[t]!.val % 2 ^ 23 + 8191 * (w.val[t]!.val / 2 ^ 32 % 2 ^ 23)) % 8380417) _ _
    (fq_DEGREE.trans_le le_rfl) ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    rw [fq_DEGREE] at hi
    simp only [fq.F.from_draw_loop.body, e, bind_tc_ok, id]
    step as ⟨u, hu⟩
    step with LOW_spec as ⟨l, hl⟩
    step as ⟨i2, hi2⟩
    step as ⟨u', hu'⟩
    step as ⟨i4, hi4⟩
    step with LOW_spec as ⟨l', hl'⟩
    step as ⟨i6, hi6⟩
    have e2 : i2.val = u.val % 2 ^ 23 := by rw [hi2]; exact Scalar.and_low hl
    have e6 : i6.val = u.val / 2 ^ 32 % 2 ^ 23 := by
      rw [hi6, ← Nat.shiftRight_eq_div_pow, hu, ← hu', ← hi4]; exact Scalar.and_low hl'
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨q, hq⟩
    have eq : q.val = 8380417 := by rw [hq, ← Q_val]; simp
    step as ⟨i10, hi10⟩
    step as ⟨i11, hi11⟩
    step with F_update o i i11 hi as ⟨z, hs⟩
    subst hs
    refine ⟨i11, ?_, rfl⟩
    rw [hi11, UScalar.cast_val_eq, hi10, eq, hi8, hi7, e2, e6, hu, getElem!_pos w.val i.val (by omega)]
    exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide)).trans (by decide))
  · intro it it' o e
    simp [fq.F.from_draw_loop.body, e]
  · rw [fq_DEGREE] at h
    refine (WP.spec_ok _).2 ⟨(of_congr fun t ht => ?_).trans (A_draw _).symm, fun t ht => h t ht ▸ Nat.mod_lt _ (by decide)⟩
    have e : Inner.point (fun i : Fin A.draws => wd w.val[i.val]!) t = wd w.val[t]! := dif_pos ht
    rw [h t ht, fq_cast_mod]
    exact congrArg (fun z : Word => ((z.val % 2 ^ 23 + 8191 * (z.val / 2 ^ 32 % 2 ^ 23) : ℕ) : Fq)) e.symm
theorem fq_from_words_spec (w) : fq.F.from_words w ⦃ r => IsF r (A.read fun i => wd w.val[i.val]!) ⦄ := by
  unfold fq.F.from_words fq.F.from_words_loop
  have hw : w.val.length = (dq + 1) / 2 := by simp [dq]
  refine WP.spec_bind (fill_packed id _
    (fun t v => v.val = w.val[t / 2]!.val / 2 ^ (32 * (t % 2)) % 2 ^ 23 % 8380417) _ _
    (fq_DEGREE.trans_le le_rfl) ?_ ?_) fun r h => ?_
  · intro i it it' o hi e
    rw [fq_DEGREE] at hi
    simp only [fq.F.from_words_loop.body, e, bind_tc_ok, id]
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have e6 : i6.val = 2 ^ 23 := by rw [hi6]; simp [U32.size, U32.numBits]
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    have := Q_val
    step as ⟨i9, hi9⟩
    step with F_update o i i9 hi as ⟨z, hs⟩
    subst hs
    refine ⟨i9, ?_, rfl⟩
    have e8 : i8.val = i5.val % 2 ^ 23 := by rw [hi8]; exact Scalar.and_low (by omega)
    rw [hi9, Q_val, e8, hi5, UScalar.cast_val_eq, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 23 ∣ 2 ^ UScalarTy.U32.numBits), hi4, Nat.shiftRight_eq_div_pow, hi3, hi2,
      hu, ← hj, getElem!_pos w.val j.val (by omega)]
  · intro it it' o e
    simp [fq.F.from_words_loop.body, e]
  · rw [fq_DEGREE] at h
    refine (WP.spec_ok _).2 ⟨(of_congr fun t ht => ?_).trans (A_read _).symm, fun t ht => h t ht ▸ Nat.mod_lt _ (by decide)⟩
    have e : Inner.point (fun i : Fin A.reads => wd w.val[i.val]!) (t / 2) = wd w.val[t / 2]! :=
      dif_pos (by rw [A_reads]; rw [A_d] at ht; omega)
    rw [h t ht, fq_cast_mod, e]
    rfl

theorem fq_split_spec {N k : ℕ} {p : ℕ → Fq} (t : Slice fq.F) (half : Usize) (hh : half.val = 2 ^ k) (hN : 2 ^ (k + 1) ≤ N)
    (ha : IsF a (p k)) (h : Doubling IsF t.val N x p k 0) : fq.split t half a ⦃ r => Doubling IsF r.val N x p (k + 1) 0 ⦄ := by
  unfold fq.split fq.split_loop
  refine index_loop _ (fun i t => Doubling IsF t.val N x p k i) _ _ _ _ (by simp) h ?_ ?_
  · intro i it it' t hi e h
    have hl := h.length
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    have hv := h.rest i.val le_rfl (hh ▸ hi)
    rw [getElem!_pos t.val i.val (by omega)] at hv
    simp only [fq.split_loop.body, e, bind_tc_ok]
    step as ⟨u, hs⟩
    subst hs
    step as ⟨u', hs⟩
    subst hs
    step with fq_mul_spec hv ha as ⟨hi', h3⟩
    step with fq_sub_spec hv h3 as ⟨lo, h4⟩
    step as ⟨t1, hs⟩
    subst hs
    step as ⟨j, hj⟩
    step as ⟨t2, hs⟩
    subst hs
    refine ⟨_, rfl, ?_⟩
    rw [Slice.set_val_eq, Slice.set_val_eq, hj, hh]
    exact h.step (hh ▸ hi) hN h4 h3
  · intro it it' t e h
    simp only [fq.split_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, (hh ▸ h).next⟩
theorem fq_eq_table_scaled_spec {n : ℕ} {p : ℕ → Fq} (v : Slice fq.F) (hv : Pt IsF v.val n p) (ha : IsF a x) (hn : n ≤ 31) :
    fq.eq_table_scaled v a ⦃ r => Pt IsF r.val (2 ^ n) fun j => x * eqR n p j ⦄ := by
  unfold fq.eq_table_scaled fq.eq_table_scaled_loop
  have hl : v.len.val = n := by simpa using hv.1
  refine WP.spec_bind (shl_one _ (hl ▸ hn)) fun N hN => ?_
  refine WP.spec_bind (alloc.vec.from_elem_spec _ _ N rfl) fun t ht => ?_
  have hp : 0 < 2 ^ n := Nat.two_pow_pos _
  have htl : t.val.length = 2 ^ n := by rw [ht.1, List.length_replicate, hN, hl]
  step as ⟨_, back, _, hb⟩
  refine index_loop _ (fun k t => Doubling IsF t.val (2 ^ n) x p k 0) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [hb, alloc.vec.Vec.set_val_eq]
    exact Doubling.start htl hp ha
  · intro k it it' t hk e h
    rw [hl] at hk
    have := hv.1
    simp only [fq.eq_table_scaled_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    step with shl_one k (by omega) as ⟨half, hh⟩
    step as ⟨f, hs⟩
    subst hs
    step with fq_split_spec _ half hh (Nat.pow_le_pow_right (by omega) hk) (hv.get (by omega)) h as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · intro it it' t e h
    simp only [fq.eq_table_scaled_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, (hl ▸ h).done⟩
theorem fq_eq_table_spec {n : ℕ} {p : ℕ → Fq} (v : Slice fq.F) (hv : Pt IsF v.val n p) (hn : n ≤ 31) :
    fq.eq_table v ⦃ r => Pt IsF r.val (2 ^ n) (eqR n p) ⦄ := by
  unfold fq.eq_table
  step with fq_ONE_spec as ⟨f, hf⟩
  exact WP.spec_mono (fq_eq_table_scaled_spec v hv hf hn) fun r h => h.congr fun _ _ => one_mul _

end Refine.FlatRegistered.Code
