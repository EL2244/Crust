import Refine.MoulinUnaided.Proof.Convert
import Refine.MoulinUnaided.Proof.CoreRing
import Refine.MoulinUnaided.Proof.Slots
/-! # src/keygen/program.rs after the final check -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

namespace KeyEnd
theorem n_val : moulin_core.ntt.N.val = 256 := by unfold moulin_core.ntt.N; rfl
theorem part_val : moulin_core.params.PART_1.val = 5 := by unfold moulin_core.params.PART_1; rfl
theorem masks_val : placement.T_MASKS.val = 8 := by unfold placement.T_MASKS; rfl
theorem rows_val : placement.T_ROWS.val = 512 := by unfold placement.T_ROWS; rfl
theorem q_val : moulin_core.field.Q.val = 8380417 := by unfold moulin_core.field.Q; rfl
theorem len_spec : moulin_core.fips.LEN_K ⦃ r => r.val = 1536 ⦄ := by
  unfold moulin_core.fips.LEN_K moulin_core.fips.K moulin_core.fips.N; step as ⟨r, h⟩; scalar_tac
theorem centre (x : Fq) : x.valMinAbs = if 4190208 < x.val then (x.val : ℤ) - 8380417 else x.val := by
  rw [ZMod.valMinAbs_def_pos]
  by_cases h : x.val ≤ q / 2
  · rw [if_pos h, if_neg (show ¬ 4190208 < x.val from not_lt.2 h)]
  · rw [if_neg h, if_pos (show 4190208 < x.val from not_le.1 h)]; rfl
theorem slot_eq (a : Fin 256 → Fp) : _root_.MoulinUnaided.slot a = slot a := rfl
theorem slot_surjective : Function.Surjective (slot (S := Fp)) := by
  refine Finite.surjective_of_injective fun u v h => funext fun i => mul_left_cancel₀ ne256 ?_
  have := slot_pair (Pi.single i 1) v
  rw [← h, slot_pair] at this
  have key (w : Fin 256 → Fp) : ∑ j, (256 * (Pi.single i 1 : Fin 256 → Fp) j) • w j = 256 * w i := by
    rw [sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero, zero_smul]) (fun h => absurd (mem_univ i) h),
      Pi.single_eq_same, mul_one, smul_eq_mul]
  rwa [key, key] at this
theorem slots_surjective {n : ℕ} (u : Vec n Fp) : ∃ t, slots t = u := by
  choose a ha using fun j : Fin n => slot_surjective fun i => u (finProdFinEquiv (j, i))
  refine ⟨fun c => a c.divNat c.modNat, funext fun c => ?_⟩
  have e : (fun i => a (finProdFinEquiv (c.divNat, i)).divNat (finProdFinEquiv (c.divNat, i)).modNat) = a c.divNat :=
    funext fun i => congrArg (fun p : Fin n × Fin 256 => a p.1 p.2) (finProdFinEquiv.symm_apply_apply (c.divNat, i))
  rw [slots, e, ha]
  exact congrArg u (finProdFinEquiv.apply_symm_apply c)
theorem zero_elts (N : Usize) : Elts (Array.repeat N moulin_core.field.F3.ZERO).to_slice.val (0 : Fin N.val → F) :=
  Upto.elts ⟨by simp, fun j hj => by
    rw [getElem!_pos _ _ (by simp)]
    simpa using f3_zero⟩
theorem zero_words (N : Usize) : Below P (Array.repeat N moulin_core.field.Fp.ZERO).to_slice.val (0 : Fin N.val → Fp) :=
  Upto.below ⟨by simp, fun j hj => by
    rw [getElem!_pos _ _ (by simp)]
    simpa using fp_zero⟩
theorem s1_zero : (0 : Auth).1.s1 = 0 := funext fun _ => by simp [KeyVec.s1, KeyVec.values, ungroup]

theorem entry_spec {m rho A} (h : MatrixIs m rho A) {c j : Usize} (r : Fin 6) (s : Fin 5) (i : Fin 256)
    (hc : c.val = 256 * r.val + i.val) (hj : j.val = s.val) :
    moulin_core.fips.Matrix.entry m c j ⦃ x => Word x (∑ u, A r s u * root i ^ u.val) ⦄ := by
  have := usize_big
  have hN : moulin_core.fips.N.val = 256 := by unfold moulin_core.fips.N; rfl
  have hL : moulin_core.fips.L.val = 5 := by unfold moulin_core.fips.L; rfl
  unfold moulin_core.fips.Matrix.entry
  refine spec_bind (Usize.div_spec c (by omega)) fun a ha => ?_
  rw [hN] at ha
  refine spec_bind (Usize.mul_spec (by rw [hL]; omega)) fun a1 h1 => ?_
  rw [hL] at h1
  refine spec_bind (Usize.add_spec (by omega)) fun a2 h2 => ?_
  refine spec_bind (Usize.mul_spec (by rw [hN]; omega)) fun a3 h3 => ?_
  rw [hN] at h3
  refine spec_bind (Usize.rem_spec c (by omega)) fun a4 h4 => ?_
  rw [hN] at h4
  refine spec_bind (Usize.add_spec (by omega)) fun a5 h5 => ?_
  refine spec_mono (h.2.upto.vec_index (i := a5) (by omega)) fun x hx => hx.congr ?_
  rw [flat_eq _ _ ⟨r.val * 5 + s.val, by omega⟩ i (by dsimp only; omega), flat_eq _ _ r s rfl]

/-- The slots modulo P of entry (r, s) of A, centred. -/
def entrySlots (A : Mat) (r : Fin 6) (s : Fin 5) : Fin 256 → Fp := slot fun i => (((A r s i).valMinAbs : ℤ) : Fp)

theorem factor_low (A : Mat) {row : ℕ} (hr : row < 256 * 2) {k : ℕ} (low : k < 5) (h : k < 5 + 3) {f0 f1 f2 : U64}
    (h0 : Word f0 (entrySlots A ⟨3 * (row % 2), by omega⟩ ⟨k, low⟩ ⟨row / 2, by omega⟩))
    (h1 : Word f1 (entrySlots A ⟨3 * (row % 2) + 1, by omega⟩ ⟨k, low⟩ ⟨row / 2, by omega⟩))
    (h2 : Word f2 (entrySlots A ⟨3 * (row % 2) + 2, by omega⟩ ⟨k, low⟩ ⟨row / 2, by omega⟩)) :
    Elt (Array.make 3#usize [f0, f1, f2]) ((tildeClaim A 0 (finProdFinEquiv.symm ⟨row, hr⟩)).a (finSumFinEquiv.symm ⟨k, h⟩)) := by
  rw [show finSumFinEquiv.symm (⟨k, h⟩ : Fin (5 + 3)) = .inl ⟨k, low⟩ from
    finSumFinEquiv_symm_apply_castAdd (m := 5) (n := 3) ⟨k, low⟩]
  simp only [tildeClaim, Sum.elim_inl]
  refine Elt.make (h0.congr ?_) (h1.congr ?_) (h2.congr ?_) <;> rw [LinearEquiv.apply_symm_apply, slot_eq]
  · exact congrArg (fun r => entrySlots A r ⟨k, low⟩ _) (Fin.ext (by show 3 * (row % 2) = 0 + 3 * (row % 2); omega))
  · exact congrArg (fun r => entrySlots A r ⟨k, low⟩ _) (Fin.ext (by show 3 * (row % 2) + 1 = 1 + 3 * (row % 2); omega))
  · exact congrArg (fun r => entrySlots A r ⟨k, low⟩ _) (Fin.ext (by show 3 * (row % 2) + 2 = 2 + 3 * (row % 2); omega))
theorem factor_high (A : Mat) (g : Fin 256 × Fin 2) {k c : ℕ} (hc : c < 3) (e : k = 5 + c) (h : k < 5 + 3) :
    (tildeClaim A 0 g).a (finSumFinEquiv.symm ⟨k, h⟩) = basis ⟨c, hc⟩ := by
  subst e
  rw [show finSumFinEquiv.symm (⟨5 + c, h⟩ : Fin (5 + 3)) = .inr ⟨c, hc⟩ from
    finSumFinEquiv_symm_apply_natAdd (m := 5) (n := 3) ⟨c, hc⟩]
  simp only [tildeClaim, Sum.elim_inr]

theorem factors_loop {A : Mat} {v : alloc.vec.Vec U64} (hv : Below P v.val (flat (flat (entrySlots A)))) {b : Usize}
    (hb : b.val = 256 * 2 * (5 + 3)) {s : alloc.vec.Vec _} (hs : s.val = []) :
    keygen.program.t_factors_loop1 ⟨0#usize, b⟩ v s ⦃ r => Elts r.val (flat fun (r : Fin (256 * 2)) (k : Fin (5 + 3)) =>
      (tildeClaim A 0 (finProdFinEquiv.symm r)).a (finSumFinEquiv.symm k)) ⦄ := by
  have := usize_big
  have hN := n_val
  have h5 := part_val
  have h8 := masks_val
  have read {i : Usize} (r : Fin 6) (s : Fin 5) (k : Fin 256) (h : i.val = (r.val * 5 + s.val) * 256 + k.val) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) v i ⦃ f => Word f (entrySlots A r s k) ⦄ :=
    spec_mono (hv.upto.vec_index (i := i) (by omega)) fun f hf => hf.congr (by
      rw [flat_eq _ _ ⟨r.val * 5 + s.val, by omega⟩ k h, flat_eq _ _ r s rfl])
  unfold keygen.program.t_factors_loop1
  refine spec_mono (push_loop Elt (fun p : alloc.vec.Vec _ => p.val) _ _ hb hs
    (fun i it it' s lt e len => ?_) fun it it' s e => ?_) fun _ h => h.elts
  · simp only [keygen.program.t_factors_loop1.body, e, bind_tc_ok]
    refine spec_bind (Usize.div_spec i (by omega)) fun row hr => ?_
    refine spec_bind (Usize.rem_spec i (by omega)) fun k hk => ?_
    rw [h8] at hr hk
    rw [flat_eq _ lt ⟨row, by omega⟩ ⟨k, by omega⟩ (by dsimp only; omega)]
    split
    · rename_i low
      replace low : k.val < 5 := h5 ▸ low
      refine spec_bind (Usize.mul_spec (by rw [h5]; simp; omega)) fun a1 e1 => ?_
      replace e1 : a1.val = 15 := by rw [e1, h5]; rfl
      refine spec_bind (Usize.rem_spec row (by simp)) fun a2 e2 => ?_
      replace e2 : a2.val = row.val % 2 := e2
      refine spec_bind (Usize.mul_spec (by rw [e1]; omega)) fun a3 e3 => ?_
      rw [e1] at e3
      refine spec_bind (Usize.add_spec (by omega)) fun a4 e4 => ?_
      refine spec_bind (Usize.mul_spec (by rw [hN]; omega)) fun a5 e5 => ?_
      rw [hN] at e5
      refine spec_bind (Usize.div_spec row (by simp)) fun a6 e6 => ?_
      replace e6 : a6.val = row.val / 2 := e6
      refine spec_bind (Usize.add_spec (by omega)) fun a e7 => ?_
      refine spec_bind (Usize.mul_spec (by rw [hN, h5]; omega)) fun st e8 => ?_
      rw [hN, h5] at e8
      refine spec_bind (read ⟨3 * (row % 2), by omega⟩ ⟨k, low⟩ ⟨row / 2, by omega⟩ (by dsimp only; omega)) fun f0 g0 => ?_
      refine spec_bind (Usize.add_spec (by omega)) fun a7 e9 => ?_
      refine spec_bind (read ⟨3 * (row % 2) + 1, by omega⟩ ⟨k, low⟩ ⟨row / 2, by omega⟩ (by dsimp only; omega)) fun f1 g1 => ?_
      refine spec_bind (Usize.mul_spec (by simp; omega)) fun a8 e10 => ?_
      replace e10 : a8.val = 2 * st.val := e10
      refine spec_bind (Usize.add_spec (by omega)) fun a9 e11 => ?_
      refine spec_bind (read ⟨3 * (row % 2) + 2, by omega⟩ ⟨k, low⟩ ⟨row / 2, by omega⟩ (by dsimp only; omega)) fun f2 g2 => ?_
      exact spec_bind (alloc.vec.Vec.push_spec s _ (by omega)) fun s' hs' =>
        (spec_ok _).2 ⟨s', _, rfl, hs', factor_low A _ low _ g0 g1 g2⟩
    · rename_i high
      replace high : ¬ k.val < 5 := h5 ▸ high
      refine spec_bind (Usize.sub_spec (by omega)) fun c hc => ?_
      refine spec_bind (power_spec (k := c) (by omega)) fun f hf => ?_
      exact spec_bind (alloc.vec.Vec.push_spec s _ (by omega)) fun s' hs' =>
        (spec_ok _).2 ⟨s', _, rfl, hs', hf.congr (factor_high A _ _ (by omega) _).symm⟩
  · simp only [keygen.program.t_factors_loop1.body, e, bind_tc_ok]; rfl

theorem centred_loop {v : alloc.vec.Vec U32} {a : Fin 256 → Fq} (hv : Below q v.val a) {s : alloc.vec.Vec U64} (hs : s.val = []) :
    keygen.program.entry_slots_loop1 ⟨0#usize, moulin_core.ntt.N⟩ v s ⦃ r => Below P r.val fun i => (((a i).valMinAbs : ℤ) : Fp) ⦄ := by
  have := usize_big
  have hq := q_val
  unfold keygen.program.entry_slots_loop1
  refine spec_mono (push_loop Word (fun p : alloc.vec.Vec _ => p.val) _ _ n_val hs
    (fun i it it' s lt e len => ?_) fun it it' s e => ?_) fun _ h => h.below
  · simp only [keygen.program.entry_slots_loop1.body, e, bind_tc_ok, fq_value]
    refine spec_bind (hv.upto.vec_index lt) fun f hf => ?_
    have fl : f.val < 8380417 := hf.lt
    refine spec_bind (U32.div_spec _ (by simp)) fun h hh => ?_
    replace hh : h.val = 4190208 := by rw [hh, hq, show (2#u32).val = 2 from rfl]
    split
    · rename_i big
      replace big : 4190208 < f.val := hh ▸ big
      refine spec_bind (UScalar.hcast_inBounds_spec .I64 f (by scalar_tac)) fun i2 e2 => ?_
      refine spec_bind (UScalar.hcast_inBounds_spec .I64 _ (by scalar_tac)) fun i3 e3 => ?_
      step as ⟨i4, e4⟩
      refine spec_bind (fp_from_i64 i4) fun f1 h1 => ?_
      refine spec_bind (alloc.vec.Vec.push_spec s f1 (by omega)) fun s' hs' => (spec_ok _).2 ⟨s', f1, rfl, hs', h1.congr ?_⟩
      rw [centre, ← hf, if_pos big, e4, e2, e3, hq]; rfl
    · rename_i small
      replace small : ¬ 4190208 < f.val := hh ▸ small
      refine spec_bind (UScalar.hcast_inBounds_spec .I64 f (by scalar_tac)) fun i2 e2 => ?_
      refine spec_bind (fp_from_i64 i2) fun f1 h1 => ?_
      refine spec_bind (alloc.vec.Vec.push_spec s f1 (by omega)) fun s' hs' => (spec_ok _).2 ⟨s', f1, rfl, hs', h1.congr ?_⟩
      rw [centre, ← hf, if_neg small, e2]
  · simp only [keygen.program.entry_slots_loop1.body, e, bind_tc_ok]; rfl

/-- The returned value that lies at place p among the slots. -/
def valueAt (p : ℕ) : ℕ := 3 * (2 * (p % 256) + p / 256 / 3) + p / 256 % 3
theorem values_loop {o : Slice U64} {y : Fin 1536 → Fp} (ho : Below P o.val y) {b : Usize} (hb : b.val = 1536)
    {s : alloc.vec.Vec U64} (hs : s.val.length = 1536) : keygen.program.t_values_loop ⟨0#usize, b⟩ o s ⦃ r =>
      Below P r.val fun p : Fin (6 * 256) => y ⟨valueAt p, by unfold valueAt; omega⟩ ⦄ := by
  have := usize_big
  have hN := n_val
  have three := keys_val
  unfold keygen.program.t_values_loop
  refine index_loop _ (fun i (s : alloc.vec.Vec U64) => s.val.length = 1536 ∧ ∀ p : Fin (6 * 256), valueAt p < i →
    Word s.val[p.val]! (y ⟨valueAt p, by unfold valueAt; omega⟩)) _ _ _ _ (by simp) ⟨hs, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro i it it' s lt e ⟨len, h⟩
    rw [hb] at lt
    simp only [keygen.program.t_values_loop.body, e, bind_tc_ok]
    refine spec_bind (Usize.div_spec i (by omega)) fun row hr => ?_
    refine spec_bind (Usize.rem_spec i (by omega)) fun j hj => ?_
    rw [three] at hr hj
    refine spec_bind (ho.upto.slice_index lt) fun f hf => ?_
    refine spec_bind (Usize.rem_spec row (by simp)) fun a1 e1 => ?_
    replace e1 : a1.val = row.val % 2 := e1
    refine spec_bind (Usize.mul_spec (by simp; omega)) fun a2 e2 => ?_
    replace e2 : a2.val = 3 * a1.val := e2
    refine spec_bind (Usize.add_spec (by omega)) fun a3 e3 => ?_
    refine spec_bind (Usize.mul_spec (by rw [hN]; omega)) fun a4 e4 => ?_
    rw [hN] at e4
    refine spec_bind (Usize.div_spec row (by simp)) fun a5 e5 => ?_
    replace e5 : a5.val = row.val / 2 := e5
    refine spec_bind (Usize.add_spec (by omega)) fun a6 e6 => ?_
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, len], fun p lt' => ?_⟩
    have v : (back f).val = s.val.set a6.val f := by simp [hback]
    rw [v, getElem!_pos _ p.val (by simp [len]), List.getElem_set]
    by_cases ep : a6.val = p.val
    · rw [if_pos ep]
      exact hf.congr (congrArg y (Fin.ext (by show i.val = valueAt p; unfold valueAt; omega)))
    · rw [if_neg ep, ← getElem!_pos s.val p.val (by omega)]
      exact h p (by unfold valueAt at lt' ⊢; omega)
  · rintro it it' s e ⟨len, h⟩
    simp only [keygen.program.t_values_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, Upto.below ⟨len, fun p _ => h p (by unfold valueAt; omega)⟩⟩

theorem coords_bits : coords (bitsOf (true, true)) = ![1, 1, 0] := by
  funext c
  simp only [bitsOf, Bool.toNat_true, Nat.cast_one, el, map_one, one_mul, map_add, Pi.add_apply, coords_basis]
  rw [← map_one (algebraMap Fp F), coords_algebraMap]
  fin_cases c <;> simp
theorem wraps_loop {t : Slice U64} {t' : Vec 6 Fp} (ht : Below P t.val t') (h : Bool) :
    keygen.program.test_key_loop ⟨0#usize, t.len⟩ t h ⦃ b => b = true ↔ h = true ∧ ∀ c, (t' c).val < 2 ^ 20 * q ⦄ := by
  have len : t.len.val = 6 * 256 := by simpa using ht.length
  have hq := q_val
  have h20 : placement.QUOTIENT_BITS.val = 20 := by unfold placement.QUOTIENT_BITS; rfl
  unfold keygen.program.test_key_loop
  refine spec_mono (all_loop _ (fun j => ∀ h : j < 6 * 256, (t' ⟨j, h⟩).val < 2 ^ 20 * q) _ _ _ (by simp)
    (fun i it it' x _ lt e => ?_) fun it it' x e => ?_) fun b hb => ?_
  · simp only [keygen.program.test_key_loop.body, e, bind_tc_ok, fp_value]
    rw [len] at lt
    cases x
    · exact (spec_ok _).2 ⟨false, rfl, by simp⟩
    simp only [if_true]
    refine spec_bind (ht.upto.slice_index lt) fun f hf => ?_
    simp only [Std.lift, bind_tc_ok]
    step as ⟨c, hc⟩
    have c1 : (UScalar.cast .U64 moulin_core.field.Q).val = 8380417 := by scalar_tac
    replace hc : c.val = 2 ^ 20 * q := by rw [hc, c1, h20]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]; rfl
    refine ⟨_, rfl, ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨fun h _ => hf ▸ hc ▸ h, fun h => show f.val < c.val from hf ▸ hc ▸ h lt⟩
  · simp only [keygen.program.test_key_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [hb, len]
    exact and_congr_right fun _ => ⟨fun h j => h j (by simp) j.isLt j.isLt, fun h j _ _ _ => h _⟩
theorem test_key_spec {bits t : Slice U64} {b : F} {t' : Vec 6 Fp} (hb : Below P bits.val (coords b)) (ht : Below P t.val t') :
    keygen.program.test_key bits t ⦃ r => Tests r .KeyRefused (Accepted b t') ⦄ := by
  have same {f g : U64} {x y : Fp} (hf : Word f x) (hg : Word g y) : f = g ↔ x = y :=
    ⟨fun h => by rw [← hf.cast, ← hg.cast, h], fun h => UScalar.eq_of_val_eq (by rw [hf, hg, h])⟩
  have key : b = bitsOf (true, true) ↔ coords b 0 = 1 ∧ coords b 1 = 1 ∧ coords b 2 = 0 := by
    rw [← coords.injective.eq_iff, coords_bits, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]; rfl
  have last (h : Bool) (hh : h = true ↔ b = bitsOf (true, true)) :
      (do let h1 ← keygen.program.test_key_loop ⟨0#usize, t.len⟩ t h
          error.check error.Abort.KeyRefused h1) ⦃ r => Tests r .KeyRefused (Accepted b t') ⦄ := by
    refine spec_bind (wraps_loop ht h) fun c hc => ?_
    have e : c = true ↔ Accepted b t' := by rw [hc, hh, Accepted, Kept]; simp
    unfold error.check Tests ct.open
    rw [bind_tc_ok]
    cases c
    · exact (spec_ok _).2 (if_neg (by simpa using e)).symm
    · exact (spec_ok _).2 (if_pos (e.1 rfl)).symm
  unfold keygen.program.test_key
  simp only [moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq, bind_tc_ok]
  refine spec_bind (hb.upto.slice_index (i := 0#usize) (by decide)) fun f0 h0 => ?_
  refine spec_bind (Pₘ := fun h => h = true ↔ b = bitsOf (true, true)) ?_ last
  have e0 := same h0 fp_one
  split
  · rename_i p0
    refine spec_bind (hb.upto.slice_index (i := 1#usize) (by decide)) fun f1 h1 => ?_
    have e1 := same h1 fp_one
    split
    · rename_i p1
      refine spec_bind (hb.upto.slice_index (i := 2#usize) (by decide)) fun f2 h2 => (spec_ok _).2 ?_
      rw [decide_eq_true_eq, same h2 fp_zero, key]
      exact ⟨fun h => ⟨e0.1 (by simpa using p0), e1.1 (by simpa using p1), h⟩, fun h => h.2.2⟩
    · rename_i p1
      exact (spec_ok _).2 ⟨fun h => absurd h (by simp), fun h => absurd (by simpa using e1.2 (key.1 h).2.1) p1⟩
  · rename_i p0
    exact (spec_ok _).2 ⟨fun h => absurd h (by simp), fun h => absurd (by simpa using e0.2 (key.1 h).1) p0⟩

variable [X : Ext]
theorem seed_spec {k : keygen.program.Kept} {first x} (h : AfterSeedIs ⟨k.conversion, k.test_bits, k.t⟩ first x)
    (hs : Carries k.seed first (.refl _) (.refl _) x.2.2.2.1) :
    keygen.program.Kept.impl.seed k ⦃ r => OpensAs r.1 first (.refl _) x.2.2.2.1 (fun _ => bare 0) 0 ∧
      AfterSeedIs r.2.1 first x ∧ r.2.2 = k.shift ⦄ := by
  obtain ⟨S, hS, hx⟩ := hs
  unfold keygen.program.Kept.impl.seed
  simp only [Std.lift, bind_tc_ok]
  exact spec_bind (elements_spec hS (zero_elts 4#usize) le_rfl) fun o ho => (spec_ok _).2 ⟨opensAs_of hx ho, h, rfl⟩

theorem entry_slots_spec {m rho A} (h : MatrixIs m rho A) {j c : Usize} (r : Fin 6) (s : Fin 5) (hj : j.val = r.val)
    (hc : c.val = s.val) : keygen.program.entry_slots m j c ⦃ v => Below P v.val (entrySlots A r s) ⦄ := by
  have := usize_big
  have hN := n_val
  unfold keygen.program.entry_slots keygen.program.entry_slots_loop0
  refine spec_bind (Pₘ := fun v => Below q v.val fun i : Fin 256 => ∑ u, A r s u * root i ^ u.val) ?_ fun v hv => ?_
  · refine spec_mono (push_loop Word (fun p : alloc.vec.Vec _ => p.val) _ _ hN rfl
      (fun i it it' p lt e len => ?_) fun it it' p e => ?_) fun _ h => h.below
    · simp only [keygen.program.entry_slots_loop0.body, e, bind_tc_ok]
      refine spec_bind (Usize.mul_spec (by rw [hN]; omega)) fun a ha => ?_
      rw [hN] at ha
      refine spec_bind (Usize.add_spec (by omega)) fun b hb => ?_
      refine spec_bind (entry_spec h r s ⟨i, lt⟩ (by dsimp only; omega) hc) fun f hf => ?_
      exact spec_bind (alloc.vec.Vec.push_spec p f (by omega)) fun p' hp' => (spec_ok _).2 ⟨p', f, rfl, hp', hf⟩
    · simp only [keygen.program.entry_slots_loop0.body, e, bind_tc_ok]; rfl
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (inverse_ntt_spec (a := A r s) hv) fun w hw => ?_
  refine spec_bind (centred_loop hw rfl) fun u hu => ?_
  exact spec_bind (forward_spec hu) fun z hz => (spec_ok _).2 hz
theorem t_factors_spec {m rho A} (h : MatrixIs m rho A) : keygen.program.t_factors m ⦃ r =>
    Elts r.val (flat fun (r : Fin (256 * 2)) (k : Fin (5 + 3)) =>
      (tildeClaim A 0 (finProdFinEquiv.symm r)).a (finSumFinEquiv.symm k)) ⦄ := by
  have := usize_big
  have hN := n_val
  have h5 := part_val
  unfold keygen.program.t_factors
  refine spec_bind len_spec fun a ha => ?_
  refine spec_bind (Usize.mul_spec (by rw [ha, h5]; omega)) fun _ _ => ?_
  refine spec_bind len_spec fun a2 h2 => ?_
  refine spec_bind (Usize.div_spec a2 (by omega)) fun a3 h3 => ?_
  rw [h2, hN] at h3
  refine spec_bind (Usize.mul_spec (by rw [h5]; omega)) fun a4 h4 => ?_
  rw [h3, h5] at h4
  refine spec_bind (Pₘ := fun v => Below P v.val (flat (flat (entrySlots A)))) ?_ fun v hv => ?_
  · unfold keygen.program.t_factors_loop0
    refine spec_mono (fill_upto Word (fun p : alloc.vec.Vec _ => p.val) 256 (flat (flat (entrySlots A))) _ (n := 30) h4 rfl
      (fun i it it' p lt e hp => ?_) fun it it' p e => ?_) fun _ h => Upto.below h
    · simp only [keygen.program.t_factors_loop0.body, e, bind_tc_ok]
      refine spec_bind (Usize.div_spec i (by omega)) fun r hr => ?_
      refine spec_bind (Usize.rem_spec i (by omega)) fun s hs => ?_
      rw [h5] at hr hs
      refine spec_bind (entry_slots_spec h ⟨r, by omega⟩ ⟨s, by omega⟩ rfl rfl) fun u hu => ?_
      refine spec_bind (extend_spec' _ (fun _ => rfl) p u.deref (by rw [hp.1]; simp [hu.length]; omega)) fun p' hp' =>
        (spec_ok _).2 ⟨p', rfl, ?_⟩
      rw [hp']
      refine hp.append (by simpa using hu.length) fun k hk _ => ?_
      rw [flat_eq _ _ ⟨r.val * 5 + s.val, by omega⟩ ⟨k, hk⟩ (by dsimp only; omega), flat_eq _ _ ⟨r, by omega⟩ ⟨s, by omega⟩ rfl]
      simpa using hu.at ⟨k, hk⟩
    · simp only [keygen.program.t_factors_loop0.body, e, bind_tc_ok]; rfl
  refine spec_bind (Usize.mul_spec (by rw [rows_val, masks_val]; omega)) fun _ _ => ?_
  refine spec_bind (Usize.mul_spec (by rw [rows_val, masks_val]; omega)) fun b hb => ?_
  exact factors_loop hv (by rw [hb, rows_val, masks_val]) rfl
theorem claims_spec {k first x} (h : AfterSeedIs k first x) {m rho A} (hm : MatrixIs m rho A) {w g} (hw : WeightsAre w g)
    {sums : Slice U64} {a db} (hs : Below P sums.val (wideValues (a, db))) :
    keygen.program.AfterSeed.claims k m w sums ⦃ r => ∃ o₀ o₁ o₂, r.val = [o₀, o₁, o₂] ∧
      OpensAs o₀ first (.refl (Fin 1)) (fun _ => x.2.2.2.2.1) (fun _ => bitsClaim 0) 0 ∧
      OpensAs o₁ first (.refl _) x.2.2.1 (convClaim g 0) (fun ι => group (shift g 0 db) ι) ∧
      OpensAs o₂ first finProdFinEquiv x.2.2.2.2.2 (tildeClaim A 0) 0 ⦄ := by
  obtain ⟨S, hS, hx⟩ := h.bits
  obtain ⟨T, hT, hy⟩ := h.tilde
  unfold keygen.program.AfterSeed.claims
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (elements_spec hS (zero_elts 1#usize) (by decide)) fun o₀ h0 => ?_
  refine spec_bind (Refine.MoulinUnaided.claims_spec (D := 0) h.conversion hw hs (s1_zero ▸ zero_words 1280#usize)) fun o₁ h1 => ?_
  refine spec_bind (t_factors_spec hm) fun f hf => ?_
  refine spec_bind (combine_spec hT (zero_elts 512#usize) hf) fun o₂ h2 => (spec_ok _).2 ⟨o₀, o₁, o₂, rfl, ?_, h1, opensAs_of hy h2⟩
  refine opensAs_of hx (c := fun _ => bitsClaim 0) ?_
  have e : (fun (_ : Fin 1) (k : Fin 2) => basis (k.castLE (by decide))) = fun _ k => (bitsClaim 0).a k := by
    funext _ k
    fin_cases k
    · exact coords.injective (by
        show coords (basis 0) = coords 1
        rw [← map_one (algebraMap Fp F), coords_algebraMap]; funext c; rw [coords_basis]; fin_cases c <;> rfl)
    · rfl
  exact e ▸ h0
theorem t_values_spec {o : Slice U64} {y : Fin 1536 → Fp} (ho : Below P o.val y) : keygen.program.t_values o ⦃ r =>
    ∃ t : Vec 6 Fp, Below P r.val t ∧ ∀ g, slotsAt t g = group y (finProdFinEquiv g) ⦄ := by
  unfold keygen.program.t_values
  refine spec_bind len_spec fun a ha => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ a rfl) fun s hs => ?_
  refine spec_bind len_spec fun b hb => ?_
  refine spec_bind (values_loop ho hb (by rw [hs.1]; simpa using ha)) fun v hv => ?_
  obtain ⟨t, ht⟩ := slots_surjective (n := 6) fun p => y ⟨valueAt p, by unfold valueAt; omega⟩
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (inverse_each_spec (v := t) (ht ▸ hv)) fun r hr => (spec_ok _).2 ⟨t, hr, fun g => coords.injective (funext fun c => ?_)⟩
  have gl : (finProdFinEquiv g).val = g.2.val + 2 * g.1.val := rfl
  rw [coords_group _ c (by omega), slotsAt, LinearEquiv.apply_symm_apply]
  have := congrFun ht (finProdFinEquiv (finProdFinEquiv (g.2, c), g.1))
  have e := finProdFinEquiv.symm_apply_apply (finProdFinEquiv (g.2, c), g.1)
  rw [slots, show Fin.divNat _ = _ from congrArg Prod.fst e, show Fin.modNat _ = _ from congrArg Prod.snd e] at this
  refine this.trans (congrArg y (Fin.ext ?_))
  show valueAt (g.1.val + 256 * (c.val + 3 * g.2.val)) = 3 * (g.2.val + 2 * g.1.val) + c.val
  unfold valueAt; omega
end KeyEnd

variable [X : Ext]
theorem keyEnd : KeyEnd :=
  ⟨fun _ _ => rfl, fun _ _ _ h hs => KeyEnd.seed_spec h hs, fun _ _ _ _ _ _ _ _ _ _ _ h hm hw hs => KeyEnd.claims_spec h hm hw hs,
    fun _ _ ho => KeyEnd.t_values_spec ho, fun _ _ _ _ hb ht => KeyEnd.test_key_spec hb ht⟩
end Refine.MoulinUnaided
