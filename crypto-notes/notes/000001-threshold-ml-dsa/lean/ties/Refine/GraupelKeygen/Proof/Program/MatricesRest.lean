import Refine.GraupelKeygen.Proof.Program.MatricesCode
/-! # Remainders modulo the cyclotomic polynomial in src/slots.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout graupel_keygen
open Polynomial (X C cyclotomic monomial)
open Refine.MoulinUnaided.Prog.Pl (push_is add_is mul_is sub_is rem_is array_at)

theorem phi_coeff (k : ℕ) : (cyclotomic 77 Fp).coeff k = ((table.getD k 0 : ℤ) : Fp) := by
  rw [cyclotomic_eq, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by simpa [table] using h)]; simp
theorem phi_high {k : ℕ} (h : 61 ≤ k) : (cyclotomic 77 Fp).coeff k = 0 := by
  rw [phi_coeff, List.getD_eq_default _ _ (by simpa [table] using h)]; simp
theorem phi_top : (cyclotomic 77 Fp).coeff 60 = 1 := by rw [phi_coeff]; simp [table]
/-- The polynomial with the coefficients x below 119. -/
def poly (x : ℕ → Fp) : Polynomial Fp := ∑ i ∈ range 119, monomial i (x i)
theorem poly_coeff (x : ℕ → Fp) (d : ℕ) : (poly x).coeff d = if d < 119 then x d else 0 := by
  simp only [poly, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, sum_ite_eq', mem_range]
/-- The coefficients less y X ^ a times the polynomial. -/
def taken (x : ℕ → Fp) (a : ℕ) (y : Fp) (d : ℕ) : Fp := x d - y * if a ≤ d then (cyclotomic 77 Fp).coeff (d - a) else 0
theorem poly_taken (x : ℕ → Fp) {a : ℕ} (ha : a + 60 < 119) (y : Fp) :
    poly (taken x a y) = poly x - C y * (X ^ a * cyclotomic 77 Fp) := by
  ext d
  rw [Polynomial.coeff_sub, poly_coeff, poly_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', taken]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · rw [phi_high (by omega)]; simp
  · simp
theorem mod_eq {x : ℕ → Fp} {e : ℕ} (high : ∀ i, 60 ≤ i → i < 119 → x i = 0) (h : cyclotomic 77 Fp ∣ X ^ e - poly x) {d : ℕ}
    (hd : d < 60) : (Polynomial.modByMonic (X ^ e) (cyclotomic 77 Fp)).coeff d = x d := by
  have m := Polynomial.cyclotomic.monic 77 Fp
  have deg : (poly x).degree < (cyclotomic 77 Fp).degree := by
    rw [Polynomial.degree_cyclotomic, show Nat.totient 77 = 60 by decide +kernel]
    refine (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun k hk => ?_
    rw [poly_coeff]; split_ifs with c
    · exact high k hk c
    · rfl
  rw [Polynomial.modByMonic_eq_of_dvd_sub m h, (Polynomial.modByMonic_eq_self_iff m).2 deg, poly_coeff, if_pos (by omega)]

variable [Ext]
theorem take_multiple_spec {s : Slice U64} {x} (h : Fps s.val 119 x) {a : Usize} (ha : a.val + 60 < 119) {c y} (hc : Word c y) :
    slots.take_multiple s a c ⦃ r => Fps r.val 119 (taken x a.val y) ⦄ := by
  have tab : ∀ f < 61, slots.CYCLOTOMIC.val[f]!.val = table.getD f 0 := by unfold slots.CYCLOTOMIC; decide +kernel
  unfold slots.take_multiple slots.take_multiple_loop
  refine spec_bind (add_is (n := 61) (by rw [units_val]; rfl) (by norm_num)) fun b hb => ?_
  refine index_loop _ (fun t (r : Slice U64) => Fps r.val 119 fun d =>
      x d - y * if a.val ≤ d ∧ d < a.val + t then (cyclotomic 77 Fp).coeff (d - a.val) else 0) _ _ _ _ (by simp)
    (h.congr fun d _ => by rw [if_neg (by simp)]; simp) (fun f it it' r hf e hr => ?_) fun it it' r e hr => ?_
  · rw [hb] at hf
    simp only [slots.take_multiple_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (add_is (n := a.val + f.val) rfl (by omega)) fun i hi => ?_
    refine spec_bind (slice_read r (by rw [hr.1]; omega)) ?_
    rintro _ rfl
    refine spec_bind (array_at _ (by simpa using hf)) ?_
    rintro _ rfl
    refine spec_bind (fp_from_i64 _) fun t ht => spec_bind (fp_mul hc ht) fun u hu => ?_
    refine spec_bind (fp_sub (hr.2 i (by omega)) hu) fun w hw => ?_
    refine spec_bind (add_is (n := a.val + f.val) rfl (by omega)) fun j hj => ?_
    refine spec_bind (slice_set r (by rw [hr.1]; omega) w) fun r' h' => spec.ret ⟨r', rfl, ?_⟩
    rw [h']
    refine (hr.set (by omega) hw).congr fun d _ => ?_
    by_cases c : d = j.val
    · subst c
      rw [Function.update_self, hi, hj]
      beta_reduce
      rw [if_neg (by omega), if_pos (by omega), tab f hf, ← phi_coeff, Nat.add_sub_cancel_left]
      simp
    · rw [Function.update_of_ne c]
      exact congrArg (fun z => x d - y * z) (if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl)
  · simp only [slots.take_multiple_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨r, rfl, hr.congr fun d _ => ?_⟩
    rw [taken, hb]
    by_cases c : a.val ≤ d
    · by_cases c' : d < a.val + 61
      · rw [if_pos ⟨c, c'⟩, if_pos c]
      · rw [if_neg (by omega), if_pos c, phi_high (by omega)]
    · rw [if_neg (by omega), if_neg c]
theorem reduced_power_spec {e : Usize} (he : e.val < 119) : slots.reduced_power e ⦃ v =>
    Fps v.val 60 fun d => (Polynomial.modByMonic (X ^ e.val) (cyclotomic 77 Fp)).coeff d ⦄ := by
  unfold slots.reduced_power slots.reduced_power_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z hz => ?_
  have z0 : Fps z.val 119 0 := ⟨by simp [hz.1, points_val], fun i hi => by
    rw [hz.1, points_val, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]; exact fp_zero⟩
  refine spec_bind (vec_cell z (by rw [z0.1]; exact he)) ?_
  rintro ⟨_, back⟩ ⟨-, hback⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (sub_is (n := 59) (by rw [points_val, units_val])) fun b hb => ?_
  refine spec_bind (index_loop _ (fun t (v : alloc.vec.Vec U64) => ∃ x, Fps v.val 119 x ∧
      (∀ i, 119 ≤ i + t → i < 119 → x i = 0) ∧ cyclotomic 77 Fp ∣ X ^ e.val - poly x)
    (fun v : alloc.vec.Vec U64 => ∃ x, Fps v.val 119 x ∧ (∀ i, 60 ≤ i → i < 119 → x i = 0) ∧ cyclotomic 77 Fp ∣ X ^ e.val - poly x)
    _ _ _ (by simp) ?_ (fun t it it' v ht en ⟨x, hx, high, dvd⟩ => ?_) fun it it' v en ⟨x, hx, high, dvd⟩ => ?_) ?_
  · refine ⟨_, hback _ ▸ z0.set he fp_one, fun i h1 h2 => by simp at h1; omega, ?_⟩
    rw [show poly (Function.update 0 e.val 1) = X ^ e.val from Polynomial.ext fun d => by
      rw [poly_coeff, Polynomial.coeff_X_pow]
      by_cases c : d = e.val
      · subst c; simp [he]
      · simp [c], sub_self]
    exact dvd_zero _
  · rw [hb] at ht
    simp only [slots.reduced_power_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (sub_is (n := 118) (by rw [points_val]; rfl)) fun i hi => ?_
    refine spec_bind (sub_is (n := 118 - t.val) (by omega)) fun d hd => ?_
    refine spec_bind (vec_read v (by rw [hx.1]; omega)) ?_
    rintro _ rfl
    simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (sub_is (n := 58 - t.val) (by rw [units_val]; omega)) fun a ha => ?_
    refine spec_bind (take_multiple_spec (x := x) hx (by omega) (hx.2 d (by omega))) fun r hr => spec.ret ⟨_, rfl, _, hr, fun i h1 h2 => ?_, ?_⟩
    · rw [taken, if_pos (by omega)]
      by_cases c : i = d.val
      · rw [c, show d.val - a.val = 60 by omega, phi_top]; simp
      · rw [high i (by omega) h2, phi_high (by omega)]; simp
    · rw [poly_taken x (by omega), ← sub_add]
      exact dvd_add dvd ((dvd_mul_left _ _).mul_left _)
  · simp only [slots.reduced_power_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨v, rfl, x, hx, fun i h1 h2 => high i (by omega) h2, dvd⟩
  · rintro v ⟨x, hx, high, dvd⟩
    refine spec_mono (alloc.vec.Vec.truncate_spec _ _ _) fun r hr => ⟨by rw [hr, units_val, List.length_take, hx.1]; rfl, fun d hd => ?_⟩
    beta_reduce
    rw [mod_eq high dvd hd, hr, units_val, show (v.val.take 60)[d]! = v.val[d]! by
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos hd]]
    exact hx.2 d (by omega)
theorem clone_row (v : alloc.vec.Vec U64) : alloc.vec.CloneVec.clone moulin_core.field.Fp.Insts.CoreCloneClone v = ok v :=
  Prog.clone_vec _ _ fun _ => rfl
theorem reduced_powers_spec {s : Slice Usize} {n : ℕ} {e : ℕ → ℕ} (len : s.val.length = n) (hn : n ≤ 119)
    (hs : ∀ j < n, s.val[j]!.val = e j ∧ e j < 119) : slots.reduced_powers s ⦃ v => Mat v.val (reduced (n := n) e) ⦄ := by
  let r (d j : ℕ) : Fp := (Polynomial.modByMonic (X ^ e j) (cyclotomic 77 Fp)).coeff d
  have sl : s.len.val = n := by simpa using len
  unfold slots.reduced_powers slots.reduced_powers_loop0
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z hz => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (clone_row z)) fun o ho => ?_
  refine index_loop _ (fun t (v : alloc.vec.Vec (alloc.vec.Vec U64)) => Grid v.val 60 n fun d j => if j < t then r d j else 0) _ _ _ _
    (by simp) ⟨by simp [ho.1, units_val], fun i hi => ?_⟩ (fun j it it' v hj en h => ?_) fun it it' v en h => ?_
  · rw [ho.1, units_val, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]
    refine ⟨by simp [hz.1, len], fun t ht => ?_⟩
    rw [hz.1, sl, getElem!_pos _ _ (by simpa using ht), List.getElem_replicate]; simpa using fp_zero
  · rw [sl] at hj
    simp only [slots.reduced_powers_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair, slots.reduced_powers_loop0_loop0]
    refine spec_bind (slice_read s (len ▸ hj)) ?_
    rintro _ rfl
    refine spec_bind (reduced_power_spec ((hs j hj).1 ▸ (hs j hj).2)) fun col hc => ?_
    rw [(hs j hj).1] at hc
    refine spec_bind (index_loop _ (fun t (v : alloc.vec.Vec (alloc.vec.Vec U64)) => Grid v.val 60 n fun d c =>
        if c < j.val ∨ c = j.val ∧ d < t then r d c else 0)
      (fun v : alloc.vec.Vec (alloc.vec.Vec U64) => Grid v.val 60 n fun d c => if c < j.val + 1 then r d c else 0) _ _ _ (by simp)
      (h.congr fun d _ c _ => by simp) (fun d it it' v hd en h => ?_) fun it it' v en h => ?_) fun v h => spec.ret ⟨v, rfl, h⟩
    · rw [units_val] at hd
      simp only [slots.reduced_powers_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (vec_read col (hc.1 ▸ hd)) ?_
      rintro _ rfl
      refine spec_bind (vec_cell v (h.1 ▸ hd)) ?_
      rintro ⟨_, back⟩ ⟨rfl, hback⟩
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (vec_cell _ ((h.2 d hd).1 ▸ hj)) ?_
      rintro ⟨_, back'⟩ ⟨-, hback'⟩
      refine spec.ret ⟨_, rfl, ?_⟩
      dsimp only at hback hback' ⊢
      rw [hback]
      refine (h.set hd hj (hc.2 d hd) (hback' _)).congr fun i _ c _ => ?_
      by_cases q : i = d.val ∧ c = j.val
      · rw [if_pos q, if_pos (by omega), q.1, q.2]
      · rw [if_neg q]; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
    · simp only [slots.reduced_powers_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec.ret ⟨v, rfl, h.congr fun d hd c _ => ?_⟩
      rw [units_val]; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  · simp only [slots.reduced_powers_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨v, rfl, h.mat fun d j => by rw [sl, if_pos j.2]; rfl⟩
end Refine.GraupelKeygen.Program
