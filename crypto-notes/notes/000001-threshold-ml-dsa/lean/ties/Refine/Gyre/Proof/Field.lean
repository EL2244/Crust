import Refine.Gyre.Proof.Basic
import Refine.Gyre.Proof.Numbers
/-! # Powers, inverses and the tests on public values -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
variable {x : U32} {v : Fq}

theorem pow_is (hx : Is x v) (e : U32) : field.pow x e ⦃ r => Is r (v ^ e.val) ⦄ := by
  unfold field.pow field.pow_loop
  refine loop.spec_decr_nat (fun s : U32 × U32 × U32 => s.2.2.val)
    (fun s => ∃ a b, Is s.1 a ∧ Is s.2.1 b ∧ a * b ^ s.2.2.val = v ^ e.val) _ _ _ ?_ ⟨1, v, is_one, hx, one_mul _⟩
  rintro ⟨r, b, k⟩ ⟨a, c, ha, hc, h⟩
  dsimp only at ha hc h
  show field.pow_loop.body r b k ⦃ _ ⦄
  unfold field.pow_loop.body
  split
  · step as ⟨i, hi⟩
    have key : (if i = 1#u32 then mldsa.ring.mul r b else ok r) ⦃ r' => Is r' (a * c ^ (k.val % 2)) ⦄ := by
      split
      · rename_i e1
        have : k.val % 2 = 1 := by rw [← hi, e1]; rfl
        rw [this, pow_one]; exact mul_is ha hc
      · rename_i e1
        have : k.val % 2 = 0 := by
          have : i.val ≠ 1 := fun e => e1 (UScalar.eq_of_val_eq e)
          omega
        rw [this, pow_zero, mul_one]; simpa using ha
    refine spec_bind key fun r' hr' => spec_bind (mul_is hc hc) fun b' hb' => ?_
    step as ⟨k', hk'⟩
    refine ⟨⟨_, _, hr', hb', ?_⟩, by scalar_tac⟩
    rw [hk', ← h, mul_assoc, ← pow_two, ← pow_mul, ← pow_add, Nat.mod_add_div]
  · have : k.val = 0 := by scalar_tac
    rw [this, pow_zero, mul_one] at h
    simpa [h] using ha
theorem inverse_is (hx : Is x v) : field.inverse x ⦃ r => Is r v⁻¹ ⦄ := by
  unfold field.inverse
  have hq := Mldsa.Q_val
  step as ⟨i, hi⟩
  refine spec_mono (pow_is hx i) fun r hr => hr.of_eq ?_
  rw [show i.val = 8380415 by omega]
  rcases eq_or_ne v 0 with rfl | h0
  · simp
  · exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact fermat h0)
theorem is_non_residue_spec (hx : Is x v) : field.is_non_residue x ⦃ b => b = true ↔ ¬ IsSquare v ⦄ := by
  unfold field.is_non_residue
  have hq := Mldsa.Q_val
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine spec_bind (pow_is hx j) fun r hr => ?_
  step as ⟨k, hk⟩
  have h1 : Is k (-1) := is_iff.2 (by rw [show k.val = 8380416 by omega]; rfl)
  rw [nonResidue_iff, show (q - 1) / 2 = j.val by unfold q; omega, ← hr.eq_iff h1]
  simp
theorem inverse_cube_root_spec (hx : Is x v) (h0 : v ≠ 0) : field.inverse_cube_root x ⦃ o =>
    (o.isSome ↔ ∃ s, s ^ 3 = v) ∧ ∀ r ∈ o, Is r (v ^ 1862315)⁻¹ ⦄ := by
  unfold field.inverse_cube_root
  have hq := Mldsa.Q_val
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have ej : j.val = q - 1 - 1862315 := (show j.val = 6518101 by rw [hj, hi, hq]).trans (by norm_num [q])
  refine spec_bind (pow_is hx j) fun r hr => spec_bind (mul_is hr hr) fun a ha => spec_bind (mul_is hr hx) fun b hb =>
    spec_bind (mul_is ha hb) fun c hc => ?_
  have h3 := inverse_cube h0
  rw [← ej] at h3
  have key := (hc.eq_iff is_one).trans h3.1
  split
  · rename_i e
    simp only [spec_ok, Option.isSome_some, true_iff, Option.mem_def, Option.some.injEq, forall_eq']
    exact ⟨key.1 e, hr.of_eq h3.2.1⟩
  · rename_i e
    simp only [spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, Option.mem_def, reduceCtorEq, IsEmpty.forall_iff,
      implies_true, and_true]
    exact fun h => e (key.2 h)
theorem inverses_spec {a : Slice U32} {n : ℕ} {f : ℕ → Fq} (ha : Has a.val n f) (h0 : ∀ i < n, f i ≠ 0) (hn : n < 2 ^ 31) :
    field.inverses a ⦃ r => Has r.val n fun i => (f i)⁻¹ ⦄ := by
  unfold field.inverses field.inverses_loop0 field.inverses_loop1
  have hl : (Slice.len a).val = n := ha.1
  let P (i : ℕ) : Fq := ∏ j ∈ Finset.range i, f j
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32 × U32) => Has s.1.val k P ∧ Is s.2 (P k))
    (fun s => Has s.1.val n P ∧ Is s.2 (P n)) _ _ _ (by simp) ⟨has_nil, is_one⟩ ?_ ?_) ?_
  · rintro i it it' ⟨o, r⟩ hi e ⟨h1, h2⟩
    simp only [field.inverses_loop0.body, e, bind_tc_ok]
    refine spec_bind (push_has h1 h2 (by omega)) fun o' ho => spec_bind (read_slice ha.reads rfl (by omega)) fun y hy =>
      spec_bind (mul_is h2 hy) fun r' hr => ?_
    exact (spec_ok _).2 ⟨_, rfl, ho, hr.of_eq (Finset.prod_range_succ _ _).symm⟩
  · rintro it it' ⟨o, r⟩ e h
    simp only [field.inverses_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ h⟩
  rintro ⟨o, r⟩ ⟨h1, h2⟩
  refine spec_bind (inverse_is h2) fun b hb => ?_
  have hP (i : ℕ) (hi : i ≤ n) : P i ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj => h0 j (by have := Finset.mem_range.1 hj; omega)
  refine index_loop _ (fun k (s : alloc.vec.Vec U32 × U32) =>
    Has s.1.val n (fun i => if i + k < n then P i else (f i)⁻¹) ∧ Is s.2 (P (n - k))⁻¹) _ _ _ _ (by simp)
    ⟨h1.congr fun i hi => (if_pos (by simpa using hi)).symm, hb⟩ ?_ ?_
  · rintro j it it' ⟨o, b⟩ hj e ⟨h3, h4⟩
    simp only [field.inverses_loop1.body, e, bind_tc_ok]
    dsimp only at h3 h4
    step as ⟨i1, e1⟩
    step as ⟨i, ei⟩
    have hi : i.val + j.val + 1 = n := by scalar_tac
    refine spec_bind (read_vec h3.reads rfl (by omega)) fun y hy => spec_bind (mul_is hy h4) fun z hz => ?_
    have := h3.1
    step as ⟨w, back, _, eb⟩
    refine spec_bind (read_slice ha.reads rfl (by omega)) fun c hc => spec_bind (mul_is h4 hc) fun b' hb' => ?_
    have e2 : P (n - j.val) = P i.val * f i.val := by rw [show n - j.val = i.val + 1 by omega]; exact Finset.prod_range_succ _ _
    have n1 := hP i.val (by omega); have n2 := h0 i.val (by omega)
    refine (spec_ok _).2 ⟨_, rfl, ?_, hb'.of_eq ?_⟩
    · rw [eb]
      show Has (o.set i z).val _ _
      rw [alloc.vec.Vec.set_val_eq]
      refine (h3.set (i := i.val) hz).congr fun k hk => ?_
      by_cases c : k = i.val
      · subst c
        rw [Function.update_self, if_pos (by omega), if_neg (by omega), e2]; field_simp
      · rw [Function.update_of_ne c]
        exact if_congr (by omega) rfl rfl
    · rw [e2, show n - (j.val + 1) = i.val by omega]; field_simp
  · rintro it it' ⟨o, b⟩ e ⟨h3, -⟩
    simp only [field.inverses_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h3.congr fun i _ => if_neg (by omega)⟩
end Refine.Gyre
