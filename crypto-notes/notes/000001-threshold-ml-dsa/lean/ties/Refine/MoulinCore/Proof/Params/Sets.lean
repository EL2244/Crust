import Refine.MoulinCore.Proof.Params.Base
namespace Refine.Moulin
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result

theorem wide_small_spec : params.WIDE_SMALL ⦃ c => c.id.val = 32 ∧ c.signers.val = 32 ∧ c.key = .Wide ⦄ := by
  unfold params.WIDE_SMALL gauss.Gaussian.plus
  step*
theorem wide_large_spec : params.WIDE_LARGE ⦃ c => c.id.val = 128 ∧ c.signers.val = 128 ∧ c.key = .Wide ⦄ := by
  unfold params.WIDE_LARGE gauss.Gaussian.plus
  step*
/-- The four sets, with their numbers, their largest committees and their keys. The first two are the game's rows. -/
theorem param_sets_spec : params.PARAM_SETS ⦃ a => ∃ x y u v, a.val = [x, y, u, v] ∧ ClassReads x .c32 ∧ ClassReads y .c128 ∧
    a.val.map (fun c => (c.id.val, c.signers.val, c.key)) = [(1, 40, .Fips204), (2, 128, .Fips204), (32, 32, .Wide), (128, 128, .Wide)] ⦄ := by
  unfold params.PARAM_SETS
  refine spec_bind fips_small_spec fun x hx => spec_bind fips_large_spec fun y hy =>
    spec_bind wide_small_spec fun u hu => spec_bind wide_large_spec fun v hv => (spec_ok _).2 ⟨x, y, u, v, rfl, hx.1, hy.1, ?_⟩
  simp [Array.make, hx.2, hy.2, hu, hv]

/-- named gives the first set with this number. -/
theorem named_spec {a} (e : params.PARAM_SETS = ok a) (n : Usize) :
    params.named n ⦃ r => r = a.val.find? (·.id.val = n.val) ⦄ := by
  have len : a.val.length = 4 := a.property
  unfold params.named params.named_loop
  refine loop.spec_decr_nat (fun i => 4 - i.val)
    (fun i => i.val ≤ 4 ∧ a.val.find? (·.id.val = n.val) = (a.val.drop i.val).find? (·.id.val = n.val)) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro i ⟨hi, hj⟩
  unfold params.named_loop.body
  simp only [e, bind_tc_ok, Std.lift]
  split <;> rename_i c
  · have lt : i.val < a.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons lt, List.find?_cons] at hj
    step as ⟨p, ep⟩
    have ec : (UScalar.cast .Usize p.id).val = p.id.val := usize_of_u32 rfl
    split <;> rename_i d
    · step as ⟨p1, e1⟩
      rw [hj, ← ep, show decide (p.id.val = n.val) = true by rw [← d, ec]; simp, e1, ep]
    · step as ⟨j, ej⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hj, ← ep, show decide (p.id.val = n.val) = false from
        decide_eq_false fun h => d (UScalar.eq_of_val_eq (ec.trans h)), ej]
  · have ge : a.val.length ≤ i.val := by scalar_tac
    simp only [spec_ok]
    rw [hj, List.drop_of_length_le ge]; rfl

deriving instance DecidableEq for params.KeyDist
theorem key_eq (x y : params.KeyDist) : params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq x y = ok (decide (x = y)) := by
  cases x <;> cases y <;> simp [params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq, read_discriminant, params.KeyDist.read_discriminant]
/-- for_signers gives the first set for keys of FIPS 204 that serves so many signers, and none for a wide key. -/
theorem for_signers_spec {a} (e : params.PARAM_SETS = ok a) (key : params.KeyDist) (n : Usize) :
    params.for_signers key n ⦃ r => r = a.val.find? fun c => c.key = key ∧ key = .Fips204 ∧ n.val ≤ c.signers.val ⦄ := by
  have len : a.val.length = 4 := a.property
  unfold params.for_signers params.for_signers_loop
  simp only [e, bind_tc_ok, Std.lift]
  refine loop.spec_decr_nat (fun x => x.2.val)
    (fun x => x.2.val ≤ 4 ∧ x.1 = (a.val.drop x.2.val).find? fun c => c.key = key ∧ key = .Fips204 ∧ n.val ≤ c.signers.val) _ _ _ ?_
    ⟨by simp, by simp [List.drop_of_length_le len.le]⟩
  rintro ⟨found, i⟩ ⟨hi, hj⟩
  dsimp only at hi hj
  unfold params.for_signers_loop.body
  simp only [e, bind_tc_ok, Std.lift, key_eq]
  split <;> rename_i c
  · step as ⟨j, ej⟩
    have lt : j.val < a.val.length := by scalar_tac
    step as ⟨p, ep⟩
    have ec : (UScalar.cast .Usize p.signers).val = p.signers.val := usize_of_u32 rfl
    have cons : (a.val.drop j.val).find? (fun c => decide (c.key = key ∧ key = .Fips204 ∧ n.val ≤ c.signers.val)) =
        if p.key = key ∧ key = .Fips204 ∧ n.val ≤ p.signers.val then some p else found := by
      rw [List.drop_eq_getElem_cons lt, List.find?_cons, ← ep, show j.val + 1 = i.val by scalar_tac, ← hj]
      by_cases h : p.key = key ∧ key = .Fips204 ∧ n.val ≤ p.signers.val <;> simp only [h, decide_true, decide_false, if_true, if_false, and_self]
    split <;> rename_i d
    · split <;> rename_i f
      · split <;> rename_i d'
        · exact (spec_ok _).2 ⟨by scalar_tac, by rw [cons, if_pos ⟨of_decide_eq_true d, of_decide_eq_true f, ec ▸ d'⟩], by scalar_tac⟩
        · exact (spec_ok _).2 ⟨by scalar_tac, by rw [cons, if_neg fun h => d' (show n.val ≤ _ from ec ▸ h.2.2)], by scalar_tac⟩
      · exact (spec_ok _).2 ⟨by scalar_tac, by rw [cons, if_neg fun h => f (decide_eq_true h.2.1)], by scalar_tac⟩
    · exact (spec_ok _).2 ⟨by scalar_tac, by rw [cons, if_neg fun h => d (decide_eq_true h.1)], by scalar_tac⟩
  · simp only [spec_ok]
    rw [hj, show i.val = 0 by scalar_tac]; rfl
/-- The two narrow sets, and the smaller one that serves so many signers. -/
theorem narrow_spec : ∃ x y, params.FIPS_SMALL_NARROW = ok x ∧ params.FIPS_LARGE_NARROW = ok y ∧ x.id.val = 3 ∧ y.id.val = 4 ∧
    ∀ n : Usize, params.narrow_for_signers n = ok (if n.val ≤ 70 then some x else if n.val ≤ 128 then some y else none) := by
  obtain ⟨x, ex, x1, x2⟩ := spec_imp_exists (show params.FIPS_SMALL_NARROW ⦃ c => c.id.val = 3 ∧ c.signers.val = 70 ⦄ by
    unfold params.FIPS_SMALL_NARROW gauss.Gaussian.plus; step*)
  obtain ⟨y, ey, y1, y2⟩ := spec_imp_exists (show params.FIPS_LARGE_NARROW ⦃ c => c.id.val = 4 ∧ c.signers.val = 128 ⦄ by
    unfold params.FIPS_LARGE_NARROW gauss.Gaussian.plus; step*)
  refine ⟨x, y, ex, ey, x1, y1, fun n => ?_⟩
  have a : (UScalar.cast .Usize x.signers).val = 70 := (usize_of_u32 rfl).trans x2
  have b : (UScalar.cast .Usize y.signers).val = 128 := (usize_of_u32 rfl).trans y2
  simp only [params.narrow_for_signers, ex, ey, bind_tc_ok, Std.lift, UScalar.le_equiv, a, b]
  split_ifs <;> rfl
end Refine.Moulin
