import Refine.Frazil.Proof.Keygen
import Refine.SeedEngine.Proof.Sealed.Process
/-! # The start of a sealed key generation -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open Refine.Frazil.Proof

/-- The start once the list has passed. -/
theorem sealed_listed [Ext] (W : Words64) (p on k kems) (fresh kid : Std.Array U8 64#usize) (x y k') (el : keygen.listed k kems = ok true)
    (hk : EitherBy on k) (e : plannedOn p k.terms = .ok x) (ek : bytes kid.val = standIn p k.terms)
    (es : seed_engine.name.Salt.sealed k kid kid fresh = .ok (y, k')) : keygen.Keygen.sealed p k kems fresh ⦃ r k'' =>
    if ¬ Guarded p ∨ namedSet p ≠ 0 ∨ ¬ OnFamily k p ∨ k.origin ≠ .Run then r = .Err .Order ∧ k'' = k else match (generalizing := false) x, y with
    | .Err e, _ => r = .Err e ∧ k'' = k
    | .Ok _, .Err e => r = .Err e ∧ k'' = k'
    | .Ok (plan, l), .Ok s => k'' = k' ∧ ∃ K out, r = .Ok (K, out) ∧ Waits p k' plan l s K out ⦄ := by
  unfold keygen.Keygen.sealed
  rw [el, bind_tc_ok, if_pos rfl, guarded_eq, bind_tc_ok]
  by_cases g : Guarded p
  swap
  · simp [g]
  rw [if_pos (decide_eq_true g)]
  step as ⟨i, hi⟩
  split
  · have : namedSet p ≠ 0 := by scalar_tac
    simp [this]
  have z : namedSet p = 0 := by scalar_tac
  step with fits_keys_on p k as ⟨c, hc⟩
  by_cases fam : OnFamily k p
  swap
  · rw [if_neg (mt hc.1 fam)]; simp [fam]
  rw [if_pos (hc.2 fam), seed_engine.keys.Keys.impl.origin, bind_tc_ok, Refine.SeedEngine.Proof.Store.origin_ne, bind_tc_ok]
  by_cases eo : k.origin = .Run
  swap
  · simp [eo, Ne.symm eo]
  simp only [eo, g, z, fam, ne_eq, not_true, or_self, if_false, decide_true, decide_false, Bool.not_true, Bool.false_eq_true]
  step with program_on_spec p k.terms x e as ⟨r, hr, hs⟩
  subst hr
  rcases r with ⟨plan, l⟩ | a
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch, passed_on]
  obtain ⟨h1, h2, h3⟩ := hs _ rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with stand_in_spec p k.terms h1 (valid_on h1 h2) as ⟨a, ha⟩
  obtain rfl : a = kid := array_inj (ha.trans ek.symm)
  rw [es, bind_tc_ok]
  rcases y with s | a
  swap
  · simp [passed_on]
  have hk' : EitherBy on k' := by
    have := Refine.SeedEngine.Proof.Sealed.salts_holds k a a fresh
    rw [es, spec_ok, uncurry'_pair] at this
    split at this
    · cases this.1
    rename_i u eu
    obtain ⟨_, _, -, rfl, -⟩ := this
    have eu := (Option.filter_eq_some_iff.1 eu).1
    rcases hk with h | ⟨rfl, h⟩
    · rw [h.plain] at eu; cases eu
    · exact .inr ⟨rfl, h.fit, by simpa [SeedEngine.Marked, eu] using h.marks.1, by simpa [markOf, eu] using h.marks.2⟩
  simp only [uncurry_apply_pair, bind_tc_ok, seed_engine.name.Salt.impl.bytes, lift]
  step as ⟨out, ho⟩
  step with stored_on W k' hk' as ⟨z, hz⟩
  exact ⟨_, _, rfl, h3, hz, rfl, caps_val, by rw [ho, to_slice_val]⟩
theorem startsSealed_holds [Ext] : StartsSealed := by
  intro W p on k kems fresh kid x y k' cap hk e ek es
  have el := listed_eq W k cap
  by_cases c : Among k (owned kems.val)
  · refine spec_mono (sealed_listed W p on k kems fresh kid x y k' (by rw [el, decide_eq_true c]) hk e ek es) fun ⟨r, k''⟩ h => ?_
    simp only [uncurry'_pair, c, not_true, false_or] at h ⊢
    exact h
  · rw [keygen.Keygen.sealed, el, decide_eq_false c]
    simp [c]
/-- A sealed start that passes has passed the test of the list. -/
theorem listed_of_sealed [Ext] {p k kems fresh x k'} (e : keygen.Keygen.sealed p k kems fresh = ok (.Ok x, k')) : keygen.listed k kems = ok true := by
  unfold keygen.Keygen.sealed at e
  obtain ⟨_ | _, el, e⟩ := bind_inv e
  exacts [(nomatch ok_inj e), el]

end Refine.Frazil.Keygen.Proof
