import Refine.SeedEngine.Proof.Draw.Base
import Refine.SeedEngine.Proof.Plan.Seals
import Refine.SeedEngine.Statement.Serving
/-! # The keys that a plan serves -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Classical
open seed_engine.program hiding Ring Unit

theorem serves_eq (P : Plan) (k : keys.Keys) : covering.Plan.serves P k =
    ok (decide (GuardedAs P k ∧ P.terms = k.terms ∧ (P.covered = true ↔ k.tag.digest.val ≠ []) ∧ k.tag.signers.val = 0)) := by
  have terms (a b : keys.Terms) : keys.Terms.Insts.CoreCmpPartialEqTerms.eq a b = ok (decide (a = b)) := by
    obtain ⟨n, f, h, l, s⟩ := a
    obtain ⟨n', f', h', l', s'⟩ := b
    have e : keys.Long.Insts.CoreCmpPartialEqLong.eq l l' = ok (decide (l = l')) := by
      cases l <;> cases l' <;> simp [keys.Long.Insts.CoreCmpPartialEqLong.eq, read_discriminant, keys.Long.read_discriminant]
    simp only [keys.Terms.Insts.CoreCmpPartialEqTerms.eq, array_eq, e, bind_tc_ok, keys.Terms.mk.injEq]
    split_ifs <;> simp_all
  obtain ⟨g, e, hg⟩ := spec_imp_exists (guarded_as_spec P k)
  simp only [covering.Plan.serves, e, terms, alloc.vec.Vec.is_empty, bind_tc_ok, ← hg]
  cases g <;> by_cases a : P.terms = k.terms <;> by_cases b : k.tag.digest.val = [] <;> cases P.covered <;> simp [a, b, UScalar.eq_equiv]
theorem serves_plain {P : Plan} {k : keys.Keys} (hk : Fit k) (hc : P.covered = false) :
    covering.Plan.serves P k = ok (decide (P.seals = none ∧ P.terms = k.terms)) := by
  simp [serves_eq, hc, hk.tag.1, hk.tag.2.2.1, guardedAs_plain hk.plain]
theorem servesKeys_holds : ServesKeys := fun P on k h => by
  have l : k.tag.digest.val.length = (Kin.familyOf on).length := by rw [← h.tag.1, bytes_length]
  have s := h.tag.2.2.1
  rw [serves_eq, spec_ok, decide_eq_true_eq, guardedAs_plain h.plain]
  cases on with
  | none =>
    have e : k.tag.digest.val = [] := List.length_eq_zero_iff.1 (by simpa [Kin.familyOf] using l)
    simp [e, s]; tauto
  | some F =>
    have e : k.tag.digest.val ≠ [] := fun c => by simp [c, Kin.familyOf] at l
    simp [e, s]; tauto

end Refine.SeedEngine.Batch.Proof
