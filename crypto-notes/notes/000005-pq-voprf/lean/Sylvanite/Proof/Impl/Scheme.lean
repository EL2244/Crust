import Sylvanite.Spec.Lemmas.Code.SchemeNames
import Sylvanite.Proof.Impl.ApiLenCode
import Sylvanite.Proof.Impl.BridgeCodec
import Sylvanite.Proof.Impl.ApiCommon
/-! scheme.rs calls api.rs. -/
open Aeneas Aeneas.Std sylvanite_core Result
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Scheme
open Api

theorem eq_ok {α} {x : Result α} {a} (h : x ⦃ r => r = a ⦄) : x = ok a := by
  obtain ⟨_, e, rfl⟩ := WP.spec_imp_exists h; exact e

theorem parse_ref_ok {ref : Slice U8} {r : Ref} (h : r.val = ref.val) : api.parse_ref ref = ok (.Ok r) := by
  obtain ⟨x | e, e', p⟩ := WP.spec_imp_exists (parse_ref_spec ref)
  · rw [e', Aeneas.Std.Array.ext _ _ (p.trans h.symm)]
  · exact (p.1 (by simp [Slice.length, ← h])).elim

theorem parse_ref_bad {ref : Slice U8} (h : ref.length ≠ num(digestBytes + 1)) : ∃ e, api.parse_ref ref = ok (.Err e) := by
  obtain ⟨x | e, e', p⟩ := WP.spec_imp_exists (parse_ref_spec ref)
  · exact (h (by simp [Slice.length, ← show x.val = ref.val from p])).elim
  · exact ⟨e, e'⟩

theorem seed_coins_ok {c : Slice U8} {r : DigestArr} (h : r.val = c.val) : scheme.seed_coins c = ok (some r) := by
  have l : c.length = num(digestBytes) := by simp [Slice.length, ← h]
  apply eq_ok
  unfold scheme.seed_coins params.DIGEST_BYTES
  dsimp only
  rw [if_neg (by scalar_tac)]
  step as ⟨s, b, hs, hb⟩
  step as ⟨s1, h1⟩
  subst hb h1
  congr 1
  apply Aeneas.Std.Array.ext
  simp [Array.from_slice, h, l]

theorem seed_coins_bad {c : Slice U8} (h : c.length ≠ num(digestBytes)) : scheme.seed_coins c = ok none := by
  unfold scheme.seed_coins params.DIGEST_BYTES
  dsimp only
  rw [if_pos (by scalar_tac)]

theorem array_to_vec {n} (r : Array U8 n) :
    (do let s ← lift r.to_slice; alloc.slice.Slice.to_vec core.clone.CloneU8 s) ⦃ v => v.val = r.val ⦄ := by
  simp only [lift, bind_tc_ok]
  exact WP.spec_mono (Bridge.to_vec_spec _) fun v e => by simpa using e

open scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator in
theorem plain_ok : Plain where
  validate c pk ref r h := by simp only [validate, parse_ref_ok h, bind_tc_ok]
  fromShort c pk ref r h := by simp only [from_short, parse_ref_ok h, bind_tc_ok]
  badRef c b ref h := by
    obtain ⟨e, h⟩ := parse_ref_bad h
    simp only [validate, from_short, h, bind_tc_ok, bad, and_self]
  shorten := rfl
  coins := by refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> exact congrArg ok (by unfold params.DIGEST_BYTES; rfl)
  blind k xs info c r h := by
    simp only [scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.blind, seed_coins_ok h, bind_tc_ok]
  generate k c r h := by simp only [generate, seed_coins_ok h, bind_tc_ok]
  badCoins k xs info c coins h := by
    simp only [scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator.blind, generate, seed_coins_bad h, bind_tc_ok, bad, and_self]
  finalize := rfl
  load := rfl
  secretRef k r h := by simp only [secret_ref, h, bind_tc_ok]; exact array_to_vec r
  secretBytes := rfl
  evaluationKey := rfl
  blindEvaluate := rfl
  evaluator := rfl
  evalRef k r h := by simp only [eval_ref, h, bind_tc_ok]; exact array_to_vec r
  evaluate := rfl
  verify := rfl
  erase := ⟨rfl, rfl, rfl⟩

end Sylvanite.Impl.Scheme
