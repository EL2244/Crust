import Refine.RangeKeys.Vector.Statement
import Refine.Mldsa.Main
import Fips204.Main
/-! # A value meets the premises of the claim on the code -/
namespace Refine.RangeKeys.Vector
open Aeneas Aeneas.Std Aeneas.Std.WP Rust range_keys Fips204 Fips204.Witness
set_option maxRecDepth 100000

theorem expands (verified : Verified) : (expandA ml65 real Refine.Mldsa.used (pkDecode ml65 key).1).isSome := by
  have le : Bound.Le .least Refine.Mldsa.used := by unfold Bound.Le; decide
  have yes := (Fips204.Main.monotone _ _ key [0] signature [] []).2.2.1 _ _ le _ verified.1
  beta_reduce at yes
  generalize key = k at yes ⊢
  generalize signature = s at yes
  cases e : expandA ml65 real Refine.Mldsa.used (pkDecode ml65 k).1 with
  | some _ => rfl
  | none =>
    exfalso
    unfold Fips204.verify verifyInternal verifyMu at yes
    simp only [List.length_nil, gt_iff_lt, Nat.not_lt_zero, if_false] at yes
    split at yes
    · simp at yes
    · revert yes
      rcases hd : sigDecode ml65 s with ⟨ct, z, _ | h⟩ <;> simp [e]
theorem key_length : key.length = 1952 := by decide +kernel
/-- Bytes as values of Rust. -/
def un (b : Bytes) : List U8 := b.map fun x => ⟨BitVec.ofFin x⟩
theorem un_bytes (b : Bytes) : bytes (un b) = b := by
  induction b with
  | nil => rfl
  | cons x b ih => exact congrArg₂ List.cons rfl ih
theorem met_of (pk : Bytes) (len : pk.length = 1952) (w : (expandA ml65 real Refine.Mldsa.used (pkDecode ml65 pk).1).isSome) :
    ∃ (k : card.Carded) (now : U64), CardedGood k ∧ bytes k.pk.val = pk ∧
    (Refine.Nilas.terms k.terms).notBefore ≤ now.val ∧ now.val ≤ (Refine.Nilas.terms k.terms).notAfter := by
  have l0 : (un pk).length = 1952 := by rw [un, List.length_map, len]
  have l : (un pk).length ≤ Usize.max := by rw [l0]; scalar_tac
  let s : Slice U8 := .from (un pk) l
  have hv : s.val = un pk := Slice.from_val ..
  have hs : bytes s.val = pk := by rw [hv]; exact un_bytes pk
  obtain ⟨r, -, h1, h2⟩ := spec_imp_exists (Refine.Mldsa.refines.2.2.2.1 .MlDsa65 s).1
  have : r.isSome := h1.2 ⟨by rw [hv, l0]; rfl, by rw [hs]; rewrite [pkDecode_form] at w; exact w⟩
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 this
  obtain ⟨a, b⟩ := h2 x rfl
  obtain ⟨v, hv'⟩ : ∃ v : alloc.vec.Vec U8, v.val = s.val := ⟨⟨s⟩, rfl⟩
  refine ⟨⟨v, ⟨0#u64, 0#u64, alloc.vec.Vec.new U8⟩, x⟩, 0#u64, ⟨a, ?_⟩, ?_, le_rfl, le_rfl⟩
  · show Refine.Mldsa.IsPublic x (bytes v.val); rw [hv']; exact b
  · show bytes v.val = pk; rw [hv']; exact hs

end Refine.RangeKeys.Vector
