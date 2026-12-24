import Refine.Glaze.Statement.Calls
/-! # The length of digests -/
namespace Refine.Glaze.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze

/-- On the inputs on which `Computes` ties them to the calls, the two digests of `Prepared.wide` have 64 bytes, as the calls return arrays. -/
theorem wide [Ext] {g K O ρ} (h : Computes g K O ρ) (c : Slice U8) (l : c.length = 36) :
    (∀ (s : Std.Array U8 32#usize) (kappa : Std.Array I32 128#usize),
      ∀ y ∈ (O.blockCommit (bytes c.val) (bytes s.val) (ints kappa.val)).join, y.length = 64) ∧
    ∀ (k : U64) (x : Slice glaze_proof.field.Fp) (s : Slice U8), (∀ w ∈ x.val, Canon w) → x.length = 1035 → s.length < 2 ^ 10 →
      (O.leafDigest (bytes c.val) k.val (x.val.map fp) (bytes s.val)).length = 64 := by
  refine ⟨fun s kappa y m => ?_, fun k x s a b e => ?_⟩
  · have r := h.blockCommit c s kappa l
    rw [Option.join_eq_some_iff.1 m] at r
    obtain ⟨d | _, -, e⟩ := spec_imp_exists r
    exacts [by rw [← show bytes d.val = y from e]; simp, e.elim]
  · obtain ⟨d, -, e⟩ := spec_imp_exists (h.leafDigest c k x s l a b e)
    rw [← e]; simp
end Refine.Glaze.Laws
