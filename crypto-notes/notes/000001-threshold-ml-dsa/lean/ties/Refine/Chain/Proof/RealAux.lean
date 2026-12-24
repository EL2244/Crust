import Consensus.Statement.Standard
import Rust.ChainHash.Funs
import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Listed
/-! # The shared body of the hashes and the check of a signature, from the lemmas on the crate mldsa -/
namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP

/-- The body that all four hashes share: cSHAKE256 under a short label, cut at 48 bytes. -/
theorem hash_labelled_spec (label data : Slice Std.U8) (hl : label.val.length ≤ 32) (h0 : label.val ≠ []) :
    chain_hash.hash.labelled label data ⦃ r => Rust.bytes r.val =
      List.ofFn fun i : Fin 48 => Fips204.Keccak.cshake256 (Rust.bytes label.val) (Rust.bytes data.val) i ⦄ := by
  unfold chain_hash.hash.labelled
  step with Mldsa.labelled_spec label h0 (by omega) as ⟨x, hx⟩
  step with Mldsa.with_spec x data hx as ⟨x1, hx1⟩
  step with Mldsa.finish_spec x1 hx1 as ⟨s, hs⟩
  step as ⟨s1, back, h1, hback⟩
  step with Mldsa.squeeze_spec s s1 hs as ⟨t, y, hy, hb, _⟩
  have h48 : s1.val.length = 48 := by rw [h1]; simp
  have hne : Rust.bytes label.val ≠ [] := fun e => h0 (List.map_eq_nil_iff.1 e)
  have hy' : (back y).val = y.val := by
    rw [hback]; exact Array.from_slice_val _ _ (by rw [hy, h48]; rfl)
  rw [hy', hb, h48, Mldsa.labelled_eq _ _ hne, Mldsa.read]
  simp only [Nat.zero_add]

/-- At the bound of the crate mldsa the check of a signature agrees on every input with the standard suite after the test. -/
theorem real_verify_used (rnd : PMF Common.Bytes) (pk m sig : Slice Std.U8) :
    chain_hash.ext.verify pk m sig ⦃ v => v = (decide (Mldsa.Filled Fips204.ml65 (Rust.bytes pk.val)) &&
      (_root_.Consensus.standard Mldsa.used rnd).verify (Rust.bytes pk.val) (0 :: 0 :: Rust.bytes m.val) (Rust.bytes sig.val)) ⦄ := by
  unfold chain_hash.ext.verify
  refine spec_bind (Mldsa.filled_spec .MlDsa65 pk) fun b hb => ?_
  rw [show decide (Mldsa.Filled Fips204.ml65 _) = b from hb.symm]
  cases b
  · exact (spec_ok _).2 rfl
  rw [if_pos rfl, Bool.true_and]
  step as ⟨s, hs⟩
  have hv : Rust.bytes s.val = [] := by
    have : s.val.length = 0 := by rw [hs]; simp
    rw [List.length_eq_zero_iff.1 this]; rfl
  apply spec_mono (Mldsa.verify_spec .MlDsa65 pk s m sig)
  intro v h
  rw [hv] at h
  rw [Bool.eq_iff_iff, h]
  simp [_root_.Consensus.standard, _root_.Consensus.unformat, Mldsa.par]

end Refine.Chain
