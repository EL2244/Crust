import Refine.Chain.Proof.Game
import Refine.Chain.Proof.RealAux
/-! # The code's own bodies of the opaque functions agree with the standard suite after the test on listed keys -/
namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP Classical chain_core
open _root_.Consensus (Suite Header Term Member Cert Subject Proposal Setting Log Call Reason Allowed Accepted Link ascii
  be faults quorum digest message Passes Evidence Conflict Follows IsLast epochOf)

/-- A hash under a short label, given as an array of bytes, is the standard suite's hash. -/
theorem under_label (b : Fips204.Bound) (rnd : PMF Common.Bytes) {n : Std.Usize} (a : Array Std.U8 n) (text : String)
    (e : Rust.bytes a.val = ascii text) (hl : a.val.length ≤ 32) (h0 : a.val ≠ []) (d : Slice Std.U8) :
    (do let s ← lift (Array.to_slice a); chain_hash.hash.labelled s d) ⦃ r =>
      dig r = (_root_.Consensus.standard b rnd).hash (ascii text) (Rust.bytes d.val) ⦄ := by
  step as ⟨s, hs⟩
  have hv : s.val = a.val := by simp [hs]
  apply spec_mono (hash_labelled_spec s d (hv ▸ hl) (hv ▸ h0))
  intro r hr
  rw [hv, e] at hr
  exact Subtype.ext (hr.trans (List.Vector.toList_ofFn _).symm)

variable (rnd : PMF Common.Bytes)

theorem real_header (d : Slice Std.U8) : chain_hash.hash.header d ⦃ r =>
    dig r = (_root_.Consensus.standard Refine.Mldsa.used rnd).hash (ascii "simplex-lists/header") (Rust.bytes d.val) ⦄ :=
  under_label _ rnd _ _ (by decide) (by decide) (by decide) d

theorem real_committee (d : Slice Std.U8) : chain_hash.hash.committee d ⦃ r =>
    dig r = (_root_.Consensus.standard Refine.Mldsa.used rnd).hash (ascii "simplex-lists/committee") (Rust.bytes d.val) ⦄ :=
  under_label _ rnd _ _ (by decide) (by decide) (by decide) d

theorem real_identity (d : Slice Std.U8) : chain_hash.hash.identity d ⦃ r =>
    dig r = (_root_.Consensus.standard Refine.Mldsa.used rnd).hash (ascii "simplex-lists/identity") (Rust.bytes d.val) ⦄ :=
  under_label _ rnd _ _ (by decide) (by decide) (by decide) d

theorem real_data (d : Slice Std.U8) : chain_hash.hash.data d ⦃ r =>
    dig r = (_root_.Consensus.standard Refine.Mldsa.used rnd).hash (ascii "simplex-lists/data") (Rust.bytes d.val) ⦄ :=
  under_label _ rnd _ _ (by decide) (by decide) (by decide) d

theorem real_verify (pk m sig : Slice Std.U8) : chain_hash.ext.verify pk m sig ⦃ v =>
    v = (screened rnd).verify (Rust.bytes pk.val) (0 :: 0 :: Rust.bytes m.val) (Rust.bytes sig.val) ⦄ :=
  real_verify_used rnd pk m sig

theorem real_primitives : Real := fun rnd =>
  ⟨@Agrees.mk (screened rnd) realExt (real_header rnd) (real_committee rnd) (real_data rnd) (real_verify rnd) rfl,
    real_identity rnd⟩

theorem no_easier : NoEasier := fun rnd B => by
  refine (_root_.Consensus.euf_eq _ B).trans_le (le_of_le_of_eq ?_ (_root_.Consensus.euf_eq _ _).symm)
  refine ENNReal.toReal_mono (_root_.Consensus.wins_ne_top _ _) (ENNReal.tsum_le_tsum fun k => ?_)
  exact mul_le_mul_right (_root_.Consensus.ex_mono _ fun r => _root_.Consensus.ind_mono fun h =>
    ⟨(Bool.and_eq_true_iff.1 h.1).2, h.2⟩) _

theorem carried_real : CarriedReal := fun rnd G hG hL =>
  @carried_to_code G realExt (hG ▸ (real_primitives rnd).1) hL

end Refine.Chain
