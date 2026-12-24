import Refine.Pingo.Proof.Names.Open
import Refine.Pingo.Proof.Names.Shift
import Refine.Pingo.Proof.Names.Lengths
/-! # Names, commitments, trees, masks -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
theorem hashes : Laws → Hashes := fun hx hw x y s t a b hs ht =>
  ⟨fun n hn => ⟨input_spec hw x n hn, request_spec hw n ⟨a, b⟩ hn⟩, pool_spec hx x s t hs ht, fun c hc => turn_name_spec hx hw x c s hc hs,
    fun salt v hv => leaf_spec hx hw s a salt v hs hv, sum_spec hx x a s hs, fun z => content_spec hx x a y s z hs,
    statement_spec hw s x a t hs ht, fun sd => cover_spec hx x a b s sd hs, lock_spec hx x a⟩
theorem commits : Laws → Commits := fun hx hw => ⟨commit_spec hx hw, open_spec hx hw⟩
theorem trees : Laws → Trees := fun hx hw nm hn =>
  ⟨depth_spec hw, build_spec hx hw nm hn, path_spec hw _, root_spec hx hw nm hn⟩
theorem shifts : Shifts := ⟨fun s _ _ up z => shift_spec s up z, challenge_spec⟩
theorem lengths : Lengths := fun _ _ ℓ hw h hb ha =>
  ⟨kappa_len_spec hw h, turns_len_spec h ℓ, roots_len_spec hw h ℓ hb, proof_len_spec hw h ℓ ha⟩

end Refine.Pingo
