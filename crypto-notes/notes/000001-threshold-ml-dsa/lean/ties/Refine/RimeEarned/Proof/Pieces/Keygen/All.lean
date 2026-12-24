import Refine.RimeEarned.Proof.Pieces.Keygen.Late
import Refine.RimeEarned.Proof.Pieces.Keygen.Relay
/-! # The claims on key generation -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
theorem run_claims (C : Computes φ) : RunClaims φ (runs φ) where
  start := start_spec C
  reply _ _ b h := reply_spec C h.1 h.2 b
  length _ _ h := total_len_spec h.1.board
  upset _ _ _ h := ⟨⟨⟨h.1.board, h.1.seed, h.1.party, rfl, h.1.held, h.1.lens⟩, h.1.pairs, h.1.seeds, h.1.opening, h.1.mine, h.1.pledge⟩, h.2⟩
  reopened x u z h hz := ⟨⟨⟨h.1.board, h.1.seed, h.1.party, h.1.root, h.1.held, h.1.lens⟩, h.1.pairs, h.1.seeds, ⟨rfl, fun k => (show (bytes z.val).length = u.opening.length by
    rw [← (show bytes x.opening.val = u.opening from h.1.opening.1)]; simpa [bytes] using hz).trans (h.1.opening.2 k)⟩, h.1.mine, h.1.pledge⟩, h.2⟩
  remade x u z h hz := ⟨⟨⟨h.1.board, h.1.seed, h.1.party, h.1.root, h.1.held, h.1.lens⟩, h.1.pairs, h.1.seeds, h.1.opening, rfl, h.1.pledge⟩, h.2.1, fun c => (h.2.2.1 c).trans (show u.mine.length = (bytes z.val).length by
    rw [← (show bytes x.mine.val = u.mine from h.1.mine)]; simpa [bytes] using hz.symm).le, h.2.2.2⟩
  guardRefuses := guard_refuses
  searchRefuses := search_refuses
  guardReads := guard_reads C
  samples _ _ h := samples_spec h
  part _ _ a e h := search_part_spec C h a e
  finish _ _ v _ h hv hl := finish_spec C h v hv hl
  new := relay_new_spec C
  takes _ _ j b h := takes_spec C h.1 j b
  round x t v h := relay_round_spec C x t v h
  published x t v h := relay_finish_spec C x t v h
end Refine.RimeEarned.Pieces.Keygen
