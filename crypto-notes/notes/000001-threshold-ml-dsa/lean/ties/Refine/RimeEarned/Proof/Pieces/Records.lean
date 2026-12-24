import Refine.RimeEarned.Proof.Pieces.Group
/-! # The claims on descriptions, records and Load -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

theorem record_claims (C : Computes φ) : RecordClaims φ where
  enrol := enrol_spec C
  written _ _ e h he := written_spec C h e he
  check d record view₁ signatures := by
    unfold pieces.record.group
    exact spec_bind (read_description_spec C d) fun r hr => Rec.try_gives hr (fun _ => Rec.leave _) fun _ _ h _ =>
      Rec.check_spec C h record view₁ signatures
  load := Rec.load_spec C
omit [rime_earned.Ext] in
theorem loads_all : Loads := fun _ C => record_claims C
end Refine.RimeEarned.Pieces
