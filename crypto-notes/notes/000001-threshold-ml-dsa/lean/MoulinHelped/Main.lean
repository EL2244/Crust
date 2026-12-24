import MoulinHelped.Proof.Forms
import MoulinHelped.Proof.ManyKeys.All
import MoulinHelped.Proof.Further
import MoulinHelped.Proof.Combined.RowAll
import MoulinHelped.Proof.Combined.KemRowAll
import MoulinHelped.Proof.Tight
import MoulinHelped.Proof.SumsOpen.Top
/-! # The theorems -/
namespace MoulinHelped
open MoulinMajority
theorem unforgeable : Unforgeable := Forms.unforgeable
theorem unforgeable_one_key : UnforgeableOneKey := Forms.oneKey
theorem unforgeable_from_stock : UnforgeableFromStock := Forms.fromStock
theorem unforgeable_from_lattices : UnforgeableFromLattices := Forms.fromLattices
theorem unforgeable_quantum : UnforgeableQuantum := Forms.quantum
theorem forger_is_algorithm : ForgerIsAlgorithm := Forms.algorithm
theorem solvers_shape : KeyOnly.Shapes := KeyOnly.shapes
theorem light_forger : LightForger := Forms.light
theorem light_solvers : LightSimulator.Claims := LightSimulator.claims
theorem secret_from_key_only : SecretFromKeyOnly := Forms.secret
theorem secret : Secrecy := ⟨⟨KeyOnly.againstClassical, KeyOnly.againstQuantum⟩, Clean.againstClassical, Clean.againstQuantum⟩
theorem short_challenge : ShortChallenge.Claims := ShortChallenge.claims
theorem correct : Correct.Claims := Correct.claims
theorem sums_open : SumsOpen.Claims := SumsOpen.claims
theorem key_consistent : KeyConsistent := security.2.1
theorem simulation : Simulated := security.1
theorem early_openings : EarlyOpeningsForPrograms := earlyOpenings
theorem check_sound : CheckSound := stops_holds
theorem check_algebra : Check.Sound ∧ Check.Complete := ⟨Check.sound, Check.complete⟩
theorem game_as_steps : Ends := ends
theorem programs_fit : Planned := planned
theorem all_committed : Keeps ∧ AllCommitted := ⟨keeps, passed⟩
theorem ideal_signer_reduction : MoulinMajority.Reduction.Claims ∧ MoulinMajority.Reduction.Concrete :=
  ⟨MoulinMajority.Reduction.reduction.1, MoulinMajority.Reduction.reduction.2.2.2.2.2⟩
theorem reduction_premises : Moulin.Proof.Chain.Met := MoulinMajority.Reduction.reduction.2.2.2.2.1
theorem ideal_signer_witnesses : Reduction.Witnesses := Reduction.reduction.2.2.2.1
theorem nested_bound : Bound := security.2.2.1
theorem oracles_forwarded : OraclesForwarded ∧ SolverCalls := security.2.2.2.2
theorem no_honest_party_blamed : NoHonestBlamed := identification.1
theorem failure_gives_finding : FailureGivesFinding := identification.2.1
theorem failed_sets_bounded : FailedSetsBounded := identification.2.2.1
theorem selection_bound : SelectionBound ∧ SelectionSound := identification.2.2.2
theorem OnBytes.unforgeable : CleanOnBytes.AgainstClassical ∧ CleanOnBytes.AgainstQuantum :=
  ⟨CleanOnBytes.againstClassical, CleanOnBytes.againstQuantum⟩
theorem OnBytes.one_kem_key : ManyKeys.Summed ∧ ManyKeys.KemSolverCalls := ManyKeys.security.2.2.2.2
theorem OnBytes.approvals : Approvals.Claims := Approvals.security
theorem OnBytes.combined : OnBytes.Claims := OnBytes.claims
theorem nested_bound_in_numbers : Further.NestedBound := Further.nestedBound
theorem one_batch_gives_finding : Further.OneBatch := Further.oneBatch
theorem OnBytes.solvers : Further.Solvers := Further.solvers
theorem OnBytes.combined_solvers : OnBytes.SolverCalls.Claims ∧ OnBytes.KemSolverCalls.Claims :=
  ⟨OnBytes.SolverCalls.claims, OnBytes.KemSolverCalls.claims⟩
theorem tight : Tight.Claims := Tight.claims
end MoulinHelped
