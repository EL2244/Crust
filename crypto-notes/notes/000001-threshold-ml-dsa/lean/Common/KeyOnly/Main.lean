import Common.KeyOnly.Proof.Recover
import Common.KeyOnly.Proof.Stages
import Common.KeyOnly.Proof.OneMore
import Common.KeyOnly.Proof.Bare
import Common.KeyOnly.Proof.Stock
import Common.KeyOnly.Proof.Unguarded
import Common.KeyOnly.Proof.Lattices
import Common.KeyOnly.Proof.Contrived
import Common.KeyOnly.Proof.Halves
import Common.KeyOnly.Proof.Fails
import Common.KeyOnly.Proof.Matrix
import Common.KeyOnly.Proof.Preimage
import Common.KeyOnly.Proof.Shared
import Common.KeyOnly.Proof.Together
/-! # Key-only forgery behind a simulated signer: the theorems -/
namespace Common.KeyOnly
theorem forgery_to_key_only : Ordinary := ordinary
theorem forgery_to_stock : ToStock := toStock
theorem forgery_to_lattices : ToLattices := toLattices
theorem any_matrix : AnyMatrix := OnKeys.anyMatrix
theorem first_and_last_step : Halves := halves
theorem released_to_key_only : Released := released
theorem no_test_on_attempts : Unguarded := unguarded
theorem recovered_key_forges : Recovery := recovers
theorem stock_signer_answers : Fails := fails
theorem contrived_hash_separates : Contrived.Separates := Contrived.separates
theorem stages_stack : Stacks := stacked
theorem units_give_a_stage : Units := units
theorem hidden_verdict_gives_a_stage : Hidden := hidden
theorem pending_verdicts : Pending := pending
theorem one_more_signature : OneMore := oneMore_le
theorem many_keys : ManyKeys := manyKeys
theorem preimage_as_second_win : SecondWin := secondWin
theorem errors_that_read_the_key : OrdinaryVarying := ordinaryVarying
theorem released_errors_that_read_the_key : ReleasedVarying := releasedVarying
theorem further_oracles : OrdinaryShared := ordinaryShared
theorem no_test_beside_further_oracles : UnguardedShared := unguardedShared
theorem bare_mu_to_messages : Bare := bare_le
theorem bare_mu_costs : BareCosts := bareCosts
theorem counter_for_the_test : ByCount := byCount
theorem any_matrix_throughout : LastStep ∧ BareOn ∧ SharedOn := ⟨lastStep, bareOn, sharedOn⟩
theorem beside_further_oracles : SameBeside := sameBeside
end Common.KeyOnly
