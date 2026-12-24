import Challenge
import Proof.Cover
import Proof.DsprClassical
import Proof.DsprForms
import Proof.DsprKeysQuantum
import Proof.DsprQuantum
import Proof.Malleability
import Proof.ManyKeys
import Proof.ManyKeysQuantum
import Proof.Sharing
import Proof.Shrincs.Eps
import Proof.Shrincs.Sign
namespace Upgrade.Solution

-- Appendix A

theorem cover_notice : Challenge.cover_notice := fun _ _ _ _ _ C O G => Cover.notice C O G
theorem cover_no_notice : Challenge.cover_no_notice := fun _ _ _ _ _ C O G => Cover.no_notice C O G
theorem cover_replacement : Challenge.cover_replacement := fun _ _ _ _ _ _ _ C O G => Cover.replacement C O G
theorem cover_second_part : Challenge.cover_second_part := fun _ _ => Cover.harmless


-- Appendix F

theorem sharing_authorizes : Challenge.sharing_authorizes := fun _ _ _ _ W A =>
  ⟨Sharing.authorizes W A, fun w _ h => ⟨Sharing.signer_cost _ w h _, Sharing.signer_cost _ w h _⟩⟩
theorem sharing_malleability : Challenge.sharing_malleability := fun _ _ _ _ _ _ _ _ _ a b c d e =>
  Sharing.rigid ⟨a, b, c, d, e⟩


-- Appendix G

theorem many_keys : Challenge.many_keys := fun _ _ _ _ _ _ _ A q h hc => ManyKeys.many_keys A q h hc

theorem many_keys_quantum : Challenge.many_keys_quantum :=
  fun _ _ _ _ _ _ _ _ A q h hc => ManyKeys.many_keys_quantum A q h hc

theorem shrincs_eps : Challenge.shrincs_eps := fun _ _ _ tree => ⟨Shrincs.eps_ge tree, Shrincs.eps_le' tree⟩

theorem shrincs_many_keys : Challenge.shrincs_many_keys :=
  fun _ _ _ tree A q c => Shrincs.shrincs_bound tree A q fun k => many_keys _ _ _ A q k c
theorem shrincs_many_keys_quantum : Challenge.shrincs_many_keys_quantum :=
  fun _ _ _ tree G A q c => Shrincs.shrincs_bound_quantum tree A.den q fun k => many_keys_quantum _ _ _ G A q k c

theorem shrincs_addresses : Challenge.shrincs_addresses := Shrincs.address_injective

open Shrincs.Reference in
theorem shrincs_verifier : Challenge.shrincs_verifier := fun _ _ H pk m =>
  ⟨fun b => by simp only [accepts_iff]; exact verify_iff H pk m b,
   fun _ _ h h' => encode_unique H ((accepts_iff ..).1 h) ((accepts_iff ..).1 h')⟩

open Shrincs.Reference in
theorem shrincs_signer : Challenge.shrincs_signer := fun _ _ w s m =>
  ⟨roots_eq w, answer_signL w s m, fun p a b => (congrArg _ (ite_eq_left ⟨a, b⟩)).trans (signF_eq w p m)⟩

-- Appendix H, classical

theorem dspr_classical : Challenge.dspr_classical := fun _ _ _ _ _ _ _ _ _ _ D A q => Dspr.classical D A q
theorem dspr_bit_form : Challenge.dspr_bit_form := fun _ _ _ _ _ _ _ _ _ _ D B => Dspr.advantage_eq D B
theorem dspr_row_classical : Challenge.dspr_row_classical := fun _ _ _ _ _ _ _ _ _ _ D B q => Dspr.row_classical D B q
theorem dspr_keys_classical : Challenge.dspr_keys_classical := fun _ _ _ _ _ _ _ _ A q => Dspr.Keys.classical A q
theorem dspr_row_quantum_of (h : Challenge.dspr_quantum) : Challenge.dspr_row_quantum :=
  fun S T M Y _ _ _ _ _ _ D G B q hS hD c => Dspr.row_quantum D B q c fun A n => h S T M Y D G A q n hS hD


-- Appendix H, quantum

theorem dspr_quantum : Challenge.dspr_quantum :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN hS hD hA => Dspr.Q.quantum hA hN hS hD
theorem dspr_row_quantum : Challenge.dspr_row_quantum := dspr_row_quantum_of dspr_quantum
theorem dspr_keys_quantum : Challenge.dspr_keys_quantum :=
  fun _ _ _ _ _ _ _ _ _ _ _ hN hM hA => Dspr.Keys.Q.quantum hA hN hM


end Upgrade.Solution
