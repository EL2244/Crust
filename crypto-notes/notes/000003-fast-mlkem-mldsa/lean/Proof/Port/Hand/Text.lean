import Gen.Text.Units
import Proof.Dsa.C.Base
import Proof.Kem.Table
/-! # The portable samplers, as parsed -/
namespace PQ.Port.Hand
open NistP.Edge

def own : Program := ⟨[("fastpq_kem_sample_portable", kemText.fastpq_kem_sample_portable),
  ("fastpq_dsa_sample_portable", sampleText.fastpq_dsa_sample_portable), ("eta", sampleText.eta),
  ("fastpq_dsa_eta2_portable", sampleText.fastpq_dsa_eta2_portable), ("fastpq_dsa_eta4_portable", sampleText.fastpq_dsa_eta4_portable),
  ("fastpq_dsa_challenge_portable", sampleText.fastpq_dsa_challenge_portable)], []⟩

end PQ.Port.Hand
