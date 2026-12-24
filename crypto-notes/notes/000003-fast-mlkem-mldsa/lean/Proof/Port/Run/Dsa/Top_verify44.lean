import Proof.Port.DsaBuild
namespace PQ.Dsa.Portable
port_dsa_top verify44 44 (some .verify) "fastpq_mldsa44_verify_portable"
port_dsa_top verify_mu44 44 (some .verifyMu) "fastpq_mldsa44_verify_mu_portable"
port_dsa_top verify_prepared44 44 (some .verifyPrepared) "fastpq_mldsa44_verify_prepared_portable"
port_dsa_top verify_prepared_mu44 44 (some .verifyPreparedMu) "fastpq_mldsa44_verify_prepared_mu_portable"
end PQ.Dsa.Portable
