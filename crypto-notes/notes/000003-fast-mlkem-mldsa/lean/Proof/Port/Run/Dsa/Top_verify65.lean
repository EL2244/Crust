import Proof.Port.DsaBuild
namespace PQ.Dsa.Portable
port_dsa_top verify65 65 (some .verify) "fastpq_mldsa65_verify_portable"
port_dsa_top verify_mu65 65 (some .verifyMu) "fastpq_mldsa65_verify_mu_portable"
port_dsa_top verify_prepared65 65 (some .verifyPrepared) "fastpq_mldsa65_verify_prepared_portable"
port_dsa_top verify_prepared_mu65 65 (some .verifyPreparedMu) "fastpq_mldsa65_verify_prepared_mu_portable"
end PQ.Dsa.Portable
