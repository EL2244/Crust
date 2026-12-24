import Proof.Port.DsaBuild
namespace PQ.Dsa.Portable
port_dsa_top verify87 87 (some .verify) "fastpq_mldsa87_verify_portable"
port_dsa_top verify_mu87 87 (some .verifyMu) "fastpq_mldsa87_verify_mu_portable"
port_dsa_top verify_prepared87 87 (some .verifyPrepared) "fastpq_mldsa87_verify_prepared_portable"
port_dsa_top verify_prepared_mu87 87 (some .verifyPreparedMu) "fastpq_mldsa87_verify_prepared_mu_portable"
end PQ.Dsa.Portable
