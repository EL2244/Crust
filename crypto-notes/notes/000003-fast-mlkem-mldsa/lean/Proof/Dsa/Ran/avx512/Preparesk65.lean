import Proof.Dsa.Ran.avx512.Apart
namespace PQ.Dsa.avx512Ran
dsa_top prepare_sk65 Text.avx512 avx512 65 (some .prepareSk) "fastpq_mldsa65_prepare_sk_avx512"
dsa_top prepare_pk65 Text.avx512 avx512 65 (some .preparePk) "fastpq_mldsa65_prepare_pk_avx512"
end PQ.Dsa.avx512Ran
