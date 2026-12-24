import Gen.Text.avx512
import Gen.Text.Source
import NistP.Read.Stage
namespace PQ.Read
c_read avx512 "narrow:domain" Source.avx512 PQ.Text.avx512
end PQ.Read
