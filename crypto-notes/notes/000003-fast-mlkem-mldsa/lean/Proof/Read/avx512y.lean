import Gen.Text.avx512y
import Gen.Text.Source
import NistP.Read.Stage
namespace PQ.Read
c_read avx512y "narrow:domain" Source.avx512y PQ.Text.avx512y
end PQ.Read
