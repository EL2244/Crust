import Gen.Text.avx2
import Gen.Text.Source
import NistP.Read.Stage
namespace PQ.Read
c_read avx2 "narrow:domain" Source.avx2 PQ.Text.avx2
end PQ.Read
