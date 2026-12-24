import Model.S2.SpCount
import Model.S2.SpCountS
namespace E2E.S2.Sp
open E2E.RO

theorem reads (K : Kem1) : Reads K (2 ^ 34) := reads_of (size K)

end E2E.S2.Sp
