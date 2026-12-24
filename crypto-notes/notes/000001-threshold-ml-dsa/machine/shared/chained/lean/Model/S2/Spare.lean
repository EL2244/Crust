import Model.S2.Final
import Model.S2.SpFinal
import Model.S2.SpSem
import Model.S2.SpCode
import Model.S2.SpStore
namespace E2E.S2.Sp
open E2E.RO

theorem sem (K : Kem1) : StmtSem K := sem_of (code K) (store K)
end E2E.S2.Sp
