import Model.AC.NamesA
import Model.AR.Main
namespace E2E.AC
theorem hopHeardA (K : RO.Kem1) : StmtHeardA K := heardA_of (AR.steps K)
end E2E.AC
