import Model.S2.Spare
import Model.S2.SpCountT
import Model.TT.Main
namespace E2E.S2.Sp
open MM Fields Classical Skel Skel.Q E2E.RO Fg

theorem finalT (K : Kem1) : FinalT K := finalT_of (hops K) (sem K)
end E2E.S2.Sp
