import MoulinMajority.Witness.Bytes.CtlEndPart
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open MoulinMajority.ByteMove.Run.OnBytes (Script)

theorem ce_fin_of_after {S : Script} {d : Approvals.Hosts KG} {w : Wires KG} {m : ByteMove.Run.Below}
    (a : KlAfter S d w m.2.1 m.1.2.2) (l : Common.Hop.Seen (flagOr ByteMove.Run.kit 1).V) : CeFin ((d, ((w, m.1), m.2)), l) :=
  ⟨a.reports, a.recs5, a.filed, a.granted, a.equal, a.matched⟩
end MoulinMajority.OnBytes.Witness
