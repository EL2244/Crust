import Aggregate.Circuit.Proof.Fidelity.ModDigest
import Aggregate.Circuit.Proof.Fidelity.ModPinnedKind
import Aggregate.Circuit.Proof.Fidelity.ModRows
import Aggregate.Circuit.Proof.Fidelity.ModVerifier
import Aggregate.Outer.Proof.Decoder.Top

namespace Aggregate.Iop.Mod.Fidelity

theorem End.systems_ok : Last.OkStmt :=
  End.ok_of Joint.links_all Joint.rows_all Joint.forces_all Joint.follows_all

end Aggregate.Iop.Mod.Fidelity
