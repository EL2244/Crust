import MoulinTables.Proof.Engine.Digest.Exact
import MoulinTables.Proof.Engine.Digest.Agree
import MoulinTables.Proof.Engine.Digest.Rare

/-! # Streams on digests serve as streams on labels -/
namespace MoulinTables.Digest

theorem hashed : Hashed := hashed_of realForm idealForm agree rare

end MoulinTables.Digest
