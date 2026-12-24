import Gyre.Async.Links.Witness.Pair
/-! # Gyre on a log over records and lasting links: the claims hold -/
open Common
namespace Gyre.Async.Links
variable (L : Type) [Field L] [Algebra Fq L] [Fintype L]
theorem main : Claim L := ⟨fun _ _ _ => framed digests_sound, tied, overFrames, onRecords, onLinks⟩
theorem quantum : QuantumClaim L := ⟨absorbs, tied, (framewise (L := L)).1, quantumly⟩
theorem hashedLinks : HashedClaim L := ⟨absorbs, (framewise (L := L)).1, hashedly⟩
theorem frames : Framewise L := framewise
theorem witnesses [Fintype (GaloisField q 48)] : Witness.Met :=
  ⟨Witness.witnesses, Witness.spreads, Witness.hashing⟩
end Gyre.Async.Links
