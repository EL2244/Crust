import Refine.MoulinMajorityFull.Proof.ClaimEvents
import Refine.MoulinMajorityFull.Proof.ClaimStep
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games
variable {G : Setup} {P Q : Program G} {g : Tables} {w : World P g} {v : World Q g}

theorem won_same (k : Kit G) (o : Out G) (hs : World.Same w v) : Won k g o w ↔ Won k g o v := by
  cases o <;> simp only [Won, World.HoldsShare, World.ledger, World.SignsIn, hs.disk, hs.log, hs.committees]
theorem broken_same (k : Kit G) (hs : World.Same w v) : Broken k g () w ↔ Broken k g () v := by
  simp only [Broken, World.Reported, World.Whole, World.HoldsShare, hs.disk, hs.log, hs.committees]
theorem certified_same (k : Kit G) (o : Bytes × Sig) (hs : World.Same w v) : Certified k g o w ↔ Certified k g o v := by
  simp only [Certified, World.HoldsShare, World.ledger, hs.disk, hs.log]
theorem trusted_same (k : Kit G) (o : Bytes × Bytes × Sig) (hs : World.Same w v) : Trusted k g o w ↔ Trusted k g o v := by
  simp only [Trusted, World.HoldsShare, hs.disk]
theorem granted_same (k : Kit G) (hs : World.Same w v) : Granted k g () w ↔ Granted k g () v := by
  simp only [Granted, World.HoldsShare, World.SignsIn, World.ledger, hs.disk, hs.log, hs.committees]
end Refine.MoulinMajorityFull
