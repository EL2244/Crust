import Refine.Serac.Proof.Party.Sub
import Refine.Serac.Statement.Lengths
import Refine.Serac.Proof.Profile
import Refine.Serac.Proof.View
import Refine.SeedEngine.Proof.Prime
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

/-- The claims of other files that the proofs on a party read. -/
class Given [X : serac.Ext] : Prop where
  pools : Pools
  whole : Whole
  digests : Digests
  sends : Sends
  checks : Checks
  statistics : Statistics
  deposits : Deposits
  answers : Answers
  releases : Releases
  lengths : Lengths
  bytes : Words64 → ∀ {p j} (pl : pool.Pool) (m w : Usize), Row p → FitMemory p j (memory id pl) → (memory id pl).count ≤ 8192 →
    m.val = deg p.cores → w.val = kept p → pool.Pool.bytes pl m w ⦃ r => r.val = heldBytes p (memory id pl) ⦄

end Refine.Serac.Proof
