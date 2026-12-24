import Refine.Serac.Proof.Deposits.Send
import Refine.Serac.Proof.Deposits.Sums
/-! # The claim on deposits -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

theorem deposits_holds : Deposits := fun W =>
  ⟨fun sh L layer _ pool β _ hs _ hn hl hk hβ => ⟨fun kits h0 h1 h e => of_pool_spec W sh L layer pool β kits hs hn hl hk hβ h0 h1 h e,
    fun g nonces h1 h e => of_nonces_spec W sh L layer pool β g nonces hs hn hl hβ h1 h e⟩,
  fun t count all ht hc => ⟨pool_sums_spec W t count all ht hc, nonce_sums_spec W count all hc⟩⟩

end Refine.Serac.Proof
