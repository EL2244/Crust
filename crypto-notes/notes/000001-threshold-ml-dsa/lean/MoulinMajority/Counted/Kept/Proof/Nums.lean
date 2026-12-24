import MoulinMajority.Counted.Kept.Proof.End
import MoulinMajority.Counted.Kept.Proof.EndUp
import MoulinMajority.Counted.Proof.Forgery.Nums
open Cost MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Close MoulinMajority.Counted.Forgery.Lattice MoulinMajority.Counted.Programs.Simulator
noncomputable section
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Kept
open Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority MoulinMajority.Counted.Programs
open MoulinMajority.Counted.Forgery (KemCovers UpCovered kemText upText kemWays upWays)

theorem claims_at {c : ℕ → ℕ → ℕ} (kem : KemCovers (c 0) kemText kemWays) (key : UpCovered (c 1) upText upWays prices keyLast)
    (sis : UpCovered (c 2) upText upWays prices sisLast) (a₀ : More kemNums (c 0)) (a₁ : More keyNums (c 1))
    (a₂ : More sisNums (c 2)) (r₀ : Wider kemRows (c 0)) (r₁ : Wider keyRows (c 1)) (r₂ : Wider sisRows (c 2)) : Claims c :=
  claims_by c
    (fun b => kem_of (r := fun β => sized β) kemWays (fun _ _ h => ⟨rfl, h⟩) (fun _ => wire_cert) (fun _ k => vault_cert k false)
      (fun _ k => core_verdict k b) (fun _ => safe_cert) (fun _ => many_cert) (fun _ => Route.routes_ora) (fun _ => Route.routes_fun) kem a₀ r₀)
    (fun _ => broken')
    (kem_of (r := fun _ => any) kemWays (fun _ _ _ => trivial) (fun _ => wire_cert) (fun _ k => vault_cert k false)
      (fun _ => core_whole) (fun _ => safe_cert) (fun _ => many_cert) (fun _ => Route.routes_ora) (fun _ => Route.routes_fun) kem a₀ r₀)
    (fun _ k A _ => broken_le k A) (fun _ A h => broken_bound A h)
    (key_of upWays (fun _ => wire_cert) (fun _ k => vault_cert k true) (fun _ => relay_cert) (fun _ => sim_cert)
      (fun _ => Box.oneCert) (fun _ => Box.coreOfCert) (fun _ => Route.routes_ora) (fun _ => Route.routes_even_short)
      (fun _ => keyCert) key a₁ r₁)
    (sis_of upWays (fun _ => wire_cert) (fun _ k => vault_cert k true) (fun _ => relay_cert) (fun _ => sim_cert)
      (fun _ => Box.oneCert) (fun _ => Box.coreOfCert) (fun _ => Route.routes_ora) (fun _ => Route.routes_even_short)
      (fun _ => sisCert) sis a₂ r₂)
end MoulinMajority.Counted.Kept
