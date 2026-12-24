import MoulinMajority.Counted.Kept.Proof.CombinedEndKey
import MoulinMajority.Counted.Kept.Proof.CombinedEndSis
import MoulinMajority.Counted.Proof.Combined.Top
open MoulinMajority.Counted.Combined MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Lattice MoulinMajority.Counted.Programs.Simulator
noncomputable section
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Kept.Combined
open Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority MoulinMajority.Counted.Programs MoulinMajority.Counted.Combined
open MoulinMajority.Counted.Cheaters (Above probe_cert gate_cert last_cert kept_logs probing gatePrices)
open MoulinMajority.Counted.Cheaters.Coordinator (hubText hubPrice hub_cert)

theorem parts_at {c : ℕ → ℕ → ℕ} (kem : Combined.KemCovers (c 0) Combined.kemText fronted probeWays probeEnd lastOnce lastEach)
    (key : UpCovers (c 1) Combined.upText fronted upWays prices keyLast)
    (sis : UpCovers (c 2) Combined.upText fronted upWays prices sisLast)
    (a₀ : Combined.Fitting fronted kemNums (c 0)) (a₁ : Combined.Fitting fronted keyNums (c 1)) (a₂ : Combined.Fitting fronted sisNums (c 2))
    (l₀ : KemAns (c 0)) (l₁ : KeyAns (c 1)) (l₂ : SisAns (c 2)) : Kem c ∧ Key c ∧ Sis c :=
  ⟨(kem_of fronted (fun _ => hub_cert) (fun _ => gate_cert) probeWays probeEnd lastOnce lastEach (fun _ => probe_cert)
      (fun _ k => vault_cert k false) (fun _ => core_with) (fun _ => safe_cert) (fun _ => many_cert) (fun _ => Route.routes_ora)
      (fun _ => Route.routes_fun) (fun _ k => last_cert k _ fun _ _ _ _ => kept_logs k) ⟨rfl, rfl⟩ kem a₀ l₀),
    (key_of fronted (fun _ => hub_cert) (fun _ => gate_cert) upWays (fun _ => wire_cert) (fun _ k => vault_cert k true)
      (fun _ => relay_cert) (fun _ => sim_cert) (fun _ => Box.oneCert) (fun _ => Box.coreOfCert) (fun _ => Route.routes_ora)
      (fun _ => Route.routes_even_short) (fun _ => keyCert) key a₁ l₁),
    (sis_of fronted (fun _ => hub_cert) (fun _ => gate_cert) upWays (fun _ => wire_cert) (fun _ k => vault_cert k true)
      (fun _ => relay_cert) (fun _ => sim_cert) (fun _ => Box.oneCert) (fun _ => Box.coreOfCert) (fun _ => Route.routes_ora)
      (fun _ => Route.routes_even_short) (fun _ => sisCert) sis a₂ l₂)⟩
end MoulinMajority.Counted.Kept.Combined
