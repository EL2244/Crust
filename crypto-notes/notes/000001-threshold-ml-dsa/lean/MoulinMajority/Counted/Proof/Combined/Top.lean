import MoulinMajority.Counted.Proof.Combined.EndKey
import MoulinMajority.Counted.Proof.Combined.EndSis
import MoulinMajority.Counted.Proof.Coordinator.GateStub
import MoulinMajority.Counted.Proof.Coordinator.HubLogTop
import MoulinMajority.Counted.Proof.Coordinator.LastStub
import MoulinMajority.Counted.Proof.Forgery.Nums
open MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Lattice MoulinMajority.Counted.Programs.Simulator
noncomputable section
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Combined
open Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority MoulinMajority.Counted.Programs
open MoulinMajority.Counted.Cheaters (Above probe_cert gate_cert last_cert kept_logs probing gatePrices)
open MoulinMajority.Counted.Cheaters.Coordinator (hubText hubPrice hub_cert)

def fronted : Cheaters.Above := ⟨hubPrice, 2 ^ 15, 2 ^ 9, gatePrices, ⟨55 * 2 ^ 31 + 2 ^ 17, 2752, 0, 0, 0, 13⟩, 3 * 2 ^ 30, 17⟩
def probeWays : KemPrices := { kemWays with core := corePrices, wire := probing wirePrice, wire' := probing refusedPrice }
def probeEnd : Price := ⟨2 ^ 13, 0, 0, 0, 0, 1⟩
def lastOnce : Price := ⟨2 ^ 44, 2 ^ 21, 0, 0, 0, 21⟩
def lastEach : Price := ⟨7 * 2 ^ 47 + 2 ^ 21, 2 ^ 12, 0, 0, 0, 1⟩
abbrev kemText : ℕ := hubText + 3 * 2 ^ 22 + 3 * (2 ^ 26 + 2 ^ 14) + 9 * (2 ^ 20 + (2 ^ 31 + 2 ^ 10) + 2 ^ 20 + 2 ^ 16 + 2 ^ 23) + 2 ^ 26
abbrev upText : ℕ := hubText + 3 * 2 ^ 22 + 3 * 2 ^ 26 + 9 * (2 ^ 20 + 2 ^ 21 + (2 ^ 31 + 2 ^ 28) + 2 ^ 22 + 2 ^ 17 + 2 ^ 22) + 2 ^ 27
theorem parts_at {c : ℕ → ℕ → ℕ} (kem : KemCovers (c 0) kemText fronted probeWays probeEnd lastOnce lastEach)
    (key : UpCovers (c 1) upText fronted upWays prices keyLast)
    (sis : UpCovers (c 2) upText fronted upWays prices sisLast)
    (a₀ : Fitting fronted kemNums (c 0)) (a₁ : Fitting fronted keyNums (c 1)) (a₂ : Fitting fronted sisNums (c 2)) :
    Kem c ∧ Key c ∧ Sis c :=
  ⟨(kem_of fronted (fun _ => hub_cert) (fun _ => gate_cert) probeWays probeEnd lastOnce lastEach (fun _ => probe_cert)
      (fun _ k => vault_cert k false) (fun _ => core_with) (fun _ => safe_cert) (fun _ => many_cert) (fun _ => Route.routes_ora)
      (fun _ => Route.routes_fun) (fun _ k => last_cert k _ fun _ _ _ _ => kept_logs k) ⟨rfl, rfl⟩ kem a₀),
    (key_of fronted (fun _ => hub_cert) (fun _ => gate_cert) upWays (fun _ => wire_cert) (fun _ k => vault_cert k true)
      (fun _ => relay_cert) (fun _ => sim_cert) (fun _ => Box.oneCert) (fun _ => Box.coreOfCert) (fun _ => Route.routes_ora)
      (fun _ => Route.routes_even_short) (fun _ => keyCert) key a₁),
    (sis_of fronted (fun _ => hub_cert) (fun _ => gate_cert) upWays (fun _ => wire_cert) (fun _ k => vault_cert k true)
      (fun _ => relay_cert) (fun _ => sim_cert) (fun _ => Box.oneCert) (fun _ => Box.coreOfCert) (fun _ => Route.routes_ora)
      (fun _ => Route.routes_even_short) (fun _ => sisCert) sis a₂)⟩
end MoulinMajority.Counted.Combined
