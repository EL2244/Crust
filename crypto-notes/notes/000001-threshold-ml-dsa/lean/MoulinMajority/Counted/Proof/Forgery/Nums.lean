import MoulinMajority.Counted.Proof.Forgery.EndUp
import MoulinMajority.Counted.Proof.Forgery.KeyStub
import MoulinMajority.Counted.Proof.Forgery.RelayStub
import MoulinMajority.Counted.Proof.Forgery.RouteStub
import MoulinMajority.Counted.Proof.Programs.BoxCore
import MoulinMajority.Counted.Proof.Programs.BoxOne
import MoulinMajority.Counted.Proof.Programs.GameBLaw
import MoulinMajority.Counted.Proof.Programs.GameStub
import MoulinMajority.Counted.Proof.Programs.SafeStub
import MoulinMajority.Counted.Proof.Programs.SimCert
import MoulinMajority.Counted.Proof.Programs.WireStub
open Cost MoulinMajority.Counted.Forgery.Close MoulinMajority.Counted.Forgery.Lattice MoulinMajority.Counted.Programs.Simulator
noncomputable section
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Forgery
open Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority MoulinMajority.Counted.Programs

def kemWays : KemPrices where
  many := ⟨2 ^ 20, 4, 1, 0, 0, 0⟩
  manyStart := ⟨2 ^ 16, 4, 0, 0, 0, 0⟩
  safe := safePrices
  safeSeat := 16
  core := coreAll
  coreEnd := coreLast
  vault := vaultPrices
  wire := wirePrice
  wire' := refusedPrice
  square := 0
  wireSeat := 2 ^ 21
  ora := Route.oraFee
  whole := Route.wholeLong
  head := Route.headFun
def upWays : UpPrices where
  inner := Box.innerPrices
  innerEnd := Box.innerLast
  one := Box.onePrices
  oneEnd := Box.oneLast
  sim := simPrices
  simEnd := simLast
  relay := relayPrices
  relayStart := relayStart
  relaySeat := relaySeat
  vault := vaultPrices
  wire := wirePrice
  wire' := refusedPrice
  square := 0
  wireSeat := 2 ^ 21
  ora := Route.oraFee
  whole := Route.wholeShort
  head := Route.headEven
abbrev kemText : ℕ := 2 ^ 26 + 3 * (2 ^ 20 + (2 ^ 31 + 2 ^ 10 + 2 ^ 22) + 2 ^ 20 + 2 ^ 16) + 2 ^ 24
abbrev upText : ℕ := 2 ^ 26 + 3 * (2 ^ 20 + 2 ^ 21 + (2 ^ 31 + 2 ^ 28) + 2 ^ 22 + 2 ^ 17 + 2 ^ 22) + 2 ^ 25
theorem claims_at {c : ℕ → ℕ → ℕ} (kem : KemCovers (c 0) kemText kemWays) (key : UpCovered (c 1) upText upWays prices keyLast)
    (sis : UpCovered (c 2) upText upWays prices sisLast) (a₀ : More kemNums (c 0)) (a₁ : More keyNums (c 1))
    (a₂ : More sisNums (c 2)) : Claims c :=
  claims_by c
    (fun b => kem_of (r := fun β => sized β) kemWays (fun _ _ h => ⟨rfl, h⟩) (fun _ => wire_cert) (fun _ k => vault_cert k false)
      (fun _ k => core_verdict k b) (fun _ => safe_cert) (fun _ => many_cert) (fun _ => Route.routes_ora) (fun _ => Route.routes_fun) kem a₀)
    (fun _ => broken')
    (kem_of (r := fun _ => any) kemWays (fun _ _ _ => trivial) (fun _ => wire_cert) (fun _ k => vault_cert k false)
      (fun _ => core_whole) (fun _ => safe_cert) (fun _ => many_cert) (fun _ => Route.routes_ora) (fun _ => Route.routes_fun) kem a₀)
    (fun _ k A _ => broken_le k A) (fun _ A h => broken_bound A h)
    (key_of upWays (fun _ => wire_cert) (fun _ k => vault_cert k true) (fun _ => relay_cert) (fun _ => sim_cert)
      (fun _ => Box.oneCert) (fun _ => Box.coreOfCert) (fun _ => Route.routes_ora) (fun _ => Route.routes_even_short)
      (fun _ => keyCert) key a₁)
    (sis_of upWays (fun _ => wire_cert) (fun _ k => vault_cert k true) (fun _ => relay_cert) (fun _ => sim_cert)
      (fun _ => Box.oneCert) (fun _ => Box.coreOfCert) (fun _ => Route.routes_ora) (fun _ => Route.routes_even_short)
      (fun _ => sisCert) sis a₂)
end MoulinMajority.Counted.Forgery
