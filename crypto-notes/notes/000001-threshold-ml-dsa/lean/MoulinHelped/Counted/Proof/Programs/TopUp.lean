import MoulinHelped.Counted.Proof.Programs.TopKem
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs
open Classical Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open scoped ENNReal

structure UpPrices where
  (inner : Prices4) (innerEnd : Price) (one : Prices4) (oneEnd : Price) (sim : Prices4) (simEnd : Price)
  (relay : Prices4) (relayStart relaySeat : Price) (vault : Prices4) (wire wire' : Price) (square wireSeat : ℕ) (ora whole head : Lin)
namespace UpPrices
variable (P : UpPrices) (low : Lins)
def underInner : Lins := ⟨low.move.add (2 ^ 29) 8, .zero, .zero, (low.ora.add (2 ^ 29) 8).plus P.ora⟩
def overInner : Lins := (P.inner.on (P.underInner low)).up
def overOne : Lins := (P.one.on (P.overInner low)).up
def overSim : Lins := (P.sim.on (P.overOne low)).up
def underRelay : Lins :=
  ⟨(P.overSim low).move.add (2 ^ 46) 32, .zero, P.whole, ((P.overSim low).ora.add (2 ^ 29) 8).plus P.head⟩
def overRelay : Lins := (P.relay.on (P.underRelay low)).up
def move : Lin := ((P.wire.on (P.vault.vaultOn (P.overRelay low))).sup (P.wire'.on (P.vault.vaultOn (P.overRelay low)))).add (lift + 200) 0
def last : Lin := (((P.innerEnd.on (P.underInner low)).plus (P.oneEnd.on (P.overInner low))).plus (P.simEnd.on (P.overOne low))).add 2000 0
def start : Lin := (P.last low).plus (P.relayStart.on (P.underRelay low))
def seat : Lin := (P.relaySeat.on (P.underRelay low)).add P.wireSeat 1
end UpPrices
theorem box_up (β : ℕ) (φ : Fees) (x : MoulinMajority.IdealSigner.Call) : (boxPort β φ).fee x + 8 + 2 ^ 20 + 330 ≤ (boxPort β φ.up).fee x := by
  simp only [boxPort, port, Fees.up, lift]; split_ifs <;> omega
theorem ask_up (β : ℕ) (φ : Fees) (x : MoulinMajority.Reduction.Ask) : (askPort β φ).fee x + 8 + 2 ^ 20 + 330 ≤ (askPort β φ.up).fee x := by
  simp only [askPort, port, Fees.up, lift]; split_ifs <;> omega
end MoulinHelped.Counted.Programs
