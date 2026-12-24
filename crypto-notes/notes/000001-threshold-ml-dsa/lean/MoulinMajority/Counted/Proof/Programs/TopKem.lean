import MoulinMajority.Counted.Proof.Programs.TopJoin
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (X)
variable {G : Setup}

abbrev nil : (z : Empty) → _root_.Cost.Val → Nothing z := fun e => e.elim
def Lin.sup (l l' : Lin) : Lin := ⟨max l.a l'.a, max l.b l'.b, max l.t l'.t, max l.z l'.z⟩
theorem Lin.sup_at (l l' : Lin) (π g ζ : ℕ) : max (l.at π g ζ) (l'.at π g ζ) ≤ (l.sup l').at π g ζ :=
  max_le (by simp only [Lin.at, Lin.sup]; gcongr <;> exact le_max_left ..) (by simp only [Lin.at, Lin.sup]; gcongr <;> exact le_max_right ..)
structure KemPrices where
  (many manyStart : Price) (safe : Prices4) (safeSeat : ℕ) (core : Prices4) (coreEnd : Price)
  (vault : Prices4) (wire wire' : Price) (square wireSeat : ℕ) (ora whole head : Lin)
namespace KemPrices
variable (P : KemPrices)
def game : Lins := ⟨⟨0, 0, 0, 1⟩, .zero, .zero, .zero⟩
def ring : Lin := (P.many.on game).add lift 0
def underSafe : Lins := ⟨P.ring.add (2 ^ 15) 0, .zero, P.whole, P.head⟩
def overSafe : Lins := (P.safe.on P.underSafe).up
def underCore : Lins :=
  ⟨P.ora, P.overSafe.show.add (2 ^ 39) 32, P.overSafe.sec.add (2 ^ 30) 32, P.overSafe.ora.add (2 ^ 30) 32⟩
def overCore : Lins := (P.core.on P.underCore).up
def move : Lin := ((P.wire.on (P.vault.on P.overCore)).sup (P.wire'.on (P.vault.on P.overCore))).add (lift + 100) 0
def last : Lin := (P.coreEnd.on P.underCore).add 2000 0
def seat : Lin := (P.manyStart.on game).add (P.safeSeat + P.wireSeat) 1
end KemPrices
theorem sec_up (β : ℕ) (φ : Fees) (x : SecretCall G) : (secPort β φ).fee x + 8 + 2 ^ 20 + 330 ≤ (secPort β φ.up).fee x := by
  cases x <;> simp only [secPort, port, secFee, Fees.up, lift] <;> omega
theorem move_up (φ : Fees) (x : Move G) : moveFee φ x + 8 + 2 ^ 20 + 330 ≤ moveFee φ.up x := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> simp only [moveFee, Fees.up, lift] <;> omega
theorem beneath_up (β : ℕ) (φ : Fees) (ideal : Bool) (x : StepCall G ⊕ SecretCall G) :
    (beneathPort β φ ideal).fee x + 8 + 2 ^ 20 + 330 ≤ (beneathPort β φ.up ideal).fee x := by
  rcases x with (x | _ | _) | x
  exacts [move_up φ x, by simp only [beneathPort, port, Fees.up, lift]; omega, by simp only [beneathPort, port, Fees.up, lift]; omega,
    sec_up β φ x]
end MoulinMajority.Counted.Programs
