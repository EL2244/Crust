import Faest.Spec.PRP
/-!
# One-wayness of the FAEST public key from AES as a PRP (not for FAEST-EM)

`β` is the number of blocks in the public key: 1 for `λ = 128`, otherwise 2.
-/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-- The blocks `x ⊕ o, …, x ⊕ (o + β − 1)`. -/
def owPoints (β o : Nat) (x : BitVec C.P.nx) : List Block :=
  (List.range β).map fun b => x.setWidth 128 ^^^ BitVec.ofNat 128 (o + b)

/-- Build a public key from the oracle and run the inverter on it. -/
def owRun (β : Nat) (I : PK C.P → Prog Sig.empty C.Key) : Prog PrpSig (PK C.P × C.Key) := do
  let x ← bits C.P.nx
  let ys ← mapList (ask (S := PrpSig)) (C.owPoints β 0 x)
  let pk : PK C.P := ⟨x, ofBits _ (bitsL ys)⟩
  let k' ← (I pk).noOracle
  pure (pk, k')

/-- `D₁`: does the inverter succeed? -/
def owPrp1 (β : Nat) (I : PK C.P → Prog Sig.empty C.Key) : Prog PrpSig Bool := do
  let (pk, k') ← C.owRun β I
  pure (C.validKey pk k')

/-- `D₂`: does it succeed with a key that also matches the oracle on `β` new points? -/
def owPrp2 (β : Nat) (I : PK C.P → Prog Sig.empty C.Key) : Prog PrpSig Bool := do
  let (pk, k') ← C.owRun β I
  let zs ← mapList (ask (S := PrpSig)) (C.owPoints β β pk.x)
  pure (C.validKey pk k' && zs == (C.owPoints β β pk.x).map (C.E k'))

/-- `2^λ / |Y|` -/
def owKappa (β : Nat) : Rat :=
  if β = 1 then 2 ^ C.P.lam / 2 ^ 128 else 2 ^ C.P.lam / (2 ^ 128 * (2 ^ 128 - 1))

def owEps0 (β : Nat) : Rat :=
  if β = 1 then 1 / (2 ^ 128 - 1) else 1 / ((2 ^ 128 - 2) * (2 ^ 128 - 3))

def owBoundPRP (β : Nat) (I : PK C.P → Prog Sig.empty C.Key) (η : Rat) : Rat :=
  4 / 3 * (C.advPRP η (C.owPrp1 β I) + (1 + η) * C.owKappa β * C.advPRP η (C.owPrp2 β I)
    + (1 + η) ^ 2 * C.owKappa β * owEps0 β)

end Ctx
end Faest
