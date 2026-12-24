import Graupel.Flat.Statement.Setup
import Graupel.Statement.Protocol
/-! # Flat Graupel: what a party forms from its share

Each value below is a public affine map of one party's share x of the opening key, for the signer set S, before noise is
added. The least signer adds the constant parts. The parties run these maps on their shares, and the reductions run
them on values that do not depend on the key. -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common
variable (E : Evaluator) (T : Table) (b : E.Block) (k : Fin 7) (S : Finset Party) (j : Party) (x : RQ)

/-- The additive share of party j in the phase of ct. -/
def part (ct : Ciphertext) : RQ := ct.2 * (lagrange S j • x) + if IsLeast (S : Set Party) j then ct.1 else 0
/-- The share of gk / P: P ^ 3 times coefficient X ^ (16 l) of component 0. -/
def keyValues (n : Fin 42) : ZQ :=
  P ^ 3 * coefficients (part S j x (E.ctGate b k ⟨n / 14, by omega⟩)) ⟨16 * (n % 14), by omega⟩
/-- The share of the nonce. The part that faces s₂ also holds M_w times the share of gk / P. -/
def nonceValues : Fin (5 * 256 + 6 * 256) → ZQ :=
  readNonce k (fun g => part S j x (E.ctNonce b g)) +
    Fin.append 0 fun i => ∑ n, ((T.wMatrix i n).valMinAbs : ZQ) * keyValues E b k S j x n
/-- The share of v: coefficient 0 of the share of the phase. -/
def valueValues (ct : Ciphertext) (_ : Fin 1) : ZQ := coefficients (part S j x ct) 0
/-- The share of uk / P ^ 4. -/
def unlockValues : Fin (11 * 256) → ZQ := E.readKey k fun g => part S j x (E.ctUnlock b g)
/-- The share of c s₁ / q, plus M times the share of uk / P ^ 4. -/
def responseValues (c : Challenge) : Vec 5 ZQ := fun i =>
  coefficients (part S j x (T.ctResponse c)) (i.castLE (by decide)) +
    ∑ m, ringMul (fun e => ((T.zMatrix i.divNat m e).valMinAbs : ZQ)) (unlockValues E b k S j x) m i.modNat
/-- The eight products with lock secrets, as the build of party i forms them: four on v - v', one on 1 - b, and three on
the groups of gk - gk'. -/
def Evaluator.products (i : Party) (c : Challenge) (r : Report) (v' : Fin P4) (n : Fin 8) : Ciphertext :=
  if n.val < 4 then E.switch i T.toTable (.ofNat 5 n) (minusValue (E.value i T.toTable b k c) v')
  else E.switch i T.toTable 4
    (if n = 4 then E.reject i T.toTable b k (rangeOf v') else minusKey (E.ctGate b k (.ofNat 3 (n - 5))) r (.ofNat 3 (n - 5)))
/-- The coefficients X ^ (16 l) to X ^ (16 l + 15) of each component, as four polynomials. -/
def windowColumns {β : Type} [Zero β] (l : Fin 14) (v : Vec 60 β) : Vec 4 β :=
  lockColumns fun i => v ⟨256 * (i / 256) + (i % 256 + 16 * l) % 256, by omega⟩
/-- The share of the lock at place π, for the matrices B₀ to B₃, the last stream X and the eight products ct: the base's
sum, the terms C_l on the windows of the last three products, and the signs of the unlock key with their weights. -/
def lockValues (B : Fin 4 → LockMatrix) (X : LastStream) (ct : Fin 8 → Ciphertext) (π : Fin 1408) : ZQ :=
  let y (n : Fin 8) := coefficients (part S j x (ct n))
  let last (n : Fin 43) (v : Vec 4 ZQ) : ZQ :=
    lockDot (fun c i => ((X ⟨π / 256, by omega⟩ n c i).valMinAbs : ZQ)) v ⟨π % 256, by omega⟩
  let sign (n : ℕ) : ZQ := if h : n < 11 * 256 then unlockValues E b k S j x ⟨n, h⟩ else
    if IsLeast (S : Set Party) j then roundedQuotient P4 else 0
  ∑ m : Fin 4, P ^ m.val * lockProduct (B m) (lockColumns (y (m.castLE (by decide)))) (π.castLE (by decide)) +
    last 0 (lockColumns (y 4)) + ∑ c : Fin 3, ∑ l, last (entryOf c l).succ (windowColumns l (y (c.natAdd 5))) +
    ∑ m ∈ range (lockBits #S), signWeight #S m * sign (lockBits #S * π + m)
end Graupel.Flat
