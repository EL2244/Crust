import Faest.Spec.GF
/-!
# VOLE-ZK operations (spec Figs. 7.1, 7.3)

The constraint program is written once, over an abstract set of operations, and run with the
signer's or the verifier's implementation of them.
-/
namespace Faest

structure Alg (K Z : Type) where
  add : Z → Z → Z
  mul : Z → Z → Z
  /-- multiplication by a public constant -/
  smul : K → Z → Z
  /-- `ConstantToVOLE` -/
  const : K → Z
  /-- `AddConstant` -/
  addc : Z → K → Z
  /-- `DegLift` -/
  lift : Z → Nat → Z

variable {n : Nat}

/-- Coefficient-wise sum of two lists (the shorter one is padded at the end). -/
def addCoeffs : List (GF n) → List (GF n) → List (GF n)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addCoeffs p q

/-- Product of polynomials given by coefficient lists, constant term first. -/
def mulCoeffs : List (GF n) → List (GF n) → List (GF n)
  | [], _ => []
  | [a], q => q.map (a * ·)
  | a :: p, q => addCoeffs (q.map (a * ·)) (0 :: mulCoeffs p q)

/-- Signer: a commitment of degree `d` is a polynomial with `d+1` coefficients, constant term first;
the top coefficient is the committed value. -/
def signerAlg (n : Nat) : Alg (GF n) (List (GF n)) where
  add p q :=
    let d := max p.length q.length
    addCoeffs (List.replicate (d - p.length) 0 ++ p) (List.replicate (d - q.length) 0 ++ q)
  mul := mulCoeffs
  smul c p := p.map (c * ·)
  const c := [0, c]
  addc p c := addCoeffs p (List.replicate (p.length - 1) 0 ++ [c])
  lift p f := List.replicate f 0 ++ p.dropLast ++ [0]

/-- Verifier: a commitment is a field element and its degree. -/
def verifierAlg {n : Nat} (Δ : GF n) : Alg (GF n) (GF n × Nat) where
  add a b := let d := max a.2 b.2; (Δ ^ (d - a.2) * a.1 + Δ ^ (d - b.2) * b.1, d)
  mul a b := (a.1 * b.1, a.2 + b.2)
  smul c a := (c * a.1, a.2)
  const c := (c * Δ, 1)
  addc a c := (a.1 + Δ ^ a.2 * c, a.2)
  lift a f := (a.1 * Δ ^ f, a.2 + f)

end Faest
