/-! Arithmetic in Z[Y]/(Y^d+1) on coefficient lists (lowest degree first), for checking constants by kernel evaluation. -/
namespace PrimeCert

/-- Multiplication by Y: coefficients move up one place and the top one wraps round with a minus sign. -/
def mulY (b : List Int) : List Int := (-(b.getLastD 0)) :: b.dropLast

/-- The product a * b, by Horner's rule in a. The result has the length of b. -/
def ringMul : List Int → List Int → List Int
  | [], b => b.map fun _ => 0
  | c :: a, b => List.zipWith (fun x y => c * x + y) b (mulY (ringMul a b))

/-- a(y) mod p. -/
def evalMod (y p : Int) : List Int → Int
  | [] => 0
  | c :: a => (c + y * evalMod y p a) % p

/-- t * t' = p, t(y) = 0 and y^d = -1 mod p, and p divides (Y - y) * t'.
The last says that Y - y lies in the ideal (t), so the kernel of evaluation at y is exactly (t). -/
def ringCheck (d : Nat) (p y : Int) (t t' : List Int) : Bool :=
  t.length == d && t'.length == d && ringMul t t' == p :: List.replicate (d - 1) 0 &&
  evalMod y p t == 0 && (y ^ d + 1) % p == 0 && (ringMul [-y, 1] t').all (fun c => c % p == 0)

end PrimeCert
