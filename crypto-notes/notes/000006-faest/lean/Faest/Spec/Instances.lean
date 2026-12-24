import Faest.Spec.Scheme
import Faest.Spec.Constraints
/-! # The twelve parameter sets (spec Table 3.2) -/
namespace Faest

inductive ParamSet where
  | f128s | f128f | f192s | f192f | f256s | f256f
  | em128s | em128f | em192s | em192f | em256s | em256f
  deriving DecidableEq, Repr

namespace ParamSet

/-- `(λ, EM, ℓ, τ, w_grind, T_open, n_mult)` -/
def row : ParamSet → Nat × Bool × Nat × Nat × Nat × Nat × Nat
  | f128s => (128, false, 960, 11, 7, 102, 312)
  | f128f => (128, false, 960, 17, 8, 108, 312)
  | f192s => (192, false, 1728, 16, 12, 162, 504)
  | f192f => (192, false, 1728, 24, 8, 163, 504)
  | f256s => (256, false, 2208, 22, 6, 225, 696)
  | f256f => (256, false, 2208, 33, 8, 229, 704)
  | em128s => (128, true, 640, 11, 7, 103, 312)
  | em128f => (128, true, 640, 17, 8, 105, 312)
  | em192s => (192, true, 1152, 16, 8, 162, 504)
  | em192f => (192, true, 1152, 25, 8, 171, 504)
  | em256s => (256, true, 1792, 22, 6, 218, 696)
  | em256f => (256, true, 1792, 33, 8, 229, 704)

def owf (s : ParamSet) : OWF := ⟨s.row.1, s.row.2.1⟩

def params (s : ParamSet) : Params where
  lam := s.row.1
  em := s.row.2.1
  ell := s.row.2.2.1
  tau := s.row.2.2.2.1
  w := s.row.2.2.2.2.1
  Topen := s.row.2.2.2.2.2.1
  nmult := s.row.2.2.2.2.2.2
  nx := s.owf.nx
  ny := s.owf.ny

end ParamSet

/-- FAEST for parameter set `s` and CRT tables `T`. -/
def faest (s : ParamSet) (T : Tables s.params) (skWithX : Bool) : Ctx where
  P := s.params
  T := T
  E := aes _
  owf x k := ofBytes _ (s.owf.eval (bytesOf x) (bytesOf k))
  ext x k := ofBytes _ (s.owf.extend (bytesOf x) (bytesOf k))
  cons A pk w := (mkZK A).allConstraints s.owf w (bytesOf pk.x) (bytesOf pk.y)
  skWithX := skWithX

end Faest
