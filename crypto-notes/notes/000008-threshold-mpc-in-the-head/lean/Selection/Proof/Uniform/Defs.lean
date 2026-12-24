import Selection.Spec.Mqom.Uniform
/-! The algebraic facts behind `UniformInstances`. -/
namespace Selection.Mqom.Uniform
open Faest
open Faest.Prog hiding pure bind

/-- The equations that `Gen` reads from streams. -/
def read (P : Params) (s : Streams 128 P.m P.ne) : Equations P := s.map fun stream =>
  let next (t : Nat) : L P := elem (stream.getD (t / P.eta) 0) (t % P.eta)
  ⟨.ofFn fun j => .ofFn fun c => if c ≤ j then next (j * (j + 1) / 2 + c) else 0, .ofFn fun c => next (P.tri + c)⟩

def values {P : Params} (eqs : Equations P) (w : Vector K 2) : Vector (L P) P.m :=
  eqs.map fun q => dot (mulVec q.A (solution w) + q.b) (solution w)

def packAll (P : Params) (y : Point P) : Vector (L P) P.m := .ofFn fun i => packed i (y[·])

def StreamsUniform : Prop := ∀ P,
  SameLaw ((system : Prog Sig.empty _).bind fun s => .pure (s.streams P)) (vec (vec (bits 128) P.ne) P.m)

def PackedValues : Prop := ∀ P (s : System P) w, values (read P (s.streams P)) w = packAll P (s.eval (unpack w))

def PackInjective : Prop := ∀ P y y', packAll P y = packAll P y' → y = y'

def PointUniform : Prop := ∀ P,
  SameLaw ((vec block 2 : Prog Sig.empty _).bind fun w => .pure (unpack (P := P) w)) point ∧
    ∀ w, (unpack (P := P) w).head = w[0]

end Selection.Mqom.Uniform
