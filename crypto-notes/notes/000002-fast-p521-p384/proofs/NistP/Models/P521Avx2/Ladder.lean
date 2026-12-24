import NistP.Models.Link.Build
import NistP.Spec.Params
/-!
# P-521 in AVX2 lanes: the ladder, product by product

Stage 0 is the product of two elements.
-/
namespace NistP.Models.P521Avx2.Model
open NistP.Link NistP.Arith.Net

def product : Slp := ⟨2, [.mul (.var 0) (.var 1)], [2]⟩

def mul (a b : Lin) : NetM Lin := do pure ((← app 0 [a, b] 1).getD 0 default)

def sq (a : Lin) : NetM Lin := mul a a

def half (a : Lin) : Lin := (((params521.p + 1) / 2 : Nat) : Int) * a

local infixr:75 " ⬝ " => fun (c : Int) (a : Lin) => c * a

/-- The state of the doublings; `y` and `h` are the y-coordinate and its square. -/
structure State where
  nu : Lin
  m : Lin
  u : Lin
  y : Lin
  h : Lin
  z : Lin

def tangent (nu r y h z : Lin) : NetM State := do
  let m ← sq nu
  pure ⟨nu, m, 2 ⬝ m - r, y, h, z⟩

def start (x y f : Lin) : NetM State := do
  let ff ← sq f
  let nu := half (3 ⬝ (← mul (ff + x) (ff - x)))
  let h ← sq y
  tangent nu (6 ⬝ (← mul x h)) y h (Lin.const 1)

def nextY (s : State) : NetM (Lin × Lin) := do
  let a ← sq s.u
  pure ((← mul (s.u + s.nu + 2 ⬝ s.h) (2 ⬝ (2 ⬝ s.h - s.u - s.nu))) + 2 ⬝ (a + s.m), a)

def once (s : State) : NetM State := do
  let (y, a) ← nextY s
  let h ← sq y
  tangent (h + s.m - 2 ⬝ a - (← sq (s.nu - y))) (8 ⬝ (← mul (s.u + s.m) h)) y h s.z

def finish (s : State) (z : Lin) : NetM (Lin × Lin × Lin) := do
  pure (12 ⬝ (s.u + s.m), 27 ⬝ (← nextY s).1, z)

/-- The result `(X, Y, z)` stands for `(X, Y, 2 z)`. -/
def double : Nat → State → NetM (Lin × Lin × Lin)
  | 0, s => pure (s.u, s.y, s.z)
  | 1, s => do finish s ((-3) ⬝ (← mul s.y s.z))
  | n + 2, s => do
    let t ← once s
    let cz ← mul (s.h + t.h - (← sq (t.y - s.y))) s.z
    if n = 0 then finish t (3 ⬝ cz) else double n { ← once t with z := 2 ⬝ cz }

structure Sum where
  x : Lin
  y : Lin
  z : Lin
  q : Lin
  r : Lin
  w : Lin

/-- Adds the entry `(x, 2 y)`. -/
def add (p : Lin × Lin × Lin) (x y2 : Lin) : NetM Sum := do
  let (x1, y1, z) := p
  let zz ← sq z
  let h := (← mul (4 ⬝ zz) x) - x1
  let r := (← mul (← mul (4 ⬝ zz) z) y2) - y1
  let hh ← sq h
  let j ← mul hh h
  let v ← mul hh x1
  let q := 3 ⬝ v + j - (← sq r)
  let w ← mul j (y1 + q)
  pure ⟨v - q, (← mul q (r + j)) - w, zz + hh - (← sq (h - z)), q, r, w⟩

def afterAdd (s : Sum) : NetM State := do
  let h ← sq s.y
  let nu := half ((← mul (2 ⬝ s.y + s.q) (2 ⬝ s.y + s.r - s.q)) - 4 ⬝ h - s.y - s.w)
  tangent nu (6 ⬝ (← mul s.x h)) s.y h s.z

end NistP.Models.P521Avx2.Model
