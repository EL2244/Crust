/-!
# Divsteps

A *divstep* (Bernstein and Yang, "Fast constant-time gcd computation and modular inversion", 2019)
acts on a counter and two integers `f` (odd) and `g`.  It makes `g` even by adding or subtracting
`f`, halves it, and sometimes exchanges the roles of the two numbers; the counter decides when.
For the rules named below, `g = 0` and `f = ± gcd` after enough steps (`Count*.lean`); this is not so for
every choice of the parameters.

All variants used here are instances of one step with four public parameters (`Kind`); a `Rule` says
which kind step number `k` has.  The counter `y` is always normalised so that it is an integer, starts
at `0`, and an exchange happens when `g` is odd and `0 ≤ y`.

This file imports nothing and everything in it is computable.
-/
namespace NistP.Inversion

/-- The state of the iteration: the counter `y`, the odd number `f`, and `g`. -/
structure State where
  y : Int
  f : Int
  g : Int
  deriving Repr, DecidableEq

/-- The public parameters of one step.
* `swapAdd`: on an exchange the new `g` is `(g + f)/2` if true, `(g - f)/2` if false;
* `keepAdd`: the same choice when `g` is odd and there is no exchange;
* `inc`: without exchange the counter grows by 1 if true, by 0 if false;
* `off`: on an exchange the counter becomes `-y - 1` if true, `-y` if false. -/
structure Kind where
  swapAdd : Bool
  keepAdd : Bool
  inc : Bool
  off : Bool
  deriving Repr, DecidableEq

/-- `1` for true, `-1` for false. -/
def sign (b : Bool) : Int := if b then 1 else -1

/-- `1` for true, `0` for false. -/
def bit (b : Bool) : Int := if b then 1 else 0

/-- One step.  The divisions are exact when `f` is odd. -/
def step (k : Kind) (s : State) : State :=
  if s.g % 2 = 0 then ⟨s.y + bit k.inc, s.f, s.g / 2⟩
  else if 0 ≤ s.y then ⟨-s.y - bit k.off, s.g, (s.g + sign k.swapAdd * s.f) / 2⟩
  else ⟨s.y + bit k.inc, s.f, (s.g + sign k.keepAdd * s.f) / 2⟩

/-- A rule gives the kind of step number `0, 1, 2, ..`; it does not depend on the data. -/
abbrev Rule := Nat → Kind

/-- The state after `n` steps. -/
def run (r : Rule) (s : State) : Nat → State
  | 0 => s
  | n + 1 => step (r n) (run r s n)

/-- The rule `r` from its step number `m` on. -/
def Rule.drop (r : Rule) (m : Nat) : Rule := fun k => r (m + k)

/-- `m` steps of `r`, then the rule `r'` from its beginning. -/
def Rule.append (r : Rule) (m : Nat) (r' : Rule) : Rule := fun k => if k < m then r k else r' (k - m)

/-- The starting state for modulus `f` and input `g`. -/
def start (f g : Int) : State := ⟨0, f, g⟩

/-! ## The rules -/

/-- The divstep with `δ` starting at `1/2` ("half-delta"; Wuille, Maxwell and O'Connor,
"Bounds on divsteps iterations in safegcd", 2021; see also ePrint 2021/549), with `y = δ - 1/2`:
`(δ, f, g) ↦ (1 - δ, g, (g - f)/2)` if `δ > 0` and `g` is odd, else `(1 + δ, f, (g + (g mod 2) f)/2)`. -/
def halfKind : Kind := ⟨false, true, true, false⟩

/-- All steps are half-delta divsteps. -/
def halfDelta : Rule := fun _ => halfKind

/-- The same map with `δ` starting at `1` (Bernstein and Yang), with `y = δ - 1`. -/
def oneKind : Kind := ⟨false, true, true, true⟩

/-- All steps are the original divsteps. -/
def oneDelta : Rule := fun _ => oneKind

/-- A step whose sign is public: `g` odd always becomes `(g ± f)/2` with the given sign, exchange or not. -/
def publicKind (add inc : Bool) : Kind := ⟨add, add, inc, false⟩

/-- The rule of period three with public signs `-, -, +` and increments `0, 1, 1`.  It needs about 15%
more steps than the half-delta rule, but a step has fewer instructions and a shorter dependency chain. -/
def periodThree : Rule := fun k =>
  match k % 3 with
  | 0 => publicKind false false
  | 1 => publicKind false true
  | _ => publicKind true true

/-- A rule of period 50 for passes of 50 steps: sixteen periods of `periodThree`, then `(-, 0)` and `(+, 1)`. -/
def periodFifty : Rule := fun k =>
  if k % 50 = 49 then publicKind true true else periodThree (k % 50)

/-- Always subtract, always increment: the cheapest step, and a slow rule. -/
def alwaysSubtract : Rule := fun _ => publicKind false true

/-! ## The textbook forms, for comparison with the literature -/

/-- The divstep of Bernstein and Yang on `(δ, f, g)` with an integer `δ`. -/
def divstep (δ f g : Int) : Int × Int × Int :=
  if 0 < δ ∧ g % 2 = 1 then (1 - δ, g, (g - f) / 2) else (1 + δ, f, (g + g % 2 * f) / 2)

/-- The same map on `(2δ, f, g)`, which also covers half-integer `δ`. -/
def divstepDoubled (d f g : Int) : Int × Int × Int :=
  if 0 < d ∧ g % 2 = 1 then (2 - d, g, (g - f) / 2) else (2 + d, f, (g + g % 2 * f) / 2)

example : run halfDelta (start 21 14) 3 = ⟨0, 7, 0⟩ := by decide
example : (run periodThree (start 101 37) 20).g = 0 := by decide

end NistP.Inversion
