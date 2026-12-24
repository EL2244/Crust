import NistP.Scalar.ExactScalars

/-!
# Schedules that are combs (definitions)

A schedule is a comb if each look-up reads different bits of `x`, with teeth of size `u 2 ^ t / 2`, and the
operands of each step read different bits.  A few listed bits are exempt: they may be read more than once and
with any weight.  Bits from `fix` on are the same in the whole range and do not count.  Each register has a
*shape*: the bits that it reads, and the sum of the sizes of their coefficients.

This file imports no more than Lean's core library; the theorems are in `CombTestThm`.
-/
namespace NistP.Sched

/-- The bit that a sign is read from, if it is below `fix`. -/
def Sel.mask (fix : Nat) : Sel → Nat
  | .bit p | .nbit p => bif Nat.blt p fix then 1 <<< p else 0
  | _ => 0

/-- The shape of a sum of teeth; `sp` is the mask of the exempt bits. -/
def teethShape (u fix sp : Nat) : List Int → List Sel → Option (Nat × Nat)
  | c :: cs, s :: ss =>
    match teethShape u fix sp cs ss with
    | none => none
    | some (P, W) =>
      bif Nat.beq (s.mask fix) 0 then some (P, W)
      else bif !Nat.beq (s.mask fix &&& sp) 0 then some (P, 2 * c.natAbs + W)
      else bif Nat.beq (s.mask fix &&& P) 0 && Group.dyadic u ⟨2 * c, 0, 0⟩ then
        some (s.mask fix ||| P, 2 * c.natAbs + W)
      else none
  | _, _ => some (0, 0)

/-- The shape of register `i`; `env` lists the `len` shapes from the newest to the oldest. -/
def shapeAt (env : List (Nat × Nat)) (len i : Nat) : Nat × Nat :=
  if i < len then env.getD (len - 1 - i) (0, 0) else (0, 0)

/-- The shape of a combination, with powers of two as factors, of registers that read different bits. -/
def Lin.shape (env : List (Nat × Nat)) (len : Nat) : Lin → Option (Nat × Nat)
  | [] => some (0, 0)
  | (c, i) :: l =>
    match Lin.shape env len l with
    | none => none
    | some (P, W) =>
      bif isPow2 c.natAbs && Nat.beq ((shapeAt env len i).1 &&& P) 0 then
        some ((shapeAt env len i).1 ||| P, c.natAbs * (shapeAt env len i).2 + W)
      else none

def Step.shape (u fix sp : Nat) (tables : List Table) (env : List (Nat × Nat)) (len : Nat) :
    Step → Option (Nat × Nat)
  | .look tab top low =>
    let T := tables.getD tab default
    if tab < tables.length ∧ low.length = T.low.length then
      teethShape u fix sp (T.top :: T.low) (top :: low)
    else none
  | s => Lin.shape env len s.out

/-- The weight is within the limits of the exact test, for `b` exempt bits. -/
def small (n u b W : Nat) : Bool :=
  Nat.ble (2 ^ b * (W / n + 1)) 4096 && Nat.ble (2 ^ b * (W / (u * n) + 1)) 64

/-- All combinations that must not vanish have a shape of small weight; `W` is that of the result. -/
def Step.small (n u b : Nat) (env : List (Nat × Nat)) (len : Nat) (s : Step) (W : Nat) : Bool :=
  (s.forbid.all fun l => (Lin.shape env len l).any fun r => Sched.small n u b r.2) &&
    (s.mayVanish || Sched.small n u b W)

/-- The shapes of all registers. -/
def shapes (n u fix sp b : Nat) (tables : List Table) :
    List Step → List (Nat × Nat) → Nat → Option (List (Nat × Nat))
  | [], env, _ => some env
  | s :: ss, env, len =>
    match s.shape u fix sp tables env len with
    | none => none
    | some (P, W) => forceNat P fun P => forceNat W fun W => forceNat (len + 1) fun len' =>
      test (s.small n u b env len W) (fun _ => shapes n u fix sp b tables ss ((P, W) :: env) len')
        fun _ => none

/-- The schedule is a comb of small weight, but for the listed bits; `u` is odd and prime to `n`. -/
def Schedule.isComb (S : Schedule) (n u fix : Nat) (exempt : List Nat := []) : Bool :=
  Nat.beq (u % 2) 1 && Nat.beq (Nat.gcd u n) 1 &&
    (forceNat n fun n => forceNat ((exempt.map (1 <<< ·)).foldr (· ||| ·) 0) fun sp =>
      shapes n u fix sp exempt.length S.tables S.steps [] 0).isSome

/-- The same for all ranges that `Schedule.exceptions` goes through. -/
def Schedule.isCombFor (S : Schedule) (n : Nat) (r : Recoding) (D k₀ : Nat) (exempt : List Nat := []) :
    Bool :=
  (r.ranges n k₀).all fun R => S.isComb n (D / Nat.gcd D (2 ^ 64)) R.fix exempt

end NistP.Sched
