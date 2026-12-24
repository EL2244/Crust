import NistP.Spec.Exec
import NistP.Scalar.Schedule

/-!
# A checker for comb tables

A comb table holds the multiples `top ± c₀ ± c₁ ± ..` of a point (`Sched.Table`). Two entries whose
indices differ in bit `u` differ by `2 c_u P`, so each entry but one costs one `isAdd`.
Soundness is in `NistP.Spec.CombThm`.
-/
namespace NistP.Params
variable (c : Params)

/-- `k P` by the incomplete Jacobian formulas and one inversion; `none` if a step is exceptional. -/
def mulAff (k : Nat) (P : Nat × Nat) : Option (Nat × Nat) :=
  match Jac.mul c.p (c.p - 3) k P.1 P.2 with
  | ⟨X, Y, Z⟩ =>
    cond (Nat.beq k 0 || Nat.beq (Z % c.p) 0) none
      (seq (invMod Z c.p) fun i => seq (X * i * i % c.p) fun x =>
        seq (Y * i * i * i % c.p) fun y => some (x, y))

/-- `k P` for an integer `k`, taken modulo the group order. -/
def mulInt (k : Int) (P : Nat × Nat) : Option (Nat × Nat) := c.mulAff (k % c.n).toNat P

/-- `k P`, given `D = j P`: from `D` if `j` divides `k`. -/
def mulFrom (k j : Int) (P D : Nat × Nat) : Option (Nat × Nat) :=
  if k % j = 0 then c.mulInt (k / j) D else c.mulInt k P

/-- The entries at even slots, if every entry at an odd slot is the one before it plus `D`. -/
def evens (D : Nat × Nat) : List (Nat × Nat) → Option (List (Nat × Nat))
  | [] => some []
  | [_] => none
  | A :: B :: t =>
    cond (isAdd c.p (c.p - 1) A.1 A.2 D.1 D.2 B.1 B.2)
      (match evens D t with
        | none => none
        | some r => some (A :: r))
      none

/-- Entry `i` is `(top + signedSum low i) P`, given `D = j P`. -/
def isCombAux (P : Nat × Nat) : List Int → Int → Int → Nat × Nat → List (Nat × Nat) → Bool
  | [], top, _, _, l =>
    match l, c.mulInt top P with
    | [E], some E' => Nat.beq E.1 E'.1 && Nat.beq E.2 E'.2
    | _, _ => false
  | a :: low, top, j, D, l =>
    match c.mulFrom (2 * a) j P D with
    | none => false
    | some D' =>
      match c.evens D' l with
      | none => false
      | some r => isCombAux P low (top - a) (2 * a) D' r

/-- The list has `2 ^ T.low.length` reduced entries, and entry `i` is `T.entry i` times `P`. -/
def isComb (T : Sched.Table) (P : Nat × Nat) (l : List (Nat × Nat)) : Bool :=
  c.reduced l && c.isCombAux P T.low T.top 1 P l

/-- One list of entries for each table. -/
def isCombs (P : Nat × Nat) : List Sched.Table → List (List (Nat × Nat)) → Bool
  | [], [] => true
  | T :: Ts, l :: ls => c.isComb T P l && isCombs P Ts ls
  | _, _ => false

/-- `H` is a point with `D H = G`, and the lists hold the multiples of `H` that the tables name. -/
def isTables (Ts : List Sched.Table) (D : Int) (H : Nat × Nat) (ls : List (List (Nat × Nat))) :
    Bool :=
  c.onCurve H.1 H.2 && c.mulInt D H == c.g && c.isCombs H Ts ls

end NistP.Params
