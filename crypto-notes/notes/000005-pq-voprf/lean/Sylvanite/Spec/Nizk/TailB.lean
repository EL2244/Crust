import Sylvanite.Spec.Nizk.Core
/-!
Tail B: `ρ` batched quadratic constraints over the base field, rows encoded by their values on
`Ω`. Rounds: `Γ → C`, `R → z`, `β → Q`.
-/
open Polynomial
namespace Sylvanite.Nizk

/-- Constraints on a table `W`, indexed by `Con`: a linear part plus, for each group `g` of row
pairs, a weighted sum over the columns of `∑_{(u,v) ∈ g} W_u W_v`. -/
structure Quad (F St Con Grp : Type) (m k : ℕ) where
  lin : St → Con → Fin m → Fin k → F
  pairs : Grp → List (Fin m × Fin m)
  quad : St → Con → Grp → Fin k → F
  tgt : St → Con → F

/-- The left side of constraint `n`. -/
def Quad.lhs {F St Con Grp : Type} [Field F] [Fintype Grp] {m k : ℕ} (Qd : Quad F St Con Grp m k)
    (st : St) (W : Fin m → Fin k → F) (n : Con) : F :=
  ∑ i, ∑ c, Qd.lin st n i c * W i c +
    ∑ g, ∑ c, Qd.quad st n g c * ((Qd.pairs g).map fun p => W p.1 c * W p.2 c).sum

def Quad.Holds {F St Con Grp : Type} [Field F] [Fintype Grp] {m k : ℕ}
    (Qd : Quad F St Con Grp m k) (st : St) (W : Fin m → Fin k → F) : Prop :=
  ∀ n, Qd.lhs st W n = Qd.tgt st n

/-- Parameters and challenge decoders of tail B. Rows have degree at most `d = k + l`, the `Q_j`
at most `dq`; each mask has `nb` shifted rows. -/
structure TailB (F St X Con Grp : Type) (m k l η nz ρ nb dq : ℕ) where
  logN : ℕ
  maxNonce : ℕ
  pt : ℕ → F
  /-- The points of `Ω`, one for each column. -/
  ω : Fin k → F
  shift : Fin nb → ℕ
  front : Front F St X m k nz
  quad : Quad F St Con Grp m k
  decΓ : X → Option (Fin η → (Fin m ⊕ Fin ρ × Fin nb) ⊕ Fin ρ → F)
  decβ : X → Option (Fin ρ → Fin nz ⊕ Con → F)
  grind : X → Bool
  pos : X → Option (List ℕ)

namespace TailB
variable {F St X Con Grp : Type} [Field F] [DecidableEq F] [Inhabited X] [Fintype Con]
  [Fintype Grp] {m k l η nz ρ nb dq : ℕ}

/-- Rows `W`, `B` (sent when opened) and `A` (derived). -/
abbrev Row (m ρ nb : ℕ) := (Fin m ⊕ Fin ρ × Fin nb) ⊕ Fin ρ

inductive Msg (F : Type) (d η nz ρ dq : ℕ)
  | c (C : Polys F η d)
  | z (z : Fin nz → F)
  | q (Q : Polys F ρ dq)

/-- The prover's uniform coins. The constant coefficient of each `A_j` is adjusted. -/
structure Coins (F : Type) (m k l η ρ nb : ℕ) where
  r : Polys F m l
  B : Fin ρ → Polys F nb (k + l)
  A : Polys F ρ (k + l)
  M : Polys F η (k + l)

def getC {d} (ms : List (Msg F d η nz ρ dq)) : Polys F η d :=
  match ms[0]? with | some (Msg.c C) => C | _ => 0
def getZ {d} (ms : List (Msg F d η nz ρ dq)) : Fin nz → F :=
  match ms[1]? with | some (Msg.z z) => z | _ => 0
def getQ {d} (ms : List (Msg F d η nz ρ dq)) : Polys F ρ dq :=
  match ms[2]? with | some (Msg.q Q) => Q | _ => 0

variable (T : TailB F St X Con Grp m k l η nz ρ nb dq)

def chalΓ (xs : List X) : Fin η → Row m ρ nb → F := (T.decΓ (xs.getD 0 default)).getD 0
def chalβ (xs : List X) : Fin ρ → Fin nz ⊕ Con → F := (T.decβ (xs.getD 2 default)).getD 0

/-- The polynomial of degree below `k` with the given values on `Ω`. -/
noncomputable def interp (v : Fin k → F) : F[X] := Lagrange.interpolate Finset.univ T.ω v

/-- The sum of a polynomial over `Ω`. -/
noncomputable def sumΩ (p : F[X]) : F := ∑ c, p.eval (T.ω c)

/-- `P_i = interp(W_i) + Z_Ω r_i`. -/
noncomputable def rowW (W : Fin m → Fin k → F) (r : Polys F m l) (i : Fin m) : F[X] :=
  T.interp (W i) + Lagrange.nodal Finset.univ T.ω * ofFn (l + 1) (r i)

/-- `∑_s X^(shift s) B_s`. -/
noncomputable def shifted (B : Fin nb → F[X]) : F[X] := ∑ s, Polynomial.X ^ T.shift s * B s

noncomputable def rowB (c : Coins F m k l η ρ nb) (j : Fin ρ) (s : Fin nb) : F[X] :=
  ofFn _ (c.B j s)

/-- `A_j`, adjusted so that the mask `T_j = A_j + shifted B_j` sums to zero over `Ω`. -/
noncomputable def rowA (c : Coins F m k l η ρ nb) (j : Fin ρ) : F[X] :=
  ofFn _ (c.A j) - C ((k : F)⁻¹ * T.sumΩ (ofFn _ (c.A j) + T.shifted (rowB c j)))

noncomputable def rows (W : Fin m → Fin k → F) (c : Coins F m k l η ρ nb) : Row m ρ nb → F[X]
  | .inl (.inl i) => T.rowW W c.r i
  | .inl (.inr js) => rowB c js.1 js.2
  | .inr j => T.rowA c j

/-- The batched linear form. -/
def formA (st : St) (x : X) (β : Fin nz ⊕ Con → F) (i : Fin m) (c : Fin k) : F :=
  ∑ r, β (.inl r) * T.front.A st x r i c + ∑ n, β (.inr n) * T.quad.lin st n i c

/-- The batched weights of a group of row pairs. -/
def formD (st : St) (β : Fin nz ⊕ Con → F) (g : Grp) (c : Fin k) : F :=
  ∑ n, β (.inr n) * T.quad.quad st n g c

/-- The batched target. -/
def formT (st : St) (x : X) (β : Fin nz ⊕ Con → F) (z : Fin nz → F) : F :=
  ∑ r, β (.inl r) * (z r - T.front.b st x r) + ∑ n, β (.inr n) * T.quad.tgt st n

/-- `∑ a_i P_i + ∑ δ_g ∑_{(u,v) ∈ g} P_u P_v`. -/
noncomputable def body (st : St) (x : X) (β : Fin nz ⊕ Con → F) (P : Fin m → F[X]) : F[X] :=
  ∑ i, T.interp (T.formA st x β i) * P i +
    ∑ g, T.interp (T.formD st β g) * ((T.quad.pairs g).map fun p => P p.1 * P p.2).sum

/-- The value of `body` at a point `y`, from the values `p` of the rows there. -/
noncomputable def bodyAt (st : St) (x : X) (β : Fin nz ⊕ Con → F) (y : F) (p : Fin m → F) : F :=
  ∑ i, (T.interp (T.formA st x β i)).eval y * p i +
    ∑ g, (T.interp (T.formD st β g)).eval y * ((T.quad.pairs g).map fun q => p q.1 * p q.2).sum

noncomputable def msg (st : St) (W : Fin m → Fin k → F) (c : Coins F m k l η ρ nb) (xs : List X) :
    Msg F (k + l) η nz ρ dq :=
  if xs.length = 1 then .c (degMsg (T.chalΓ xs) (T.rows W c) c.M)
  else if xs.length = 2 then .z (T.front.proj st (xs.getD 1 default) W)
  else .q fun j => toFn _ (T.rowA c j + T.shifted (rowB c j) +
    T.body st (xs.getD 1 default) (T.chalβ xs j) (T.rowW W c.r))

/-- In the first and third round the challenge decodes; in the second, `z` passes its test. -/
def ok (st : St) (ms : List (Msg F (k + l) η nz ρ dq)) (xs : List X) : Bool :=
  let x := xs.getLastD default
  if xs.length = 1 then (T.decΓ x).isSome
  else if xs.length = 2 then T.front.zok st (getZ ms)
  else (T.decβ x).isSome

/-- `A_j(x)` from `Q_j(x)`, then `M_j(x)` from `C_j(x)`. -/
noncomputable def derive (st : St) (ms : List (Msg F (k + l) η nz ρ dq)) (xs : List X) (i : ℕ)
    (p : Fin m ⊕ Fin ρ × Fin nb → F) : Leaf F (Row m ρ nb) η :=
  let y := T.pt i
  fillLeaf (T.chalΓ xs) (getC ms) y (Sum.elim p fun j =>
    (ofFn _ (getQ ms j)).eval y - ∑ s, y ^ T.shift s * p (.inr (j, s))
      - T.bodyAt st (xs.getD 1 default) (T.chalβ xs j) y fun r => p (.inl r))

/-- `∑_Ω Q_j = t_j` for every `j`. -/
noncomputable def final (st : St) (ms : List (Msg F (k + l) η nz ρ dq)) (xs : List X) : Bool :=
  decide (∀ j, T.sumΩ (ofFn _ (getQ ms j))
    = T.formT st (xs.getD 1 default) (T.chalβ xs j) (getZ ms))

/-- Core and tail B as an oracle proof. -/
noncomputable def iop : Iop St (Fin m → Fin k → F) (Coins F m k l η ρ nb)
    (Msg F (k + l) η nz ρ dq) (Fin m ⊕ Fin ρ × Fin nb → F) (Leaf F (Row m ρ nb) η) X where
  logN := T.logN
  n := 3
  maxNonce := T.maxNonce
  leaf _ W c i := leafAt (T.rows W c) c.M (T.pt i)
  msg := T.msg
  ok := T.ok
  part v := fun i => v.1 (.inl i)
  derive := T.derive
  final := T.final
  grind := T.grind
  pos := T.pos

end TailB
end Sylvanite.Nizk
