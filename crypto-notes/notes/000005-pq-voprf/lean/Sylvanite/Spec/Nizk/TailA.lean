import Sylvanite.Spec.Nizk.Core
/-!
Tail A: a sumcheck over the rows in the extension field `K`, then one opened combination.
Rounds: `Γ → C`, `R → z`, `γ → s₁`, `r_j → s_{j+1}`, `r_μ → V`.
-/
open Polynomial
namespace Sylvanite.Nizk

section Cube
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Fixes the top variable of a table of `2h` entries to `r`. -/
def fold (h : ℕ) (r : K) (T : ℕ → V) : ℕ → V := fun i => T i + r • (T (i + h) - T i)

/-- Fixes the top variables of a table of `2^μ` entries, one for each element of the list. -/
def foldAll : ℕ → List K → (ℕ → V) → ℕ → V
  | μ + 1, r :: rs, T => foldAll μ rs (fold (2 ^ μ) r T)
  | _, _, T => T

/-- `eq(r, i)`; the first element of `rs` goes with the top bit of `i < 2^μ`. -/
def eqv (μ : ℕ) (rs : List K) (i : ℕ) : K :=
  ∏ j ∈ Finset.range μ, if i.testBit (μ - 1 - j) then rs.getD j 0 else 1 - rs.getD j 0

/-- The column of the unit vector placed at a reserved point of the cube. -/
def reserved (μ i : ℕ) : Option ℕ :=
  if i = 0 then some 0 else if i = 2 ^ μ - 1 then some 1 else
  (List.range' 1 (μ - 1)).findSome? fun j =>
    if i = 2 ^ (μ - j) then some (2 * j)
    else if i = 2 ^ μ - 1 - 2 ^ (μ - j) then some (2 * j + 1) else none

/-- The point of the cube that carries row `r`: the `r`-th point that is not reserved. -/
def slot (μ r : ℕ) : ℕ := ((List.range (2 ^ μ)).filter fun i => (reserved μ i).isNone).getD r 0

/-- One step of the verifier's chain. The message is `(s(0), coefficient of X²)` and
`s(0) + s(1) = c`; the result is `s(r)`. -/
def chainStep (c : K) (s : K × K) (r : K) : K := s.1 + r * ((c - 2 * s.1 - s.2) + r * s.2)

end Cube

/-- Parameters and challenge decoders of tail A. The degree bound is `d = k + l`. -/
structure TailA (F K St X : Type) [Field F] [Field K] [Algebra F K] (m k l η e nz : ℕ) where
  logN : ℕ
  μ : ℕ
  maxNonce : ℕ
  basis : Module.Basis (Fin e) F K
  /-- The evaluation point of each leaf. -/
  pt : ℕ → F
  front : Front F St X m k nz
  decΓ : X → Option (Fin η → (Fin m ⊕ Fin e) ⊕ Fin e → F)
  decγ : X → Option (Fin nz → K)
  decr : X → Option K
  grind : X → Bool
  pos : X → Option (List ℕ)

namespace TailA
variable {F K St X : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [DecidableEq K]
  [Inhabited X] {m k l η e nz : ℕ}

/-- Rows `W`, `U₁` (sent when opened) and `U₀` (derived). -/
abbrev Row (m e : ℕ) := (Fin m ⊕ Fin e) ⊕ Fin e

inductive Msg (F K : Type) (d η nz : ℕ)
  | c (C : Polys F η d)
  | z (z : Fin nz → F)
  | s (s : K × K)
  | v (V : Fin (d + 1) → K)

/-- The prover's uniform coins. The constant coefficient of `u₀` is overwritten. -/
structure Coins (F K : Type) (m k l η : ℕ) where
  ρ : Polys F m l
  u₁ : Fin (k + l + 1) → K
  u₀ : Fin (k + l + 1) → K
  M : Polys F η (k + l)

/-! Messages and challenges by round. Missing or ill-shaped entries read as zero. -/

def getC {d} (ms : List (Msg F K d η nz)) : Polys F η d :=
  match ms[0]? with | some (Msg.c C) => C | _ => 0
def getZ {d} (ms : List (Msg F K d η nz)) : Fin nz → F :=
  match ms[1]? with | some (Msg.z z) => z | _ => 0
/-- The message of sumcheck round `j + 1`. -/
def getS {d} (ms : List (Msg F K d η nz)) (j : ℕ) : K × K :=
  match ms[2 + j]? with | some (Msg.s s) => s | _ => 0
def getV {d} (μ : ℕ) (ms : List (Msg F K d η nz)) : Fin (d + 1) → K :=
  match ms[2 + μ]? with | some (Msg.v V) => V | _ => 0

variable (T : TailA F K St X m k l η e nz)

def chalΓ (xs : List X) : Fin η → Row m e → F := (T.decΓ (xs.getD 0 default)).getD 0
def chalγ (xs : List X) : Fin nz → K := (T.decγ (xs.getD 2 default)).getD 0
/-- The sumcheck challenges received so far. -/
def chalr (xs : List X) : List K := (xs.drop 3).map fun x => (T.decr x).getD 0

/-- `P_i = W_i + X^k ρ_i`. -/
noncomputable def rowW (W : Fin m → Fin k → F) (ρ : Polys F m l) (i : Fin m) : F[X] :=
  ofFn k (W i) + Polynomial.X ^ k * ofFn (l + 1) (ρ i)

noncomputable def U₁ (c : Coins F K m k l η) : K[X] := ofFn _ c.u₁
/-- `U₀[0] + U₁[1] = 0`. -/
noncomputable def U₀ (c : Coins F K m k l η) : K[X] :=
  ofFn _ (Function.update c.u₀ 0 (-(U₁ c).coeff 1))

/-- Plane `t` of a polynomial over `K` of degree at most `k + l`. -/
noncomputable def plane (U : K[X]) (t : Fin e) : F[X] :=
  ofFn (k + l + 1) fun j => T.basis.repr (U.coeff j) t

noncomputable def rows (W : Fin m → Fin k → F) (c : Coins F K m k l η) : Row m e → F[X]
  | .inl (.inl i) => rowW W c.ρ i
  | .inl (.inr t) => T.plane (U₁ c) t
  | .inr t => T.plane (U₀ c) t

/-- The batched linear form `a = γᵀ A`. -/
def formA (st : St) (x : X) (γ : Fin nz → K) (i : Fin m) (c : Fin k) : K :=
  ∑ r, γ r * algebraMap F K (T.front.A st x r i c)

/-- The batched target `t = ⟨γ, z - b⟩`. -/
def formT (st : St) (x : X) (γ : Fin nz → K) (z : Fin nz → F) : K :=
  ∑ r, γ r * algebraMap F K (z r - T.front.b st x r)

/-- The table of linear forms on the cube. -/
def tabA (μ : ℕ) (a : Fin m → Fin k → K) (i : ℕ) : Fin k → K :=
  match reserved μ i with
  | some c => fun c' => if c'.val = c then 1 else 0
  | none => ∑ r : Fin m, if slot μ r = i then a r else 0

/-- The table of rows on the cube. -/
noncomputable def tabW (μ : ℕ) (P : Fin m → F[X]) (u₀ u₁ : K[X]) (i : ℕ) : K[X] :=
  if i = 0 then u₀ else if i = 2 ^ μ - 1 then u₁
  else ∑ r : Fin m, if slot μ r = i then (P r).map (algebraMap F K) else 0

/-- Inner product with the `k` low coefficients. -/
def dot (a : Fin k → K) (p : K[X]) : K := ∑ c, a c * p.coeff c

/-- The sumcheck message after the challenges `rs`, for `rs.length < μ`. -/
noncomputable def roundMsg (μ : ℕ) (a : ℕ → Fin k → K) (w : ℕ → K[X]) (rs : List K) : K × K :=
  let h := 2 ^ (μ - rs.length - 1)
  let a' := foldAll μ rs a
  let w' := foldAll μ rs w
  (∑ i ∈ Finset.range h, dot (a' i) (w' i),
   ∑ i ∈ Finset.range h, dot (a' (i + h) - a' i) (w' (i + h) - w' i))

noncomputable def msg (st : St) (W : Fin m → Fin k → F) (c : Coins F K m k l η) (xs : List X) :
    Msg F K (k + l) η nz :=
  let w := tabW T.μ (rowW W c.ρ) (U₀ c) (U₁ c)
  if xs.length = 1 then .c (degMsg (T.chalΓ xs) (T.rows W c) c.M)
  else if xs.length = 2 then .z (T.front.proj st (xs.getD 1 default) W)
  else if xs.length < T.μ + 3 then
    .s (roundMsg T.μ (tabA T.μ (T.formA st (xs.getD 1 default) (T.chalγ xs))) w (T.chalr xs))
  else .v (toFn _ (foldAll T.μ (T.chalr xs) w 0))

/-- In the second round `z` passes its test. In the others the challenge decodes, and from the fourth round on,
where it is `r_j`, it is neither 0 nor 1. -/
def ok (st : St) (ms : List (Msg F K (k + l) η nz)) (xs : List X) : Bool :=
  let x := xs.getLastD default
  if xs.length = 1 then (T.decΓ x).isSome
  else if xs.length = 2 then T.front.zok st (getZ ms)
  else if xs.length = 3 then (T.decγ x).isSome
  else match T.decr x with
    | some r => decide (r ≠ 0 ∧ r ≠ 1)
    | none => false

/-- The element of `K` with the given coordinates. -/
noncomputable def comb (u : Fin e → F) : K := ∑ t, u t • T.basis t

/-- `U₀(x)` from `V(x)`, then `M_j(x)` from `C_j(x)`. -/
noncomputable def derive (_st : St) (ms : List (Msg F K (k + l) η nz)) (xs : List X) (i : ℕ)
    (p : Fin m ⊕ Fin e → F) : Leaf F (Row m e) η :=
  let x := T.pt i
  let eq := eqv T.μ (T.chalr xs)
  let u₀ : K := (eq 0)⁻¹ * ((ofFn _ (getV T.μ ms)).eval (algebraMap F K x)
    - ∑ r : Fin m, eq (slot T.μ r) * algebraMap F K (p (.inl r))
    - eq (2 ^ T.μ - 1) * T.comb fun t => p (.inr t))
  fillLeaf (T.chalΓ xs) (getC ms) x (Sum.elim p fun t => T.basis.repr u₀ t)

/-- The claim after the sumcheck rounds `1..j`. -/
def claim (t : K) (ms : List (Msg F K (k + l) η nz)) (rs : List K) : ℕ → K
  | 0 => t
  | j + 1 => chainStep (claim t ms rs j) (getS ms j) (rs.getD j 0)

/-- `⟨a(r), V_low⟩ = c_μ`. -/
noncomputable def final (st : St) (ms : List (Msg F K (k + l) η nz)) (xs : List X) : Bool :=
  let x := xs.getD 1 default
  let rs := T.chalr xs
  decide (dot (foldAll T.μ rs (tabA T.μ (T.formA st x (T.chalγ xs))) 0) (ofFn _ (getV T.μ ms))
    = claim (T.formT st x (T.chalγ xs) (getZ ms)) ms rs T.μ)

/-- Core and tail A as an oracle proof. -/
noncomputable def iop : Iop St (Fin m → Fin k → F) (Coins F K m k l η) (Msg F K (k + l) η nz)
    (Fin m ⊕ Fin e → F) (Leaf F (Row m e) η) X where
  logN := T.logN
  n := T.μ + 3
  maxNonce := T.maxNonce
  leaf _ W c i := leafAt (T.rows W c) c.M (T.pt i)
  msg := T.msg
  ok := T.ok
  part v := fun i => v.1 (.inl i)
  derive := T.derive
  final := T.final
  grind := T.grind
  pos := T.pos

end TailA
end Sylvanite.Nizk
