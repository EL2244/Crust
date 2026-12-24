import Aggregate.Inner.Proof.Program.Cell
/-! # Pinned rows of the arithmetic table

This module checks the rows of the inner proof's arithmetic table, section 6 of specs/aggregate-inner-proof.md,
against ring expressions. Each row unfolds into an expression over named values, and a labelled row of lower rank than
the row under test stands for its label's expression. Any part that the unfolding cannot read stays a variable that
means the value itself, so the unfolding keeps the row's value on a table that meets its row equations. The kernel
compares normal forms modulo q q', which gives equality in the field `F π` of either half. -/
open Aggregate.Iop.Inner.FrontProof

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner.Tables

open Aggregate.Iop.Inner.Prog Aggregate.Iop.Inner.Step

/-- `X` is the type of commutative ring expressions that Lean's `grind` normalizes. Their variables are natural numbers. -/
abbrev X : Type := Lean.Grind.CommRing.Expr

section Den
variable {R : Type} [CommRing R] (g : ℕ → R)

/-- `den g e` evaluates the expression `e` in the commutative ring `R`. It reads variable `x` as `g x`. -/
def den : X → R
  | .num k => k
  | .natCast k => k
  | .intCast k => k
  | .var x => g x
  | .neg a => -den a
  | .add a b => den a + den b
  | .sub a b => den a - den b
  | .mul a b => den a * den b
  | .pow a k => den a ^ k

/-- `top e` is the largest variable index that occurs in `e`, or 0 if none occurs. -/
def top : X → ℕ
  | .var x => x
  | .neg a | .pow a _ => top a
  | .add a b | .sub a b | .mul a b => max (top a) (top b)
  | _ => 0

theorem denote_eq (B : ℕ) : ∀ e : X, top e ≤ B →
    e.denote (Lean.RArray.ofFn (fun i : Fin (B + 1) => g i) (Nat.succ_pos B)) = den g e
  | .num k, _ => Lean.Grind.CommRing.denoteInt_eq k
  | .natCast _, _ => rfl
  | .intCast _, _ => rfl
  | .var x, h => Lean.RArray.get_ofFn (fun i : Fin (B + 1) => g i) _
      (⟨x, Nat.lt_succ_of_le h⟩ : Fin (B + 1))
  | .neg a, h => congrArg (- ·) (denote_eq B a h)
  | .pow a k, h => congrArg (· ^ k) (denote_eq B a h)
  | .add a b, h => congrArg₂ (· + ·) (denote_eq B a ((le_max_left _ _).trans h))
      (denote_eq B b ((le_max_right _ _).trans h))
  | .sub a b, h => congrArg₂ (· - ·) (denote_eq B a ((le_max_left _ _).trans h))
      (denote_eq B b ((le_max_right _ _).trans h))
  | .mul a b, h => congrArg₂ (· * ·) (denote_eq B a ((le_max_left _ _).trans h))
      (denote_eq B b ((le_max_right _ _).trans h))

/-- `zeroMod N p` holds if every coefficient of the normal-form polynomial `p` is a multiple of `N`. This includes its
constant. -/
def zeroMod (N : ℕ) : Lean.Grind.CommRing.Poly → Bool
  | .num k => Nat.beq (k.natAbs % N) 0
  | .add k _ p => Nat.beq (k.natAbs % N) 0 && zeroMod N p

theorem cast_zero_of {N : ℕ} (hN : (N : R) = 0) {k : ℤ} (h : Nat.beq (k.natAbs % N) 0 = true) :
    (k : R) = 0 := by
  obtain ⟨c, rfl⟩ := Int.natCast_dvd.2 (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h))
  rw [Int.cast_mul, Int.cast_natCast, hN, zero_mul]

theorem denote_zero {N : ℕ} (hN : (N : R) = 0) (ctx : Lean.RArray R) :
    ∀ p : Lean.Grind.CommRing.Poly, zeroMod N p = true → p.denote ctx = 0
  | .num _, h => cast_zero_of hN h
  | .add k m p, h => by
    rw [zeroMod, Bool.and_eq_true] at h
    change k • m.denote ctx + p.denote ctx = 0
    rw [denote_zero hN ctx p h.2, zsmul_eq_mul, cast_zero_of hN h.1, zero_mul, add_zero]

/-- `flat e l` puts the summands of the nested additions in `e`, in order, in front of the list `l`. -/
def flat : X → List X → List X
  | .add a b, l => flat a (flat b l)
  | e, l => e :: l

/-- `pairUp` replaces each two adjacent elements of a list by their sum. An odd last element stays as it is. -/
def pairUp : List X → List X
  | a :: b :: l => .add a b :: pairUp l
  | l => l

/-- `balance k l` applies `pairUp` `k` times to `l` and then sums the result from the right, ending in 0. It gives the sum
of `l` as a balanced tree, which makes the normal form cheaper to compute. -/
def balance : ℕ → List X → X
  | 0, l => l.foldr .add (.num 0)
  | k + 1, l => balance k (pairUp l)

theorem den_flat : ∀ (e : X) (l : List X),
    ((flat e l).map (den g)).sum = den g e + (l.map (den g)).sum
  | .add a b, l => by rw [flat, den_flat a, den_flat b, den, add_assoc]
  | .num _, _ | .natCast _, _ | .intCast _, _ | .var _, _ | .neg _, _ | .sub _ _, _ | .mul _ _, _
  | .pow _ _, _ => List.sum_cons

theorem den_pairUp : ∀ l : List X, ((pairUp l).map (den g)).sum = (l.map (den g)).sum
  | a :: b :: l => by simp only [pairUp, List.map_cons, List.sum_cons, den, den_pairUp l, add_assoc]
  | [] | [_] => rfl

theorem den_balance : ∀ (k : ℕ) (l : List X), den g (balance k l) = (l.map (den g)).sum
  | 0, [] => Int.cast_zero
  | 0, a :: l => congrArg (den g a + ·) (den_balance 0 l)
  | k + 1, l => by rw [balance, den_balance k, den_pairUp]

/-- `bothPrimes` is the product P = q q' of the two primes 8,380,417 and 8,257,537. -/
def bothPrimes : ℕ := 8380417 * 8257537

/-- `same a b` flattens and balances `a` and `b`, normalizes their difference and tests that every coefficient is a
multiple of `bothPrimes`. If it holds, `a` and `b` have one value in every commutative ring where P is zero. -/
noncomputable def same (a b : X) : Bool :=
  zeroMod bothPrimes (Lean.Grind.CommRing.Expr.sub (balance 8 (flat a [])) (balance 8 (flat b []))).toPoly_k

theorem den_eq_of (hN : (bothPrimes : R) = 0) {a b : X} (h : same a b = true) :
    den g a = den g b := by
  have := denote_zero hN (Lean.RArray.ofFn (fun i : Fin (top (.sub (balance 8 (flat a []))
    (balance 8 (flat b []))) + 1) => g i) (Nat.succ_pos _)) _ h
  rw [Lean.Grind.CommRing.Expr.toPoly_k_eq_toPoly, Lean.Grind.CommRing.Expr.denote_toPoly,
    denote_eq g _ _ le_rfl, den, den_balance, den_balance, den_flat, den_flat] at this
  simpa [sub_eq_zero] using this

/-- `strict n k` is `k n`, but it matches on `n` first. The kernel then reduces `n` to a numeral once before it unfolds
`k`. The lemma `strict_eq` states the equality. -/
def strict {A : Type} (n : ℕ) (k : ℕ → A) : A :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem strict_eq {A : Type} (n : ℕ) (k : ℕ → A) : strict n k = k n := by cases n <;> rfl

/-- `v tag i j` is the variable with index `Nat.pair tag (Nat.pair i j)`. It names value `(i, j)` of kind `tag`, and the
index is computed before it is used. -/
def v (tag i j : ℕ) : X := strict (Nat.pair tag (Nat.pair i j)) .var

/-- `nat k` is the numeral `k`. The kernel computes `k` once, before it builds the numeral. -/
def nat (k : ℕ) : X := strict k fun k => .num k

/-- `two a b` is a numeral that is congruent to `a` modulo q and to `b` modulo q'. It puts one constant in both halves at
once. -/
def two (a b : ℕ) : X := nat (a * 27681204545195 + b * 41520398907735)

/-- `sumX f k` is the expression f 0 + ... + f (k - 1), built from 0 by additions on the right. -/
def sumX (f : ℕ → X) : ℕ → X
  | 0 => .num 0
  | k + 1 => .add (sumX f k) (f k)

/-- `prodX f k` is the expression f 0 ... f (k - 1), built from 1 by multiplications on the right. -/
def prodX (f : ℕ → X) : ℕ → X
  | 0 => .num 1
  | k + 1 => .mul (prodX f k) (f k)

/-- `sumL f l` is the expression that sums `f a` over the elements `a` of the list `l`. -/
def sumL {A : Type} (f : A → X) : List A → X
  | [] => .num 0
  | a :: l => .add (f a) (sumL f l)

@[simp] theorem den_nat (k : ℕ) : den g (nat k) = k := by
  rw [nat, strict_eq]; exact Int.cast_natCast k

@[simp] theorem den_sumX (f : ℕ → X) : ∀ k, den g (sumX f k) = ∑ i ∈ range k, den g (f i)
  | 0 => Int.cast_zero
  | k + 1 => by rw [sumX, den, den_sumX f k, sum_range_succ]

@[simp] theorem den_prodX (f : ℕ → X) : ∀ k, den g (prodX f k) = ∏ i ∈ range k, den g (f i)
  | 0 => Int.cast_one
  | k + 1 => by rw [prodX, den, den_prodX f k, prod_range_succ]

theorem den_sumL {A : Type} (f : A → X) : ∀ l, den g (sumL f l) = (l.map fun a => den g (f a)).sum
  | [] => Int.cast_zero
  | a :: l => by rw [sumL, den, den_sumL f l, List.map_cons, List.sum_cons]

end Den

/-- `val sem` is the valuation of variables that unpairs the index `x` into `(tag, i, j)` and returns `sem tag i j`. -/
def val {R : Type} (sem : ℕ → ℕ → ℕ → R) (x : ℕ) : R :=
  sem x.unpair.1 x.unpair.2.unpair.1 x.unpair.2.unpair.2

@[simp] theorem den_v {R : Type} [CommRing R] (sem : ℕ → ℕ → ℕ → R) (tag i j : ℕ) :
    den (val sem) (v tag i j) = sem tag i j := by simp [v, strict_eq, den, val]

theorem both_zero (π : Fin 2) : (bothPrimes : F π) = 0 := by
  have := cast_prime π
  rw [bothPrimes, Nat.cast_mul]
  fin_cases π
  · exact mul_eq_zero_of_left this _
  · exact mul_eq_zero_of_right _ this

theorem den_two {π : Fin 2} (g : ℕ → F π) (a b : ℕ) :
    den g (two a b) = ((if π = 0 then a else b : ℕ) : F π) := by
  haveI := charF π
  rw [two, den_nat, CharP.natCast_eq_natCast _ (prime π)]
  fin_cases π <;> simp only [prime, Nat.ModEq] <;> simp <;> omega

/-- The description of one cell of the arithmetic table. `prod a y d` takes the base at index `a` of `V1` for its first
power and the bases `B_v` of that row for powers 1 to 8, with exponents at the half-words `y`, `y + d`, ..., `y + 8
d`. `scal l` lists, for each power, a pair of an index of `V1` and a half-word of `O3`. -/
inductive Cell
  | prod (a y d : ℕ)
  | scal (l : List (ℕ × ℕ))

/-- This structure holds the decoded fixed tables of one size class: `n` is nu, `nq` is the count t of queries to the key
table, and the fields from `hc` to `nclear` are the parameters and block positions of section 1 of specs/aggregate-inner-proof.md, with `grind` for g0. The
field `kw0` is the word offset in CLEAR from which on the checker reads limbs
from `kw`, and `rankWE` is a rank for labels that this module does not read. The field `cells` gives the cells of each
row, `cell` describes each cell, `label` gives some rows a label (tag, i, j, rank), `place` gives the offset in CLEAR
of each clear item, and `kw` lists the words of Kw as (offset, word of half 0, word of half 1). -/
structure Tabs where
  (n nq hc KB grind lr le lc we wk ck mc lmc mult lm one wec wkc nclear kw0 rankWE : ℕ)
  cells : ℕ → List ℕ
  cell : ℕ → Cell
  label : ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  place : ℕ → ℕ
  kw : List (ℕ × ℕ × ℕ)

namespace Tabs
variable (T : Tabs)

/-- This is the entry of the wiring `beta` for power `j` of a cell: an index of V1, or `none` for an empty slot. For `prod
a y d`, power 0 is `a`, power `j` from 1 to 8 is a - mult + 2^lm (2^(lr - lm + 1) + j - 1), which is the index of B_j
of table row `a` when mult <= a < mult + 2^lm, and later powers are `none`. For `scal l`, it is the first component of
entry `j` of `l`, or `none` past the end of `l`. -/
def beta : Cell → ℕ → Option ℕ
  | .prod a _ _, j => if j = 0 then some a else if j < 9 then
      some (a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + j - 1)) else none
  | .scal l, j => l[j]?.map Prod.fst

/-- The entry of the wiring `alpha` for power `j` of a cell: a half-word of `O3`, or `none` for an empty slot. For `prod a
y d` it is `y + d j` when `j < 9`. For `scal l` it is the second component of entry `j` of `l`. -/
def alpha : Cell → ℕ → Option ℕ
  | .prod _ y d, j => if j < 9 then some (y + d * j) else none
  | .scal l, j => l[j]?.map Prod.snd

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

/-- The row machine of the arithmetic table that these tables define, for the basis `β`, the bitmap `bm` and the count
`s`. Entry `32 ρ + i` of `gamma` is cell `i` of row `ρ`, and entries `16 c + j` of `beta` and `alpha` come from cell
`c`. The offsets of the clear items are `place`, and each word of `kw` becomes an element of `K` in each half through
`wordOf β`. -/
noncomputable def rm (β : Module.Basis (Fin 64) (ZMod 2) K) (bm : Finset ℕ) (s : ℕ) : Rm K where
  β := β
  n := T.n
  lr0 := 7
  hc := T.hc
  kappa := 7
  KB := T.KB
  grind := T.grind
  lr := T.lr
  le := T.le
  lc := T.lc
  we := T.we
  wk := T.wk
  ck := T.ck
  lck := 2
  mc := T.mc
  lmc := T.lmc
  mult := T.mult
  lm := T.lm
  one := T.one
  wec := T.wec
  wkc := T.wkc
  nclear := T.nclear
  gamma i := (T.cells (i / 32))[i % 32]?
  beta i := T.beta (T.cell (i / 16)) (i % 16)
  alpha i := alpha (T.cell (i / 16)) (i % 16)
  nItems := nItems T.n T.nq
  len := itemLen T.n T.nq
  clearAt := T.place
  kw := T.kw.map fun x => (x.1, fun π => wordOf β (if π = 0 then x.2.1 else x.2.2))
  bm := bm
  s := s

/-- `kwNat π j l` is the word of half `π` of the first entry of `l` at offset `j`, or 0 if no entry has that offset. Each
entry of `l` is an offset with its words for half 0 and half 1, as in Kw. -/
def kwNat (π : ℕ) (j : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | x :: l => if x.1 = j then (if π = 0 then x.2.1 else x.2.2) else kwNat π j l

/-- `limbX h` is the expression of the limb of half-word `h` of CLEAR. If word `h / 2` lies at or after `kw0`, among the
Kw words, it is the constant that holds the low 23 bits of that half-word in each half. Otherwise it is the variable
of tag 7. -/
def limbX (h : ℕ) : X := strict h fun h =>
  if T.kw0 ≤ h / 2 then two (kwNat 0 (h / 2) T.kw % 2 ^ 64 / 2 ^ (32 * (h % 2)) % 2 ^ 23)
    (kwNat 1 (h / 2) T.kw % 2 ^ 64 / 2 ^ (32 * (h % 2)) % 2 ^ 23)
  else v 7 h 0

/-- `expo y` is the expression of the limb at half-word address `y` of the table. Inside the CLEAR region, which starts at
half-word 48 2^le, it is `limbX` of the offset. Elsewhere it is the variable of tag 3. -/
def expo (y : ℕ) : X := strict y fun y =>
  if 48 * 2 ^ T.le ≤ y ∧ y < 48 * 2 ^ T.le + 2 * T.nclear then T.limbX (y - 48 * 2 ^ T.le)
  else v 3 y 0

/-- `src ref y d` is the expression of the element of F_hf whose nine limbs are the half-words `y`, `y + d`, ..., `y + 8
d`. With `d = 1` and `y` a multiple of 16, a TAU entry gives the row `ref (y / 16)`, and an EH entry gives the
variable of tag 5. Inside CLEAR it is the sum of `limbX` times powers of the variable of tag 4 (the root of X^9 - 2)
if the first limb lies among the Kw words, and otherwise it is the variable of tag 6; every other case is the variable
of tag 2. -/
def src (ref : ℕ → X) (y d : ℕ) : X := strict y fun y => strict d fun d =>
  if d = 1 ∧ y % 16 = 0 ∧ y < 16 * 2 ^ T.le then ref (y / 16)
  else if d = 1 ∧ y % 16 = 0 ∧ 32 * 2 ^ T.le ≤ y ∧ y < 48 * 2 ^ T.le then v 5 (y / 16 - 2 * 2 ^ T.le) 0
  else if 48 * 2 ^ T.le ≤ y ∧ y + d * 8 < 48 * 2 ^ T.le + 2 * T.nclear then
    (if T.kw0 ≤ (y - 48 * 2 ^ T.le) / 2 then
      sumX (fun u => .mul (T.limbX (y - 48 * 2 ^ T.le + d * u)) (.pow (v 4 0 0) u)) 9
    else v 6 (y - 48 * 2 ^ T.le) d)
  else v 2 y d

/-- `cellX ref c` is the expression of the vector of cell `c`. A product cell `(a, y, d)` whose row `a` lies in the block
`MULT` gives `ref a` times `src ref y d`. A scalar cell of at most 16 terms, each with a base row below 2^lr, gives
the sum of `expo` of each half-word times `ref` of its base. Any other cell stays the variable of tag 1. -/
def cellX (ref : ℕ → X) (c : ℕ) : X := strict c fun c =>
  match T.cell c with
  | .prod a y d => strict a fun a => if T.mult ≤ a ∧ a < T.mult + 2 ^ T.lm then .mul (ref a) (T.src ref y d)
      else v 1 c 0
  | .scal l => if l.length ≤ 16 ∧ l.all (fun x => x.1 < 2 ^ T.lr) then
      sumL (fun x => .mul (T.expo x.2) (ref x.1)) l else v 1 c 0

/-- `rowX ref ρ` is the sum of `cellX ref` over the cells of row `ρ` if it has at most 32 of them. Otherwise it is the
variable of tag 0 for that row. -/
def rowX (ref : ℕ → X) (ρ : ℕ) : X :=
  if (T.cells ρ).length ≤ 32 then sumL (T.cellX ref) (T.cells ρ) else v 0 ρ 0

/-- `refX lab repl r fuel ρ` is the expression that stands for the value of row `ρ`, seen from a row of rank `r`. Row
`ONE` gives 1, and rows below 1792 or from 2^lr on, or any row once `fuel` runs out, stay the variable of tag 0. A
labelled row gives `repl` of its label if the label's rank is below `r`, and otherwise the variable; an unlabelled row
is unfolded by `rowX` with one less `fuel`. -/
def refX (lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)) (repl : ℕ → ℕ → ℕ → X) (r : ℕ) : ℕ → ℕ → X
  | 0, ρ => v 0 ρ 0
  | fuel + 1, ρ => strict ρ fun ρ =>
    if ρ = T.one then .num 1 else if ρ < 1792 ∨ 2 ^ T.lr ≤ ρ then v 0 ρ 0
    else match lab ρ with
      | some L => if L.2.2.2 < r then repl L.1 L.2.1 L.2.2.1 else v 0 ρ 0
      | none => T.rowX (refX lab repl r fuel) ρ

variable {T} {β : Module.Basis (Fin 64) (ZMod 2) K} {bm : Finset ℕ} {s : ℕ} {t : Items K}
  {b : Tab K} {π : Fin 2}

/-- `half M t π h` is the limb of half-word `h` of CLEAR in `F π`, as the clear items `t` and the Kw words give it. -/
noncomputable def half (M : Rm K) (t : Items K) (π : Fin 2) (h : ℕ) : F π :=
  (limb M.β (M.clearWord t π (h / 2)) (h % 2) : F π)

/-- `Basic` says that `sem` gives the eight tags their meaning in the table `b`, half `π`. Tag 0 is the value of a row,
tag 1 the vector of a cell, tag 2 the element read from nine limbs of the table, and tag 3 one limb. Tag 4 is the root
of X^9 - 2, tag 5 an EH value, tag 6 the element read from nine limbs of CLEAR as the items give them, and tag 7 one
such limb. -/
structure Basic (M : Rm K) (t : Items K) (b : Tab K) (π : Fin 2) (sem : ℕ → ℕ → ℕ → F π) :
    Prop where
  row : ∀ ρ, sem 0 ρ 0 = M.value b π ρ
  cell : ∀ c, sem 1 c 0 = inF π (M.cellVec b π c)
  src : ∀ y d, sem 2 y d = ∑ u ∈ range 9, (M.limbAt b π (y + d * u) : F π) * AdjoinRoot.root _ ^ u
  expo : ∀ y, sem 3 y 0 = M.limbAt b π y
  theta : sem 4 0 0 = AdjoinRoot.root _
  ehat : ∀ x, sem 5 x 0 = M.ehatValue b π x
  words : ∀ h d, sem 6 h d = ∑ u ∈ range 9, half M t π (h + d * u) * AdjoinRoot.root _ ^ u
  limb : ∀ h, sem 7 h 0 = half M t π h

/-- `Cleared` says that the CLEAR region of the table `b` in half `π` holds the clear items and the Kw words. Each word
`j` below 2^lclear equals the word that the items `t` give it. -/
def Cleared (M : Rm K) (t : Items K) (b : Tab K) (π : Fin 2) : Prop :=
  ∀ j < 2 ^ M.lclear, M.c3 b π 3 (j / 8) (j % 8) = M.clearWord t π j

/-- `Steps` is the run of the row machine without the test on the rows of `CK`. Each row from 1792 up to 2^lr has the
value of the sum of its cells, plus 1 at row `ONE`. CLEAR holds the items, as `Cleared` says. -/
def Steps (M : Rm K) (t : Items K) (b : Tab K) (π : Fin 2) : Prop :=
  (∀ ρ < 2 ^ M.lr, 64 * 28 ≤ ρ →
    M.value b π ρ = inF π (M.ltVec b π ρ) + if ρ = M.one then 1 else 0) ∧ Cleared M t b π

theorem wordOf_zero : wordOf β 0 = 0 := by simp [wordOf]

theorem kw_sum (j : ℕ) : ∀ l : List (ℕ × ℕ × ℕ), (l.map Prod.fst).Nodup →
    ((l.map fun x => (x.1, fun π : Fin 2 => wordOf β (if π = 0 then x.2.1 else x.2.2))).map
      fun x => if x.1 = j then x.2 π else 0).sum = wordOf β (kwNat π j l)
  | [], _ => wordOf_zero.symm
  | x :: l, h => by
    have h' := List.nodup_cons.1 h
    simp only [List.map_cons, List.sum_cons, kwNat]
    by_cases c : x.1 = j
    · rw [if_pos c, if_pos c, List.sum_eq_zero, add_zero]
      · simp
      · intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hy
        exact if_neg fun e => h'.1 (List.mem_map.2 ⟨z, hz, e.trans c.symm⟩)
    · rw [if_neg c, if_neg c, zero_add, kw_sum j l h'.2]

variable {sem : ℕ → ℕ → ℕ → F π}

theorem den_limbX (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (B : Basic (T.rm β bm s) t b π sem) (h : ℕ) :
    den (val sem) (T.limbX h) = half (T.rm β bm s) t π h := by
  rw [limbX, strict_eq]
  split_ifs with c
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 hk
    have hn : (T.kw.map Prod.fst).Nodup := by
      have := hM.places.2.1
      simpa [rm, List.map_map, Function.comp_def] using this
    rw [den_two, half, Rm.clearWord, sum_eq_zero fun i hi => if_neg fun p => by
      have := (hM.places.1 i (mem_range.1 hi)).2.2 _ (List.mem_map_of_mem hx)
      simp only at this
      omega, zero_add]
    rw [show (T.rm β bm s).kw = T.kw.map _ from rfl, kw_sum _ _ hn, limb,
      show (T.rm β bm s).β = β from rfl, wordNat_wordOf]
    fin_cases π <;> rfl
  · rw [den_v, B.limb]

theorem limbAt_clear (hM : (T.rm β bm s).Ok) (hr : Cleared (T.rm β bm s) t b π) {h : ℕ}
    (hh : h < 2 * T.nclear) :
    ((T.rm β bm s).limbAt b π (48 * 2 ^ T.le + h) : F π) = half (T.rm β bm s) t π h := by
  have h1 : T.nclear ≤ 2 ^ (T.rm β bm s).lclear :=
    (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  have h2 : 2 ^ (T.rm β bm s).lclear ≤ 2 ^ T.le * 8 := by
    rw [show 8 = 2 ^ 3 from rfl, ← pow_add]
    exact Nat.pow_le_pow_right two_pos hM.sizes.2.2.2.2.2.2.2.1
  have := limbAt_hw (T.rm β bm s) b π (g := 3) (e := h / 2 / 8) (w := h / 2 % 8) (h := h % 2)
    (show _ < 2 ^ T.le by omega) (by omega) (by omega)
  rw [hr _ (by omega), show hw (T.rm β bm s).le 3 (h / 2 / 8) (h / 2 % 8) (h % 2) =
    48 * 2 ^ T.le + h by change hw T.le _ _ _ _ = _; unfold hw; omega] at this
  rw [this, half]

theorem den_expo (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Cleared (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem) (y : ℕ) :
    den (val sem) (T.expo y) = (T.rm β bm s).limbAt b π y := by
  rw [expo, strict_eq]
  split_ifs with c
  · rw [den_limbX hM hk B, ← limbAt_clear hM hr (by omega), Nat.add_sub_cancel' c.1]
  · rw [den_v, B.expo]

theorem lanes {g e : ℕ} (he : e < 2 ^ T.le) : ∑ u ∈ range 9,
    ((T.rm β bm s).limbAt b π (16 * (2 ^ T.le * g + e) + 1 * u) : F π) * AdjoinRoot.root _ ^ u =
      readF β π ((T.rm β bm s).c3 b π g e) := by
  refine sum_congr rfl fun u hu => ?_
  have := mem_range.1 hu
  have h := limbAt_hw (T.rm β bm s) b π (g := g) (w := u / 2) (h := u % 2) he (by omega) (by omega)
  rw [show hw (T.rm β bm s).le g e (u / 2) (u % 2) = 16 * (2 ^ T.le * g + e) + 1 * u by
    change hw T.le _ _ _ _ = _; unfold hw; omega] at h
  rw [h]
  rfl

theorem den_src (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Cleared (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem) {ref : ℕ → X}
    (href : ∀ ρ, den (val sem) (ref ρ) = (T.rm β bm s).value b π ρ) (y d : ℕ) :
    den (val sem) (T.src ref y d) = ∑ u ∈ range 9,
      ((T.rm β bm s).limbAt b π (y + d * u) : F π) * AdjoinRoot.root _ ^ u := by
  rw [src, strict_eq, strict_eq]
  split_ifs with c1 c2 c3 c4
  · have := lanes (β := β) (bm := bm) (s := s) (b := b) (π := π) (g := 0)
      (show y / 16 < 2 ^ T.le by omega)
    rw [show 16 * (2 ^ T.le * 0 + y / 16) = y by omega] at this
    rw [href, c1.1, this]
    rfl
  · have := lanes (β := β) (bm := bm) (s := s) (b := b) (π := π) (g := 2)
      (show y / 16 - 2 * 2 ^ T.le < 2 ^ T.le by omega)
    rw [show 16 * (2 ^ T.le * 2 + (y / 16 - 2 * 2 ^ T.le)) = y by omega] at this
    rw [den_v, B.ehat, c2.1, this]
    rfl
  · rw [den_sumX]
    refine sum_congr rfl fun u hu => ?_
    have := Nat.mul_le_mul_left d (show u ≤ 8 by have := mem_range.1 hu; omega)
    rw [den, den, den_v, B.theta, den_limbX hM hk B, ← limbAt_clear hM hr (by omega),
      ← add_assoc, Nat.add_sub_cancel' c3.1]
  · rw [den_v, B.words]
    refine sum_congr rfl fun u hu => ?_
    have := Nat.mul_le_mul_left d (show u ≤ 8 by have := mem_range.1 hu; omega)
    rw [← limbAt_clear hM hr (by omega), ← add_assoc, Nat.add_sub_cancel' c3.1]
  · rw [den_v, B.src]

theorem base_at (hM : (T.rm β bm s).Ok) {a u : ℕ} (h1 : T.mult ≤ a) (h2 : a < T.mult + 2 ^ T.lm)
    (h0 : u ≠ 0) (hu : u < 9) : inF π ((T.rm β bm s).baseVec b π
      (a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + u - 1))) =
      AdjoinRoot.root _ ^ u * (T.rm β bm s).value b π a := by
  have hp : 0 < 2 ^ T.lm := by positivity
  have hq : 0 < 2 ^ (T.lr - T.lm) := by positivity
  have hb : T.mult + 2 ^ T.lm ≤ 2 ^ T.lr := hM.blocks.2.2.2.2.1.2
  have hl : T.lm ≤ T.lr := (Nat.pow_le_pow_iff_right one_lt_two).1 (by omega)
  have e : 2 ^ T.lm * 2 ^ (T.lr - T.lm + 1) = 2 ^ (T.lr + 1) := by
    rw [← pow_add]; congr 1; omega
  have hge := Nat.mul_le_mul_left (2 ^ T.lm)
    (show 2 ^ (T.lr - T.lm + 1) ≤ 2 ^ (T.lr - T.lm + 1) + u - 1 by omega)
  rw [e] at hge
  have hs : 2 ^ (T.lr + 1) = 2 ^ T.lr * 2 := pow_succ _ _
  have hlt : a - T.mult < 2 ^ T.lm := by omega
  have d : (a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + u - 1)) / 2 ^ T.lm + 1 -
      2 ^ (T.lr - T.lm + 1) = u := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt]; omega
  have r : T.mult + (a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + u - 1)) % 2 ^ T.lm = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]; omega
  unfold Rm.baseVec Rm.hb
  simp only [rm, d, r, if_pos hu,
    if_neg (show ¬ a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + u - 1) < 2 ^ T.lr by omega),
    if_neg (show ¬ a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + u - 1) < 2 ^ (T.lr + 1) by omega)]
  exact inF_shift π _ hu

theorem sum_get {A : Type} (f : A → ℕ) : ∀ (l : List A) (k : ℕ), l.length ≤ k →
    ∑ j ∈ range k, (l[j]?.map f).getD 0 = (l.map f).sum
  | [], _, _ => by simp
  | a :: l, k + 1, h => by
    rw [sum_range_succ', List.map_cons, List.sum_cons, add_comm, ← sum_get f l k (by simpa using h)]
    rfl

theorem inF_map {A : Type} (f : A → ℕ → ℕ) : ∀ l : List A,
    inF π (fun u => (l.map fun a => f a u).sum) = (l.map fun a => inF π (f a)).sum
  | [] => inF_zero π
  | a :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [inF_add, inF_map f l]

theorem den_cellX (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Cleared (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem) {ref : ℕ → X}
    (href : ∀ ρ, den (val sem) (ref ρ) = (T.rm β bm s).value b π ρ) (c : ℕ) :
    den (val sem) (T.cellX ref c) = inF π ((T.rm β bm s).cellVec b π c) := by
  have hs : ∀ j ∈ range 16, (T.rm β bm s).beta (16 * c + j) = T.beta (T.cell c) j ∧
      (T.rm β bm s).alpha (16 * c + j) = alpha (T.cell c) j := by
    intro j hj
    have := mem_range.1 hj
    simp only [rm, show (16 * c + j) / 16 = c by omega, show (16 * c + j) % 16 = j by omega,
      and_self]
  rw [cellX, strict_eq]
  split
  · rename_i a y d hc
    rw [strict_eq]
    split_ifs with p
    · have hb : T.mult + 2 ^ T.lm ≤ 2 ^ T.lr := hM.blocks.2.2.2.2.1.2
      have : (T.rm β bm s).cellVec b π c = fun u => ∑ j ∈ range 9,
          (T.rm β bm s).limbAt b π (y + d * j) * (T.rm β bm s).baseVec b π (if j = 0 then a else
            a - T.mult + 2 ^ T.lm * (2 ^ (T.lr - T.lm + 1) + j - 1)) u := by
        funext u
        unfold Rm.cellVec
        rw [sum_congr rfl fun j hj => by rw [(hs j hj).1, (hs j hj).2, hc]]
        simp [sum_range_succ, beta, alpha]
      rw [this, inF_sum, den, href, den_src hM hk hr B href, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [inF_mul]
      split_ifs with h0
      · rw [base_row _ b π (show a < 2 ^ T.lr by omega), h0]; ring
      · rw [base_at hM p.1 p.2 h0 (mem_range.1 hj)]; ring
    · rw [den_v, B.cell]
  · rename_i l hc
    split_ifs with p
    · have : (T.rm β bm s).cellVec b π c = fun u => (l.map fun x =>
          (T.rm β bm s).limbAt b π x.2 * (T.rm β bm s).baseVec b π x.1 u).sum := by
        funext u
        unfold Rm.cellVec
        rw [← sum_get _ l 16 p.1]
        refine sum_congr rfl fun j hj => ?_
        rw [(hs j hj).1, (hs j hj).2, hc, beta, alpha]
        cases l[j]? <;> rfl
      rw [this, inF_map, den_sumL]
      refine congrArg _ (List.map_congr_left fun x hx => ?_)
      rw [den, den_expo hM hk hr B, href, inF_mul,
        base_row _ b π (of_decide_eq_true (List.all_eq_true.1 p.2 x hx))]
    · rw [den_v, B.cell]

theorem den_lt (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Cleared (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem) {ref : ℕ → X}
    (href : ∀ ρ, den (val sem) (ref ρ) = (T.rm β bm s).value b π ρ) {ρ : ℕ}
    (p : (T.cells ρ).length ≤ 32) :
    den (val sem) (T.rowX ref ρ) = inF π ((T.rm β bm s).ltVec b π ρ) := by
  have : (T.rm β bm s).ltVec b π ρ = fun u =>
      ((T.cells ρ).map fun c => (T.rm β bm s).cellVec b π c u).sum := by
    funext u
    unfold Rm.ltVec
    rw [← sum_get _ _ 32 p]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [show (T.rm β bm s).gamma (32 * ρ + i) = (T.cells ρ)[i]? by
      simp only [rm, show (32 * ρ + i) / 32 = ρ by omega, show (32 * ρ + i) % 32 = i by omega]]
    cases (T.cells ρ)[i]? <;> rfl
  rw [rowX, if_pos p, this, inF_map, den_sumL]
  exact congrArg _ (List.map_congr_left fun c _ => den_cellX hM hk hr B href c)

theorem den_rowX (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Steps (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem) {ref : ℕ → X}
    (href : ∀ ρ, den (val sem) (ref ρ) = (T.rm β bm s).value b π ρ) {ρ : ℕ} (h1 : ρ ≠ T.one)
    (h2 : 1792 ≤ ρ) (h3 : ρ < 2 ^ T.lr) :
    den (val sem) (T.rowX ref ρ) = (T.rm β bm s).value b π ρ := by
  by_cases p : (T.cells ρ).length ≤ 32
  · rw [den_lt hM hk hr.2 B href p, hr.1 ρ h3 h2, if_neg (show ρ ≠ (T.rm β bm s).one from h1),
      add_zero]
  · rw [rowX, if_neg p, den_v, B.row]

theorem den_refX (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Steps (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem)
    {lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)} {repl : ℕ → ℕ → ℕ → X} {r : ℕ}
    (ih : ∀ ρ L, ρ ≠ T.one → 1792 ≤ ρ → ρ < 2 ^ T.lr → lab ρ = some L → L.2.2.2 < r →
      den (val sem) (repl L.1 L.2.1 L.2.2.1) = (T.rm β bm s).value b π ρ) :
    ∀ fuel ρ, den (val sem) (T.refX lab repl r fuel ρ) = (T.rm β bm s).value b π ρ
  | 0, ρ => by rw [refX, den_v, B.row]
  | fuel + 1, ρ => by
    rw [refX, strict_eq]
    split_ifs with c1 c2
    · have h := hr.1 _ hM.blocks.2.2.2.2.2 hM.bare.1
      rw [lt_none b π (hM.bare.2 _ (Or.inr rfl)), inF_zero, zero_add, if_pos rfl] at h
      rw [c1, den, Int.cast_one]
      exact h.symm
    · rw [den_v, B.row]
    · split
      · rename_i L hL
        split_ifs with c3
        · exact ih ρ L c1 (by omega) (by omega) hL c3
        · rw [den_v, B.row]
      · exact den_rowX hM hk hr B (den_refX hM hk hr B ih fuel) c1 (by omega) (by omega)

/-- `rowOk` is the test of row `ρ`, and a row with no label passes. A labelled row passes if `valid` accepts its label and
`same` finds that the row's unfolding, at its label's rank with fuel 128, and the label's definition `defn` have one
normal form. -/
noncomputable def rowOk (T : Tabs) (lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)) (repl defn : ℕ → ℕ → ℕ → X)
    (valid : ℕ → ℕ → ℕ → Bool) (ρ : ℕ) : Bool :=
  match lab ρ with
  | none => true
  | some L => valid L.1 L.2.1 L.2.2.1 &&
    same (T.rowX (T.refX lab repl L.2.2.2 128) ρ) (defn L.1 L.2.1 L.2.2.1)

/-- `RowGood` says that if row `ρ` has a label, then `valid` accepts the label. It also says that the row's unfolding and
the label's definition have one value under every valuation into `F π`. -/
def RowGood (T : Tabs) (π : Fin 2) (lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)) (repl defn : ℕ → ℕ → ℕ → X)
    (valid : ℕ → ℕ → ℕ → Bool) (ρ : ℕ) : Prop :=
  ∀ L, lab ρ = some L → valid L.1 L.2.1 L.2.2.1 = true ∧ ∀ g : ℕ → F π,
    den g (T.rowX (T.refX lab repl L.2.2.2 128) ρ) = den g (defn L.1 L.2.1 L.2.2.1)

theorem good_of {lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)} {repl defn : ℕ → ℕ → ℕ → X}
    {valid : ℕ → ℕ → ℕ → Bool} {ρ : ℕ} (h : T.rowOk lab repl defn valid ρ = true) :
    T.RowGood π lab repl defn valid ρ := by
  intro L hL
  rw [rowOk, hL, Bool.and_eq_true] at h
  exact ⟨h.1, fun g => den_eq_of g (both_zero π) h.2⟩

theorem labelled (hM : (T.rm β bm s).Ok) (hk : T.kw0 ∈ T.kw.map Prod.fst)
    (hr : Steps (T.rm β bm s) t b π) (B : Basic (T.rm β bm s) t b π sem)
    {lab : ℕ → Option (ℕ × ℕ × ℕ × ℕ)} {repl defn : ℕ → ℕ → ℕ → X} {valid : ℕ → ℕ → ℕ → Bool}
    (hd : ∀ tag i j, valid tag i j = true →
      den (val sem) (defn tag i j) = den (val sem) (repl tag i j))
    (hc : ∀ ρ < 2 ^ T.lr, T.RowGood π lab repl defn valid ρ) (r : ℕ) :
    ∀ ρ L, ρ ≠ T.one → 1792 ≤ ρ → ρ < 2 ^ T.lr → lab ρ = some L → L.2.2.2 < r →
      den (val sem) (repl L.1 L.2.1 L.2.2.1) = (T.rm β bm s).value b π ρ := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro ρ L h1 h2 h3 hL hlt
    have h := hc ρ h3 L hL
    rw [← hd _ _ _ h.1, ← h.2]
    exact den_rowX hM hk hr B (den_refX hM hk hr B (ih _ hlt) 128) h1 h2 h3

end Tabs

end Aggregate.Iop.Inner.Tables
