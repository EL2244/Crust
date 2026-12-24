import Aggregate.Inner.Statement.Equations
import Aggregate.Inner.Statement.Rows
/-! # The inner proof's arithmetic table: from true rows to the four checks

Read modulo q_hf, the rows of the arithmetic table O3 are the steps of a straight-line program over F_hf (section 6 of
specs/aggregate-inner-proof.md). This module defines the value in F_hf of a row and of an EH entry, and the predicate
`Runs`: each row past the link rows has the sum of its cells as its value, plus 1 at the row `one`, the rows of the
block `ck` have zero `tau` limbs, and the CLEAR region holds the clear items and the words of Kw. The premise `Means`
on the three wirings, Kw and clear_at claims one direction only: where the program runs, the blocks WE and WK hold
e[j][h] and eq(xk, key), check 2 of section 5 holds, and checks 1, 3 and 4 hold once the link rows and the EH entries
have their intended values. The module fixes the column numbers of O2 and of the sent columns of O3 in group 1 of the
opening (section 9). It then states `StepStmt`, by which true rows give the four checks under `Means`, `Ok`, `Count`,
an equal bitmap and bounds on `n` and `hc`, and the prover's converse `Solves`. -/

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner

/-- The element of F_hf for half `π` whose coordinates are `v 0` to `v 8`. It is the sum of `v t` times X^t for t < 9,
where X is the root of X^9 - 2. -/
noncomputable def inF (π : Fin 2) (v : ℕ → ℕ) : F π :=
  ∑ t ∈ range 9, (v t : F π) * AdjoinRoot.root _ ^ t

namespace Rm
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K)

/-- The value in F_hf of row `ρ` of the arithmetic table O3 in half `π`, read from the table `b` of group 1. It is the
element whose nine coordinates are the row's `tau` limbs. This is V = tau + q_hf k reduced modulo q_hf. -/
noncomputable def value (b : Tab K) (π : Fin 2) (ρ : ℕ) : F π := inF π (M.tau b π ρ)

/-- Entry `x` of the region EH (region 2) of the arithmetic table O3 in half `π`, read from the table `b` of group 1 as an
element of F_hf. EH entries have the same form as TAU entries. -/
noncomputable def ehatValue (b : Tab K) (π : Fin 2) (x : ℕ) : F π := readF M.β π (M.c3 b π 2 x)

/-- The program runs in half `π` on the table `b` and the clear items `t`. Each row `ρ` below 2^`lr` from 64 * 28 on, past
the link rows, has as value the sum of its cells' vectors, plus 1 at the row `one`, and each row of the block `ck` has
all nine `tau` limbs zero. Each word `j` below 2^`lclear` of the CLEAR region equals `clearWord t π j`, which holds
the clear items and the words of `Kw`. -/
def Runs (t : Items K) (b : Tab K) (π : Fin 2) : Prop :=
  (∀ ρ < 2 ^ M.lr, 64 * 28 ≤ ρ →
    M.value b π ρ = inF π (M.ltVec b π ρ) + if ρ = M.one then 1 else 0) ∧
  (∀ ρ, In M.ck M.lck ρ → ∀ u < 9, M.tau b π ρ u = 0) ∧
  ∀ j < 2 ^ M.lclear, M.c3 b π 3 (j / 8) (j % 8) = M.clearWord t π j

/-- The wirings, `Kw` and `clear_at` are right for the inner proof `l` with `nq` queries. For all items `t`, tables `b`
and halves `π` on which the program `Runs`, it requires the following. Rows `M.we + (4 * j + h)` hold e[j][h], and
rows `M.wk + key` hold eq(xk, key). Link rows for m < 19 give check 1, the program gives check 2, the entries of EH
give check 3, and link rows 19 + v give check 4. -/
def Means (l : Decode.InnerStmt) (nq : ℕ) : Prop :=
  ∀ t b π, M.Runs t b π →
    let V := valsA M.β M.n π t
    let B := valsB M.β M.n nq π t
    (∀ j < 2 ^ M.n, ∀ h < 4, M.value b π (M.we + (4 * j + h)) = V.e M.n j h) ∧
    (∀ key < 2 ^ M.n, M.value b π (M.wk + key) = eqZ M.n B.y key) ∧
    (∀ T, (∀ m < 19, ∀ u < 64, M.value b π (u + 64 * m) = V.ls M.n T m u) →
      V.Check1 M.n M.s (onF π) (inv32 π) T) ∧
    B.Check2 V M.n nq ∧
    ((∀ key < 2 ^ M.n, M.ehatValue b π key = V.ehat M.n l key) → B.Check3 V M.n l) ∧
    ∀ f, (∀ v < 9, ∀ u < 64, M.value b π (u + 64 * (19 + v)) = B.lk M.n f u v) →
      B.Check4 M.n (AdjoinRoot.root _) f

/-- The column numbers of `O2` in group 1 of the opening: the integers from 0 up to, but not including, 14 * 2^(`n` + 4 -
`hc`). Each of the 14 long columns of `O2` is cut into 2^dd columns, with dd = `n` + 4 - `hc`. -/
def ids₂ : Finset ℕ := range (14 * 2 ^ (M.n + 4 - M.hc))

/-- The column numbers of the sent columns of `O3` in group 1 of the opening. They run from 2^(`kappa` - 1) upward, one
for each entry of `kept`, in the order of section 6 of specs/aggregate-inner-proof.md. -/
def ids₃ : Finset ℕ := Ico (2 ^ (M.kappa - 1)) (2 ^ (M.kappa - 1) + M.kept.length)

/-- The prover's side, which only completeness uses. Take items `t`, a table `a` and a table `c` that lies on the columns
`ids₂` of `O2` in group `g`, and suppose the four checks of section 5 of specs/aggregate-inner-proof.md hold on them.
Then some table `b` on the columns `ids₂ ∪ ids₃` of `O2` and `O3` has `c` as its part on `ids₂`, and its rows are true
(`M.Rows t a b`). -/
def Solves (l : Decode.InnerStmt) (nq : ℕ) (g : Group) : Prop :=
  ∀ t a c, On g M.ids₂ c → Checks M.β l M.n M.lr0 M.hc nq M.s t a c →
    ∃ b, On g (M.ids₂ ∪ M.ids₃) b ∧ only M.ids₂ b = c ∧ M.Rows t a b

end Rm

/-- True rows of the arithmetic table give every check of section 5 of specs/aggregate-inner-proof.md. Assume the layout
`M` is well formed (`M.Ok`), 6 ≤ `M.n` ≤ `M.hc` ≤ `M.n` + 4, its bitmap is that of `l`, `M.Count` holds, and the
tables satisfy `M.Means l nq`. Then, for any field `K`, items `t` and tables `a`, `b` with true rows `M.Rows t a b`,
the four checks hold on the part of `b` that lies on the columns of `O2`. -/
def StepStmt : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (M : Rm K) (l : Decode.InnerStmt) (nq : ℕ) (t : Items K)
    (a b : Tab K),
    M.Ok → 6 ≤ M.n → M.n ≤ M.hc → M.hc ≤ M.n + 4 → M.bm = l.bm → M.Count → M.Means l nq →
    M.Rows t a b → Checks M.β l M.n M.lr0 M.hc nq M.s t a (only M.ids₂ b)

end Aggregate.Iop.Inner
