import Aggregate.Inner.Statement.Step
import Aggregate.Unregistered.Statement.Inner.Eqs
import Aggregate.Unregistered.Statement.Inner.Rows
/-! # From true rows to the four checks, for unregistered keys

This module says what the arithmetic table of an inner proof for unregistered keys must mean over the field of each
half. `Rm.Runs` reads the rows as a straight-line program, and `Rm.Means` requires that this program makes the four
checks of the ring check. `Rm.Means` is a condition on the wirings gamma, beta and alpha, on the pairs Kw and on the
offsets clear_at. `StepStmt` claims that true rows then give the four checks. See sections 5 and 6 of specs/aggregate-inner-proof.md, with the changes in
section 5 of specs/unregistered-keys.md. -/

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner.Any

namespace Rm
open Aggregate.Iop.Inner.Rm (In)
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K)

/-- The value of row `ρ` of the arithmetic table in half `π`, as an element of the field `F π`. It is the image of the
row's vector tau, since the integer value tau + q k equals tau modulo the half's prime q. -/
noncomputable def value (b : Tab K) (π : Fin 2) (ρ : ℕ) : F π := inF π (M.tau b π ρ)

/-- The program of the rows runs in half `π` on the table `b` and the clear items `t`. Each row `ρ` with 64 * 52 ≤ `ρ` <
2^`lr` has as its value the sum of its cells' vectors, read in `F π`, plus 1 at the row ONE, while the rows below 64 *
52 get no such equation. Each row of the block CK has its nine coordinates of tau equal to zero, and each word j <
2^`lclear` of the region CLEAR equals `M.clearWord t π j`. -/
def Runs (t : Items K) (b : Tab K) (π : Fin 2) : Prop :=
  (∀ ρ < 2 ^ M.lr, 64 * 52 ≤ ρ →
    M.value b π ρ = inF π (M.ltVec b π ρ) + if ρ = M.one then 1 else 0) ∧
  (∀ ρ, In M.ck M.lck ρ → ∀ u < 9, M.tau b π ρ u = 0) ∧
  ∀ j < 2 ^ M.lclear, M.c3 b π 3 (j / 8) (j % 8) = M.clearWord t π j

/-- The program of the rows makes the four checks of the ring check with `nq` queries, for all clear items `t`, tables `b`
and halves `π` on which it runs. Row `we` + 4 j + h has the value e[j][h] for j < 2^`n` and h < 4, row `wk` + key has
eq(xk, key) for key < 2^`n`, and row `wa` + x has ea[x] for x < 2^(`n` + 3). For any slot contents `T`, check 1 holds
on `T` if row u + 64 m has the value LS[m][u] of `T` for u < 64 and m < 19 other than 13, and row u + 64 (28 + 4 p)
has LA[p][u] of `T` for u < 256 and p < 6. Checks 2 and 3 hold with no further hypothesis. For any `f`, check 4 holds
on `f` if row u + 64 (19 + v) has the value LK[u][v] of `f` for u < 64 and v < 9. -/
def Means (nq : ℕ) : Prop :=
  ∀ t b π, M.Runs t b π →
    let V := valsA M.β M.n π t
    let B := valsB M.β M.n nq π t
    (∀ j < 2 ^ M.n, ∀ h < 4, M.value b π (M.we + (4 * j + h)) = V.e M.n j h) ∧
    (∀ key < 2 ^ M.n, M.value b π (M.wk + key) = eqZ M.n B.y key) ∧
    (∀ x < 2 ^ (M.n + 3), M.value b π (M.wa + x) = ea V M.n x) ∧
    (∀ T, (∀ m < 19, m ≠ 13 → ∀ u < 64, M.value b π (u + 64 * m) = V.ls M.n (sigOf T) m u) →
      (∀ p < 6, ∀ u < 256, M.value b π (u + 64 * (28 + 4 * p)) = la V M.n (onF π) T p u) →
      Check1 V M.n M.s (onF π) (inv32 π) T) ∧
    Check2 V B M.n nq ∧ Check3 V B M.n M.s ∧
    ∀ f, (∀ v < 9, ∀ u < 64, M.value b π (u + 64 * (19 + v)) = B.lk M.n f u v) →
      B.Check4 M.n (AdjoinRoot.root _) f

/-- This is the prover's side: where the four checks hold, the prover can fill the arithmetic table. Take clear items `t`,
a table `a`, and a table `c` of group `g` on the columns `M.ids₂` of O2, such that `Checks` holds. Then some table `b`
of group `g` on the columns `M.ids₂ ∪ M.ids₃` of O2 and O3 equals `c` when restricted to `M.ids₂` and satisfies
`M.Rows t a b`. -/
def Solves (nq : ℕ) (g : Group) : Prop :=
  ∀ t a c, On g M.ids₂ c → Checks M.β M.n M.lr0 M.hc nq M.s t a c →
    ∃ b, On g (M.ids₂ ∪ M.ids₃) b ∧ only M.ids₂ b = c ∧ M.Rows t a b

end Rm

/-- True rows give the four checks. The claim ranges over every field `K` of characteristic 2, every `M`, every count `nq`
of queries, all clear items `t` and all tables `a` and `b`. The hypotheses are `M.Ok`, `M.Means nq` and `M.Rows t a
b`. Then `Checks` holds for `t`, `a` and the restriction of `b` to the columns `M.ids₂` of O2. -/
def StepStmt : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (M : Rm K) (nq : ℕ) (t : Items K) (a b : Tab K),
    M.Ok → M.Means nq → M.Rows t a b → Checks M.β M.n M.lr0 M.hc nq M.s t a (only M.ids₂ b)

end Aggregate.Iop.Inner.Any
