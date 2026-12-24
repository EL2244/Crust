import Aggregate.Inner.Statement.Opening
/-! # The inner proof's opening: tables and words over the challenge field

This module defines helper objects for the opening of the inner proof (section 9 of specs/aggregate-inner-proof.md).
A table over `E` is a function on flat indices, and with n row variables entry k of column j lies at k + 2^n j. It
defines the value of a table under a weight, the fold of a table or a word by one challenge, the list of tables that
agree with a word, and the true values of claims on a group's bits. -/

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner.Open

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E]

/-- The value of a table `T` of 2^n entries under the weight `w`. It is the sum over u < 2^n of `w` at the bits of u times
`T u`. -/
def val (n : ℕ) (w : (ℕ → E) → E) (T : ℕ → E) : E := ∑ u ∈ range (2 ^ n), w (bitsOf u) * T u

/-- Binds the top variable of a table `T` of 2^(k+1) entries to `y`. Entry u < 2^k becomes (1 + y) T u + y T (u + 2^k),
and every later entry is zero. -/
def foldT (k : ℕ) (y : E) (T : ℕ → E) : ℕ → E :=
  fun u => if u < 2 ^ k then (1 + y) * T u + y * T (u + 2 ^ k) else 0

/-- Binds the top bit of the column index of a word `F` of 2^(m+1) columns to `y`. Row x, column j becomes (1 + y) F x j +
y F x (j + 2^m). -/
def foldW (m : ℕ) (y : E) (F : ℕ → ℕ → E) : ℕ → ℕ → E :=
  fun x j => (1 + y) * F x j + y * F x (j + 2 ^ m)

/-- States that the table `T` lies in the list of the word `F` of 2^m columns under the code `c`, at the row points `ω`.
The table is zero from entry 2^(c.n + m) on. At least `c.agree` rows x agree with `F` in every column j < 2^m, where
column j of `T` holds the entries k + 2^c.n j and is encoded at `ω x`. -/
def InL (ω : ℕ → E) (c : Code) (m : ℕ) (F : ℕ → ℕ → E) (T : ℕ → E) : Prop :=
  (∀ u, 2 ^ (c.n + m) ≤ u → T u = 0) ∧ c.agree ≤
    Set.ncard {x : Fin c.N | ∀ j < 2 ^ m, enc c.n (fun k => T (k + 2 ^ c.n * j)) (ω x) = F x j}

/-- States that no table in the list of the word `F` under the code `c` meets the claim `h`. Every table `T` with `InL`
has a value under the weight `w`, over c.n + m variables, other than `h`. -/
def Dead (ω : ℕ → E) (c : Code) (m : ℕ) (F : ℕ → ℕ → E) (h : E) (w : (ℕ → E) → E) : Prop :=
  ∀ T, InL ω c m F T → val (c.n + m) w T ≠ h

/-- `pts E cm` maps the row index x to the point `cm x` of the code, carried from `K` into `E` by `algebraMap`. These are
the evaluation points of the rows of an oracle. -/
def pts (E : Type) [Field E] [Algebra K E] (cm : ℕ → K) : ℕ → E := fun x => algebraMap K E (cm x)

/-- A group's table `a` as one flat table over `E`. Entry u < 2^(lm + kappa) is word u mod 2^lm of column u / 2^lm, mapped
into `E`, and every later entry is zero. -/
def flat (E : Type) [Field E] [Algebra K E] (lm kappa : ℕ) (a : Tab K) : ℕ → E :=
  fun u => if u < 2 ^ (lm + kappa) then algebraMap K E (a (u / 2 ^ lm) (u % 2 ^ lm)) else 0

/-- `wordE E ids f` is a group's word read over `E`: entry (x, j) is `f x j` carried into `E` if column `j` lies in `ids`,
and zero otherwise. So columns that are not listed count as zero. -/
noncomputable def wordE (E : Type) [Field E] [Algebra K E] (ids : Finset ℕ) (f : Tab K) :
    ℕ → ℕ → E :=
  fun x j => if j ∈ ids then algebraMap K E (f x j) else 0

/-- The 64 true slices of the table `a` at the row point `pr` and the column point `pc`. Slice z is the sum over columns
col < 2^kappa and words k < 2^lm of eq(pc, col) eq(pr, k) times bit z of word k of column col, read in the basis `β`. -/
noncomputable def slices (β : Module.Basis (Fin 64) (ZMod 2) K) (lm kappa : ℕ) (pr pc : ℕ → E)
    (a : Tab K) : Fin 64 → E :=
  fun z => ∑ col ∈ range (2 ^ kappa), ∑ k ∈ range (2 ^ lm),
    eqv kappa pc col * eqv lm pr k * bitE β (a col k) z

/-- The true value of the claim `c` on the table `T` of the group `g`. It sums, over columns col < 2^kappa, bits b < 64
and words k < 2^logMsg, the column weight of col times the bit weight of b times eq(prow, k) times bit b of word k of
column col. -/
noncomputable def claimVal (β : Module.Basis (Fin 64) (ZMod 2) K) (g : Group) (c : Claim E)
    (T : Tab K) : E :=
  ∑ col ∈ range (2 ^ g.kappa), ∑ b : Fin 64, ∑ k ∈ range (2 ^ g.logMsg),
    c.wcol col * c.wbit b * eqv g.logMsg c.prow k * bitE β (T col k) b

/-- The bits of the table `T` as one flat table over `E`. Entry z + 64 (c + 2^kappa k) holds bit z of word k of column c,
read in the basis `β`. -/
noncomputable def bitsTab (E : Type) [Field E] (β : Module.Basis (Fin 64) (ZMod 2) K) (kappa : ℕ)
    (T : Tab K) : ℕ → E :=
  fun u => bitE β (T (u / 64 % 2 ^ kappa) (u / 64 / 2 ^ kappa)) ⟨u % 64, Nat.mod_lt _ (by norm_num)⟩

/-- The weight of group 1's nine claims, batched by powers of `u`, as the check of group 1 in section 9 of specs/aggregate-inner-proof.md evaluates it. The
point `pt` lists 6 bit coordinates, then kappa column coordinates, then the
row coordinates. Claim t contributes u^t times eq of its row point with the row part, the extension of its column
weights at the column part and the extension of its bit weights at the bit part. -/
def alignW (g : Group) (cs : Fin 9 → Claim E) (u : E) (pt : ℕ → E) : E :=
  ∑ t : Fin 9, u ^ (t : ℕ) * eqPt g.logMsg (cs t).prow (drop (6 + g.kappa) pt) *
    ext g.kappa (cs t).wcol (drop 6 pt) * ext 6 (cs t).wbit pt

end Aggregate.Iop.Inner.Open
