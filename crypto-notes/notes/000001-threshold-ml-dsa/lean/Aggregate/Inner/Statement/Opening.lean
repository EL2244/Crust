import Aggregate.Inner.Statement.Basics
import Aggregate.Outer.Statement.Constraints
/-! # The opening of the inner proof as a protocol tree

This module writes the opening of section 9 of specs/aggregate-inner-proof.md as a protocol tree. It covers the ring
switch of each group, the levels with their queries and folds, and the join of group 1. It also fixes the codes and
query positions of the opening and the tests on its parameters, and it states soundness and liveness for this
verifier. Each committed word is sent whole, so an opened row is the committed row, and all fields have characteristic
2. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.Open

/-- The code of one commitment. Its columns have 2^`n` entries at rate 2^-`rate`, and `queries` queries open it. `agree`
is the agreement and `mp` the multiplicity used by the error analysis alone. -/
structure Code where
  (n rate queries agree mp : ℕ)

/-- One level of the opening. It commits the running table as 2^`fold` columns at rate 2^-`rate` and opens it by `queries`
queries. `agree` and `mp` serve the error analysis alone. -/
structure Level where
  (fold rate queries agree mp : ℕ)

/-- The schedule of the opening. `g₀` and `g₁` are the two groups, and `ids₀` and `ids₁` their sent column ids. `q₀`,
`q₁`, `mp₀` and `mp₁` are their query counts and multiplicities, `levels` lists the levels, and `pow l` is the count
of grinding bits at level `l`. -/
structure Pins where
  (g₀ g₁ : Group)
  (ids₀ ids₁ : Finset ℕ)
  (q₀ q₁ mp₀ mp₁ : ℕ)
  levels : List Level
  pow : ℕ → ℕ

/-- The code of group 0. It has the group's row bits as `n`, its rate and agreement, `q₀` queries and multiplicity `mp₀`. -/
def Pins.c₀ (P : Pins) : Code := ⟨P.g₀.logMsg, P.g₀.rate, P.q₀, P.g₀.agree, P.mp₀⟩

/-- The code of group 1. It has the group's row bits as `n`, its rate and agreement, `q₁` queries and multiplicity `mp₁`. -/
def Pins.c₁ (P : Pins) : Code := ⟨P.g₁.logMsg, P.g₁.rate, P.q₁, P.g₁.agree, P.mp₁⟩

/-- The code of a level that commits a running table of `tot` variables. Its columns have 2^(`tot` - `fold`) entries,
since the table fills 2^`fold` columns. -/
def Level.code (lv : Level) (tot : ℕ) : Code := ⟨tot - lv.fold, lv.rate, lv.queries, lv.agree, lv.mp⟩

/-- The reversal of the low `f` bits of `j`. It is 0 for `f` = 0. -/
def rev (f j : ℕ) : ℕ := ∑ b ∈ range f, if j.testBit b then 2 ^ (f - 1 - b) else 0

/-- The pairs (f, j) of a set's queries, in order. The families f are the set bits of `queries`, largest first, and within
family f the element j runs from 0 to 2^f - 1. -/
def strata (queries : ℕ) : List (ℕ × ℕ) :=
  queries.bitIndices.reverse.flatMap fun f => (List.range (2 ^ f)).map fun j => (f, j)

/-- The row of query `i` of a set, where `fld` is the 21-bit field that the index words give it. With (f, j) the query's
pair from `strata` and depth = `n` + `rate`, the row is `fld` mod 2^(depth - f) + 2^(depth - f) rev_f(j). -/
def Code.pos (c : Code) (i fld : ℕ) : ℕ :=
  let s := (strata c.queries).getD i (0, 0)
  fld % 2 ^ (c.n + c.rate - s.1) + 2 ^ (c.n + c.rate - s.1) * rev s.1 s.2

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E]

/-- The point that takes `x` at positions below `k` and `pt` at positions from `k` on. -/
def mix (k : ℕ) (x pt : ℕ → E) : ℕ → E := fun b => if b < k then x b else pt b

/-- The multilinear extension at the point `p` of a table `T` of 2^`n` entries. It is the sum over j of eq(p, j) T j. -/
def ext (n : ℕ) (T p : ℕ → E) : E := ∑ j ∈ range (2 ^ n), eqv n p j * T j

/-- The weights of the ring switch. xi_0 = 1, and xi_(i+1) = xi_i c^(2^i), where c is the first element of `ch` for i < 32
and the second otherwise. -/
def xi (ch : E × E) : ℕ → E
  | 0 => 1
  | i + 1 => xi ch i * (if i < 32 then ch.1 else ch.2) ^ 2 ^ i

/-- The claim of a group after the ring switch: the sum over i < 64 of xi_i times the sum over z of X^z frob^i(s_z). Here
`β z` stands for X^z, and frob^i raises to the power 2^i. -/
noncomputable def ringClaim (β : Module.Basis (Fin 64) (ZMod 2) K) (ch : E × E) (s : Fin 64 → E) :
    E :=
  ∑ i ∈ range 64, xi ch i * ∑ z : Fin 64, algebraMap K E (β z) * s z ^ 2 ^ i

/-- The weight of the ring switch on `m` coordinates. It is the sum over i < 64 of xi_i eq(frob^i(rp), p), where frob^i
squares each coordinate of `rp` i times. -/
def ringWeight (m : ℕ) (ch : E × E) (rp p : ℕ → E) : E :=
  ∑ i ∈ range 64, xi ch i * eqPt m (fun b => rp b ^ 2 ^ i) p

/-- A running claim of the opening. `h` is its value, and `w` is the sum of its terms as a function of the challenges
still to come. `y x` is the value that a query at row x yields, and `code` is the code of the opened word. -/
structure Run (E : Type) where
  h : E
  w : (ℕ → E) → E
  y : ℕ → E
  code : Code

/-- The term that a set's queries add to the weights. With the queries numbered from `q₀`, it sums over each query q of
gq^(t + 1 - q) times the product over b < n of (1 + r_b + r_b cm(x_q >> b)), where x_q is the query's row. -/
noncomputable def rowsTerm (cm : ℕ → K) (c : Code) (t q₀ : ℕ) (fld : ℕ → ℕ) (gq : E) (r : ℕ → E) :
    E :=
  ∑ i ∈ range c.queries, gq ^ (2 + t - 1 - (q₀ + i)) *
    ∏ b ∈ range c.n, (1 + r b + r b * algebraMap K E (cm (c.pos i (fld (q₀ + i)) >>> b)))

/-- The part of a set in the claim after its queries. It sums gq^(t + 1 - q) y_q over the set's queries, numbered from
`q₀`, where y_q is the value that the run gives at the query's row. -/
def rowsClaim (R : Run E) (t q₀ : ℕ) (fld : ℕ → ℕ) (gq : E) : E :=
  ∑ i ∈ range R.code.queries, gq ^ (2 + t - 1 - (q₀ + i)) * R.y (R.code.pos i (fld (q₀ + i)))

/-- The term of the out-of-domain sample. It is gq times the product over b < `tot` of (1 + r_b + r_b zd^(2^(tot - 1 -
b))). -/
def oodTerm (tot : ℕ) (zd gq : E) (r : ℕ → E) : E :=
  gq * ∏ b ∈ range tot, (1 + r b + r b * zd ^ 2 ^ (tot - 1 - b))

/-- The value and the terms after the queries of one step of the opening, without vd and the out-of-domain term. With no
join, `t` is the running set's query count, and the set's `rowsClaim` and `rowsTerm` are added to its value and its
terms. If `J` holds group 1, `t` counts the queries of both sets with group 1's numbered after the running set's, the
value also gains `zj` times group 1's value and group 1's `rowsClaim`, and the terms are (1 + r_n) times the running
part plus r_n times (`zj` times group 1's terms plus its `rowsTerm`), where n is the running code's `n`. -/
noncomputable def afterQueries (cm : ℕ → K) (R : Run E) (J : Option (Run E)) (zj : E)
    (fld : ℕ → ℕ) (gq : E) : E × ((ℕ → E) → E) :=
  match J with
  | none =>
    let t := R.code.queries
    (R.h + rowsClaim R t 0 fld gq, fun r => R.w r + rowsTerm cm R.code t 0 fld gq r)
  | some G =>
    let t := R.code.queries + G.code.queries
    (R.h + zj * G.h + rowsClaim R t 0 fld gq + rowsClaim G t R.code.queries fld gq, fun r =>
      (1 + r R.code.n) * (R.w r + rowsTerm cm R.code t 0 fld gq r) +
        r R.code.n * (zj * G.w r + rowsTerm cm G.code t R.code.queries fld gq r))

/-- Group 1 if it still waits and its code has as many row variables as the running set's, else nothing. This is the test
by which group 1 joins at a level. -/
def joining (R : Run E) (G : Option (Run E)) : Option (Run E) :=
  G.filter fun g => g.code.n = R.code.n

/-- The count tot of variables at a level. It is the running set's row variables, plus 1 if group 1 joins there. -/
def total (R : Run E) (G : Option (Run E)) : ℕ := R.code.n + if (joining R G).isSome then 1 else 0

/-- The count t of queries at a level. It is the running set's queries, plus group 1's if group 1 joins there. -/
def count (R : Run E) (G : Option (Run E)) : ℕ :=
  R.code.queries + ((joining R G).map fun g => g.code.queries).getD 0

/-- The tests on a level's challenges, which bind the positions from `low` to tot - 1. With a join, the challenge at
position tot - 1 must differ from 1. Each challenge at these positions must differ from 0. -/
def Allowed (R : Run E) (G : Option (Run E)) (low : ℕ) (pt : ℕ → E) : Prop :=
  ((joining R G).isSome → pt (total R G - 1) ≠ 1) ∧ ∀ b, low ≤ b → b < total R G → pt b ≠ 0

variable [Fintype E]

/-- `m` Plain rounds that bind positions `low` + m - 1 down to `low` of the point. In each round the prover sends (c0,
c2), the verifier draws a pair whose first element y is the challenge, and the claim becomes c0 + y (claim + c2 + y
c2). The claim and the point are handed on with the second element of the last pair, which serves as the next draw
(group 1's u or zj), or with the element given as input if m = 0. -/
noncomputable def rounds {S : Type} (low : ℕ) :
    ℕ → E → (ℕ → E) → E → (E → (ℕ → E) → E → Prot S) → Prot S
  | 0, h, pt, x, k => k h pt x
  | m + 1, h, pt, _, k => send (E × E) fun c => draw (E × E) fun d =>
      rounds low m (c.1 + d.1 * (h + c.2 + d.1 * c.2)) (Function.update pt (low + m) d.1) d.2 k

/-- The queries of a level. After a nonce test of `g` bits, it draws the 21-bit fields of `t` queries and the challenge
gq. A field numbered `t` or more reads as 0. -/
noncomputable def queries {S : Type} (g t : ℕ) (k : (ℕ → ℕ) → E → Prot S) : Prot S :=
  ground g ((Fin t → Fin (2 ^ 21)) × E) fun d =>
    k (fun q => if h : q < t then d.1 ⟨q, h⟩ else 0) d.2

/-- The steps of the opening from `l` on, with tot = `total R G`, where each step runs `queries` with `pow l` grinding
bits and takes its claim and terms from `afterQueries`, with group 1 if it joins there. While a level is left, the
prover sends its word, the verifier draws zd, the prover sends vd, the queries follow, `fold` rounds bind positions
tot - 1 down to tot - fold on the claim plus gq vd, `Allowed` must hold, and the next step gains `oodTerm`, reads the
new word's rows folded at the bound point and keeps group 1 waiting only if it has not joined. With no level left, the
prover sends fin, the queries follow, the rounds bind all tot positions, and the verifier requires `Allowed`, fin~(pt)
!= 0 and the terms at pt times fin~(pt) equal to the claim. -/
noncomputable def boundaries (cm : ℕ → K) (pow : ℕ → ℕ) :
    ℕ → List Level → Run E → Option (Run E) → E → Prot Unit
  | l, [], R, G, zj =>
    send (ℕ → E) fun fin => queries (pow l) (count R G) fun fld gq =>
    let s := afterQueries cm R (joining R G) zj fld gq
    rounds 0 (total R G) s.1 0 0 fun h pt _ =>
    check (Allowed R G 0 pt ∧ ext (total R G) fin pt ≠ 0 ∧ s.2 pt * ext (total R G) fin pt = h)
      (ret ())
  | l, lv :: rest, R, G, zj =>
    send (ℕ → ℕ → E) fun next => draw E fun zd => send E fun vd =>
    queries (pow l) (count R G) fun fld gq =>
    let s := afterQueries cm R (joining R G) zj fld gq
    let size := total R G - lv.fold
    rounds size lv.fold (s.1 + gq * vd) 0 0 fun h pt zj' =>
    check (Allowed R G size pt) <|
    boundaries cm pow (l + 1) rest
      ⟨h, fun r => s.2 (mix size r pt) + oodTerm (total R G) zd gq (mix size r pt),
        fun x => ext lv.fold (next x) (drop size pt), lv.code (total R G)⟩
      (if (joining R G).isSome then none else G) zj'

/-- The ring switch of one group. It draws the pair ch, then binds the `kappa` column positions above the group's row
positions from the claim `ringClaim`. It hands on a run whose terms are `ringWeight` at (pr, pc) and (row challenges,
bound column point), whose queries give the sum over column ids of eq with the bound column point times the row's
word, and the last extra draw. -/
noncomputable def switch {S : Type} (β : Module.Basis (Fin 64) (ZMod 2) K) (c : Code) (kappa : ℕ)
    (ids : Finset ℕ) (f : Tab K) (pr pc : ℕ → E) (sl : Fin 64 → E) (k : Run E → E → Prot S) :
    Prot S :=
  draw (E × E) fun ch => rounds c.n kappa (ringClaim β ch sl) 0 0 fun h pt x =>
  k ⟨h, fun r => ringWeight (c.n + kappa) ch (mix c.n pr fun b => pc (b - c.n)) (mix c.n r pt),
    fun x => ∑ col ∈ ids, eqv kappa (drop c.n pt) col * algebraMap K E (f x col), c⟩ x

/-- The opening of section 9 of specs/aggregate-inner-proof.md. For group 0 the prover sends 64 values whose sum under
the bit weights must equal the value of the one claim `c`, and the ring switch follows and hands on u. For group 1,
rounds on the sum of u^t times the nine values of `cs` bind one point (bit part below 6, column part above it, row
part on top), the prover sends 64 values whose extension at the bit part times the claims' combined weight must equal
the claim, and the ring switch and `boundaries` follow, with group 1 waiting to join. -/
noncomputable def opening (β : Module.Basis (Fin 64) (ZMod 2) K) (cm : ℕ → K) (P : Pins)
    (f₀ f₁ : Tab K) (c : PointClaim E) (cs : Fin 9 → Claim E) : Prot Unit :=
  send (Fin 64 → E) fun sl₀ => check (∑ b : Fin 64, eqv 6 c.pbit b * sl₀ b = c.val) <|
  switch β P.c₀ P.g₀.kappa P.ids₀ f₀ c.prow c.pcol sl₀ fun R u =>
  rounds 0 (6 + P.g₁.kappa + P.g₁.logMsg) (∑ t : Fin 9, u ^ (t : ℕ) * (cs t).val) 0 0 fun h pt _ =>
  let pc := drop 6 pt
  let pr := drop (6 + P.g₁.kappa) pt
  send (Fin 64 → E) fun sl₁ =>
  check (h = (∑ t : Fin 9, u ^ (t : ℕ) * eqPt P.g₁.logMsg (cs t).prow pr *
      ext P.g₁.kappa (cs t).wcol pc * ext 6 (cs t).wbit pt) * ∑ b : Fin 64, eqv 6 pt b * sl₁ b) <|
  switch β P.c₁ P.g₁.kappa P.ids₁ f₁ pr pc sl₁ fun G zj =>
  boundaries cm P.pow 0 P.levels R (some G) zj

namespace Code
variable (c : Code)

/-- The length of the code, 2^(n + rate), which counts the rows of the committed word. -/
def N : ℕ := 2 ^ (c.n + c.rate)

/-- The degree bound of the code, 2^n - 1. -/
def d : ℕ := 2 ^ c.n - 1

/-- The list size at the Johnson radius, floor(N (agree - d) / (agree^2 - N d)). It is computed in natural numbers, so
each subtraction stops at zero and the division rounds down. -/
def L : ℕ := c.N * (c.agree - c.d) / (c.agree ^ 2 - c.N * c.d)

/-- The count of bad fold challenges, 8 N (mp + 1/2)^3 / (3 d / N), which equals 8 N^2 (mp + 1/2)^3 / (3 d). Here `mp` is
the multiplicity of section 11 of specs/aggregate-inner-proof.md, and the value is a rational number. -/
def X : ℚ := 8 * c.N * (c.mp + 1 / 2) ^ 3 / (3 * c.d / c.N)

/-- The chance that all queries of one set pass a false word, ((agree - 1) / N)^queries. -/
def miss : ℚ := (((c.agree - 1 : ℕ) : ℚ) / c.N) ^ c.queries

/-- The tests on a code. They require n at least 3, rate at least 1, `mp` at least 3, an agreement of at least (1 + 1/(2
mp)) sqrt(N d) and at most N, and n + rate at most 32. For each family f, a set bit of the query count, f is at most n
+ rate and the free index bits n + rate - f fit in one field of 21 bits. -/
def Ok : Prop :=
  3 ≤ c.n ∧ 1 ≤ c.rate ∧ 3 ≤ c.mp ∧ (2 * c.mp + 1) ^ 2 * (c.N * c.d) ≤ (2 * c.mp * c.agree) ^ 2 ∧
    c.agree ≤ c.N ∧ c.n + c.rate ≤ 32 ∧
    ∀ f ∈ c.queries.bitIndices, f ≤ c.n + c.rate ∧ c.n + c.rate - f ≤ 21

/-- The error charged to a fold of this code, (X + 2 L) / Q, where Q is the size of the challenge field. -/
def fold (Q : ℕ) : ℚ := (c.X + 2 * c.L) / Q

end Code

/-- `BoundariesOk Q κ pow l lvs R G before` holds if every level from `l` on passes its tests and each of its rounds has
error at most `κ`, with `Q` the size of the challenge field. `R` is the code of the running set, `G` is group 1's code
while it waits, and `before` is the error of the fold round just before this level. It charges the join, the point
`zd`, the queries with `gq` after `pow l` bits of grinding, and each fold, and at the last level it requires group 1
to have joined and charges the last round 2 / Q. -/
def BoundariesOk (Q : ℕ) (κ : ℚ) (pow : ℕ → ℕ) : ℕ → List Level → Code → Option Code → ℚ → Prop
  | l, lvs, R, G, before =>
    let J := G.filter fun g => g.n = R.n
    let tot := R.n + if J.isSome then 1 else 0
    let t := R.queries + (J.map Code.queries).getD 0
    let miss := max R.miss ((J.map Code.miss).getD 0)
    pow l ≤ 56 ∧ (∀ g ∈ J, before + (R.L * g.L : ℕ) / Q ≤ κ) ∧
    match lvs with
    | [] => G = J ∧ (miss + (t + 1 : ℕ) / Q) / 2 ^ pow l ≤ κ ∧ 2 / (Q : ℚ) ≤ κ
    | lv :: rest =>
      let c := lv.code tot
      1 ≤ lv.fold ∧ lv.fold ≤ tot ∧ c.Ok ∧ (c.L ^ 2 * 2 ^ (tot - 1) : ℕ) / (Q : ℚ) ≤ κ ∧
        (miss + (c.L * (t + 1) : ℕ) / Q) / 2 ^ pow l ≤ κ ∧ c.fold Q ≤ κ ∧
        BoundariesOk Q κ pow (l + 1) rest c (if J.isSome then none else G) (c.fold Q)

/-- `P.Ok Q κ` holds if the parameters of the opening pass their tests and each round has error at most `κ`, where `Q` is
the size of the challenge field. Each group's column numbers lie below 2^`kappa` with `kappa` at least 1, both group
codes satisfy `Code.Ok`, and each group's ring switch costs at most (2^32 + 2^31) L / Q. Group 0's fold plus 9 L / Q
for group 1's `u` is at most `κ`, group 1's fold is at most `κ`, and `BoundariesOk` holds from boundary 0, with group
0 running, group 1 waiting and group 1's fold as the error before. -/
def Pins.Ok (P : Pins) (Q : ℕ) (κ : ℚ) : Prop :=
  P.ids₀ ⊆ range (2 ^ P.g₀.kappa) ∧ P.ids₁ ⊆ range (2 ^ P.g₁.kappa) ∧ 1 ≤ P.g₀.kappa ∧
    1 ≤ P.g₁.kappa ∧ P.c₀.Ok ∧ P.c₁.Ok ∧ ((2 ^ 32 + 2 ^ 31) * P.c₀.L : ℕ) / (Q : ℚ) ≤ κ ∧
    ((2 ^ 32 + 2 ^ 31) * P.c₁.L : ℕ) / (Q : ℚ) ≤ κ ∧ P.c₀.fold Q + (9 * P.c₁.L : ℕ) / Q ≤ κ ∧
    P.c₁.fold Q ≤ κ ∧ BoundariesOk Q κ P.pow 0 P.levels P.c₀ (some P.c₁) (P.c₁.fold Q)

/-- `Cantor cm` holds if `cm` is one to one on the rows below 2^32 and if `sb (cm x) b = cm (x >>> b)` for each such row
`x`. Here `sb` is the polynomial s_b of section 4 of specs/aggregate-proof-system.md. These two facts make the
encoding the Reed-Solomon code `Enc` of that section. -/
def Cantor (cm : ℕ → K) : Prop :=
  Set.InjOn cm (Set.Iio (2 ^ 32)) ∧ ∀ x < 2 ^ 32, ∀ b, sb (cm x) b = cm (x >>> b)

/-- `OpenStmt` is the soundness statement of the opening. Assume that `cm` satisfies `Cantor` and that the parameters `P`
satisfy `P.Ok` with Q the size of the field `E`. Assume also that no table `a` in the list of `f₀` and table `b` in
the list of `f₁` make the group 0 claim `c` hold on `a` together with all nine group 1 claims `cs` on `b`. Then the
protocol `opening` is doomed at `κ`: each round leaves the doomed states with chance at most `κ`, and a doomed end
refuses. -/
def OpenStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (cm : ℕ → K) (P : Pins) (κ : ℚ),
    Cantor cm → P.Ok (Fintype.card E) κ →
    ∀ (f₀ f₁ : Tab K) (c : PointClaim E) (cs : Fin 9 → Claim E),
      (∀ a ∈ listAt cm P.g₀ P.ids₀ f₀, ∀ b ∈ listAt cm P.g₁ P.ids₁ f₁,
        ¬ (c.Holds β P.g₀ a ∧ ∀ i, (cs i).Holds β P.g₁ b)) →
      Doomed (ENNReal.ofReal κ) (fun _ => True) (opening β cm P f₀ f₁ c cs)

/-- `OpenLiveStmt` is a control, since a protocol that refuses every proof would be sound. It assumes `Cantor cm`, `P.Ok`
with Q the size of `E`, and 0 ≤ `δ` < 1 - 3 / Q. It also assumes `δ` < 2^-`pow l` for each `l` from 0 up to the number
of levels, so at every boundary including the last. It further assumes honest commitments `f₀`, `f₁` to tables `a`,
`b` on each group's columns, with `a` not zero, on which the claim `c` and all claims `cs` hold. Then `opening` is not
doomed at `δ`, so some prover passes each round with chance above `δ`. -/
def OpenLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (cm : ℕ → K) (P : Pins) (κ δ : ℚ) (a : Tab K),
    Cantor cm → P.Ok (Fintype.card E) κ → 0 ≤ δ → δ < 1 - 3 / Fintype.card E →
    (∀ l ≤ P.levels.length, δ < 1 / 2 ^ P.pow l) → On P.g₀ P.ids₀ a → a ≠ 0 →
    ∀ (b f₀ f₁ : Tab K) (c : PointClaim E) (cs : Fin 9 → Claim E),
      On P.g₁ P.ids₁ b → Commits cm P.g₀ P.ids₀ a f₀ → Commits cm P.g₁ P.ids₁ b f₁ →
      c.Holds β P.g₀ a → (∀ i, (cs i).Holds β P.g₁ b) →
      ¬ Doomed (ENNReal.ofReal δ) (fun _ => True) (opening β cm P f₀ f₁ c cs)

end Aggregate.Iop.Inner.Open
