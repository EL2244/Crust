import Aggregate.Inner.Statement.Basics
/-! # Parameters of the inner proof and the error of each round

This module fixes, for each size class of the inner proof with the ring digest, the codes of the opening and the
grinding values of its rounds. It computes the error charged to each group of rounds after its nonce, with Q the size
of the field of the draws, following section 9 (the opening) and section 11 (round errors) of specs/aggregate-inner-proof.md. The round of `wr` and the point of
link 1 take the ring digest's values, from section 1 of specs/two-layer-variants.md. One statement claims that each of the three size classes meets the conditions `Pins.Ok`
and that, with Q = 2^256, every such error is at most 2^-218. No statement here gives the errors in hundredths of a
bit. -/

namespace Aggregate.Iop.Inner

/-- The code of a set of oracles that one boundary of the opening queries: a group or a level. `logMsg` is the log2 of the
message length, `rate` the log2 of the inverse rate and `queries` the count of queries. The agreement `agree` and the
multiplicity `mp` serve only the error analysis. -/
structure Code where
  (logMsg rate agree queries mp : ℕ)

namespace Code
variable (c : Code)

/-- The length of the code, 2^(`logMsg` + `rate`). -/
def rows : ℕ := 2 ^ (c.logMsg + c.rate)

/-- The degree bound of the code, 2^`logMsg` - 1. -/
def deg : ℕ := 2 ^ c.logMsg - 1

/-- The agreement as a fraction of the length: (`agree` - 1) / `rows`. -/
def alpha : ℚ := ((c.agree : ℚ) - 1) / c.rows

/-- The list size at the agreement `agree`: `rows` (`agree` - `deg`) divided by (`agree`^2 - `rows` `deg`), rounded down.
Subtractions and the division are those of natural numbers. -/
def list : ℕ := c.rows * (c.agree - c.deg) / (c.agree ^ 2 - c.rows * c.deg)

/-- The count X of bad fold challenges, 8 `rows` (`mp` + 1/2)^3 / (3 `deg` / `rows`). This is the bound of section 11 of
specs/aggregate-inner-proof.md for length `rows` and degree `deg`. -/
def exceptional : ℚ := 8 * c.rows * ((c.mp : ℚ) + 1 / 2) ^ 3 / (3 * c.deg / c.rows)

/-- The conditions on a code: `logMsg` at least 3, `rate` at least 1 and `mp` at least 3. The agreement `agree` equals the
ceiling of sqrt(`rows` `deg`) (1 + 1/(2 `mp`)), stated as two inequalities between squares. -/
def Ok : Prop :=
  3 ≤ c.logMsg ∧ 1 ≤ c.rate ∧ 3 ≤ c.mp ∧
    c.rows * c.deg * (2 * c.mp + 1) ^ 2 ≤ (2 * c.mp * c.agree) ^ 2 ∧
    (2 * c.mp * (c.agree - 1)) ^ 2 < c.rows * c.deg * (2 * c.mp + 1) ^ 2

/-- The error charged to a fold of this code: (`exceptional` + 2 `list`) / `Q`. -/
def foldLine (Q : ℕ) : ℚ := (c.exceptional + 2 * c.list) / Q

end Code

/-- A level of the opening: the fold count `fold`, the rate `rate` and the query count `queries` of section 9, with the
agreement `agree` and multiplicity `mp` of its code. -/
structure Level where
  (fold rate queries agree mp : ℕ)

/-- One boundary of the opening. `running` is the code of the running set, `joins` says whether group 1 joins here, and
`tot` is the count of variables of the running table. `next` is the code of the next level, absent at the last
boundary, and `pow` is the grinding value of the boundary. -/
structure Boundary where
  running : Code
  joins : Bool
  tot : ℕ
  next : Option Code
  pow : ℕ

/-- Lists the boundaries of the opening from a flag that says whether group 1 has joined, the running code, the levels and
the grinding values (0 if none is left). Group 1 (code `c₁`) joins where the flag is still false and its `logMsg`
equals that of the running code, and `tot` is the running `logMsg`, plus 1 at the join. Each level gives the next
running code, with `logMsg` equal to `tot` less the level's fold, and the last boundary has no next code. -/
def walk (c₁ : Code) : Bool → Code → List Level → List ℕ → List Boundary
  | joined, run, [], pw =>
      let joins := !joined && c₁.logMsg == run.logMsg
      [⟨run, joins, run.logMsg + joins.toNat, none, pw.headD 0⟩]
  | joined, run, l :: ls, pw =>
      let joins := !joined && c₁.logMsg == run.logMsg
      let tot := run.logMsg + joins.toNat
      let next : Code := ⟨tot - l.fold, l.rate, l.agree, l.queries, l.mp⟩
      ⟨run, joins, tot, some next, pw.headD 0⟩ :: walk c₁ (joined || joins) next ls pw.tail

/-- The parameters of one size class: `n` is nu, group 0 has `n` + `lr0` row bits, and `t`, `gReg` and `capLog` are the
query count, grinding bits and cap exponent of the key table (t, gk, cap). `gW`, `gR`, `gSlot`, `gPhi`, `gRound` and
`gR0` are the grinding bits before `wr`, `r`, a slot round's challenge, `phi`, the challenge of a round on keys and
R0's draws; `kb` is KB, `width` bounds both sides of a row, and `lr` and `lclear` count the coordinates of R0's points
xi and zeta without the half. `g₀` and `g₁` are the two groups, with query counts `queries₀`, `queries₁` and
multiplicities `mp₀`, `mp₁`, `levels` lists the levels and `pow` the grinding bits of the boundaries. -/
structure Pins where
  (n lr0 t gReg capLog : ℕ)
  (gW gR gSlot gPhi gRound gR0 : ℕ)
  (kb width lr lclear : ℕ)
  (g₀ g₁ : Group)
  (queries₀ mp₀ queries₁ mp₁ : ℕ)
  levels : List Level
  pow : List ℕ

namespace Pins
variable (P : Pins) (Q : ℕ)

/-- The code of group 0, from `g₀`, `queries₀` and `mp₀`. -/
def c₀ : Code := ⟨P.g₀.logMsg, P.g₀.rate, P.g₀.agree, P.queries₀, P.mp₀⟩
/-- The code of group 1, from `g₁`, `queries₁` and `mp₁`. -/
def c₁ : Code := ⟨P.g₁.logMsg, P.g₁.rate, P.g₁.agree, P.queries₁, P.mp₁⟩
/-- The boundaries of the opening, which start from group 0 with group 1 not yet joined. -/
def bounds : List Boundary := walk P.c₁ false P.c₀ P.levels P.pow

/-- The list size of group 0's code. -/
def L₀ : ℕ := P.c₀.list
/-- The list size of group 1's code. -/
def L₁ : ℕ := P.c₁.list

/-- The error of the draws `wr` and `tf`: max(33 e_0, 27 e_1), divided by 2^`gW`. Here `eps` hf is the largest mass of a
value drawn in half hf. -/
def wR : ℚ := max (33 * eps 0) (27 * eps 1) / 2 ^ P.gW
/-- The error of the draw `r` of the ring check: 511 e_1 / 2^`gR`. -/
def ring : ℚ := 511 * eps 1 / 2 ^ P.gR
/-- The error of one slot round of the ring check: max(3 e_0, 2 e_1) / 2^`gSlot`. -/
def slotRound : ℚ := max (3 * eps 0) (2 * eps 1) / 2 ^ P.gSlot
/-- The error of the draw `phi`: 17 e_0 / 2^`gPhi`. -/
def phi : ℚ := 17 * eps 0 / 2 ^ P.gPhi
/-- The error of one round on keys of the ring check: 2 e_1 / 2^`gRound`. -/
def keyTableRound : ℚ := 2 * eps 1 / 2 ^ P.gRound
/-- The error of the queries to the key table and of `mq`: ((64 2^`n` - 1) / (8192 512))^`t` + `t` e_1, divided by
2^`gReg`. -/
def query : ℚ := (((64 * 2 ^ P.n - 1 : ℚ) / (8192 * 512)) ^ P.t + P.t * eps 1) / 2 ^ P.gReg
/-- The error of the samples: the sum over both groups of C(L, 2) (`logMsg` + `kappa` + 6), divided by `Q`. -/
def sampleLine : ℚ :=
  ((P.L₀.choose 2 * (P.g₀.logMsg + P.g₀.kappa + 6) +
    P.L₁.choose 2 * (P.g₁.logMsg + P.g₁.kappa + 6) : ℕ) : ℚ) / Q
/-- The error of R0's draws: (`width` + 2^23 + 2 2^`n` + 38 + 2^(`lclear` + 1) + 2^(`lr` + 1)) / `Q`, divided by 2^`gR0`. -/
def r0 : ℚ :=
  ((P.width + 2 ^ 23 + 2 * 2 ^ P.n + 38 + 2 ^ (P.lclear + 1) + 2 ^ (P.lr + 1) : ℕ) : ℚ) / Q /
    2 ^ P.gR0
/-- The error of the twist of R3, of degree 2^22, charged with both lists: 2^22 `L₀` `L₁` / `Q`. -/
def twist : ℚ := ((2 ^ 22 * (P.L₀ * P.L₁) : ℕ) : ℚ) / Q
/-- The error of the twist of the link, of degree 2^23, charged with both lists: 2^23 `L₀` `L₁` / `Q`. -/
def linkTwist : ℚ := ((2 ^ 23 * (P.L₀ * P.L₁) : ℕ) : ℚ) / Q
/-- The error of another round of sections 6 to 8, of degree at most 127, for one codeword: 127 / `Q`. -/
def otherOne : ℚ := 127 / Q
/-- The error of another round of sections 6 to 8, charged with both lists: `L₀` `L₁` 127 / `Q`. -/
def other : ℚ := (P.L₀ * P.L₁ : ℕ) * otherOne Q
/-- The error of the point of link 1: 2^13 / `Q`. -/
def linkOne : ℚ := 2 ^ 13 / Q
/-- The error of the batching draw `u` of a group and of its rounds: 9 max(`L₀`, `L₁`) / `Q`. -/
def batch : ℚ := ((9 * max P.L₀ P.L₁ : ℕ) : ℚ) / Q
/-- The error of the ring switch, the draws `ch_0` and `ch_1`: (2^32 + 2^31) max(`L₀`, `L₁`) / `Q`. -/
def switch : ℚ := (((2 ^ 32 + 2 ^ 31) * max P.L₀ P.L₁ : ℕ) : ℚ) / Q
/-- The errors of the folds and of `zj`. Group 0's fold line carries an extra 9 `L₁` / `Q`, since group 1's `u` follows
it, and group 1's fold line comes next. Then each boundary gives its running code's fold line, plus the running list
times `L₁` / `Q` where group 1 joins. -/
def folds : List ℚ :=
  [P.c₀.foldLine Q + 9 * P.L₁ / Q, P.c₁.foldLine Q] ++ P.bounds.map fun b =>
    b.running.foldLine Q + if b.joins then (b.running.list * P.L₁ : ℕ) / (Q : ℚ) else 0
/-- The errors of the draws `zd`: for each boundary with a next level, the next list squared times 2^(`tot` - 1), over
`Q`. The last boundary draws no `zd` and gives no entry. -/
def outside : List ℚ :=
  P.bounds.filterMap fun b => b.next.map fun c => ((c.list ^ 2 * 2 ^ (b.tot - 1) : ℕ) : ℚ) / Q
/-- The error of the query words and `gq` at each boundary. It is the largest `alpha`^`queries` over the running set, and
group 1 if it joins there, plus the next list (1 at the last boundary) times one more than the total query count, over
`Q`. The sum is divided by 2^`pow`. -/
def index : List ℚ :=
  P.bounds.map fun b =>
    let sets := if b.joins then [b.running, P.c₁] else [b.running]
    ((sets.map fun c => c.alpha ^ c.queries).foldr max 0 +
      (((b.next.map Code.list).getD 1 * ((sets.map Code.queries).sum + 1) : ℕ) : ℚ) / Q) / 2 ^ b.pow
/-- The error of a last round of the opening: 2 / `Q`. -/
def finalRound : ℚ := 2 / Q

/-- The 18 errors of the class in a fixed order. The entries for the folds, the `zd` draws and the query words each take
the largest over their rounds. -/
def lines : List ℚ :=
  [P.wR, P.phi, P.slotRound, P.keyTableRound, P.ring, P.query, P.sampleLine Q, P.r0 Q, P.twist Q,
    P.linkTwist Q, P.other Q, P.batch Q, P.switch Q, (P.folds Q).foldr max 0,
    (P.outside Q).foldr max 0, (P.index Q).foldr max 0, finalRound Q, linkOne Q]

/-- Three inequalities between numbers, with q = `prime 0`. The bounds on the two sides of a link row, 4 2^`n` (2^23 -
1)(2^23 + 31) and 2^23 - 1 + q (2^`kb` - 1) + 4 2^`n` (2^23 - 1) 2^13, are both less than `width`. The bound 4 2^`n` q
on the multiplier of q in an honest row is less than 2^`kb`. -/
def Widths : Prop :=
  4 * 2 ^ P.n * (2 ^ 23 - 1) * (2 ^ 23 + 31) < P.width ∧
    2 ^ 23 - 1 + prime 0 * (2 ^ P.kb - 1) + 4 * 2 ^ P.n * (2 ^ 23 - 1) * 2 ^ 13 < P.width ∧
    4 * 2 ^ P.n * prime 0 < 2 ^ P.kb

/-- The conditions under which the errors are computed. Group 0 has `kappa` = 13 - `lr0` and `logMsg` = `n` + `lr0`, group
1 has a smaller `logMsg`, and there is one grinding value per boundary. Group 1 joins at some boundary, group 1's code
and each running code satisfy `Code.Ok`, and `t` < 2^(`capLog` + 1) with `capLog` at most 13. `Widths` holds. -/
def Ok : Prop :=
  P.g₀.kappa = 13 - P.lr0 ∧ P.g₀.logMsg = P.n + P.lr0 ∧ P.g₁.logMsg < P.g₀.logMsg ∧
    P.pow.length = P.levels.length + 1 ∧ (∃ b ∈ P.bounds, b.joins = true) ∧
    P.c₁.Ok ∧ (∀ b ∈ P.bounds, b.running.Ok) ∧ P.t < 2 ^ (P.capLog + 1) ∧ P.capLog ≤ 13 ∧ P.Widths

end Pins

/-- The parameters of the size class nu = 8, with the codes, levels (3, 6, 72) and (4, 8, 52) and grinding values 16, 12,
13 of the opening. The grinding values before `wr`, `r`, a slot round, `phi`, a key-table round and R0 are 17, 21, 13,
16, 13 and 22, with `kb` = 36 and `width` = 2^59. -/
def pins8 : Pins :=
  ⟨8, 7, 25, 19, 4, 17, 21, 13, 16, 13, 22, 36, 2 ^ 59, 12, 14, ⟨6, 15, 4, 136112⟩, ⟨7, 12, 6, 36041⟩,
    104, 13, 72, 5, [⟨3, 6, 72, 34812, 8⟩, ⟨4, 8, 52, 8499, 13⟩], [16, 12, 13]⟩

/-- The parameters of the size class nu = 10, with the codes, levels (4, 6, 72) and (4, 8, 52) and grinding values 16, 12,
14 of the opening. The grinding values before `wr`, `r`, a slot round, `phi`, a round on keys and R0 are 17, 21, 13,
16, 13 and 22 as at nu = 8, while `gReg` is 17. It has `kb` = 36 and `width` = 2^59. -/
def pins10 : Pins :=
  ⟨10, 7, 34, 17, 5, 17, 21, 13, 16, 13, 22, 36, 2 ^ 59, 13, 14, ⟨6, 17, 4, 544451⟩, ⟨7, 13, 6, 72086⟩,
    104, 13, 72, 5, [⟨4, 6, 72, 70213, 7⟩, ⟨4, 8, 52, 17195, 10⟩], [16, 12, 14]⟩

/-- The parameters of the size class nu = 12, with the codes, levels (4, 7, 64) and (5, 9, 48) and grinding values 20, 16,
16 of the opening. The grinding value before R0 is 23, with `kb` = 37 and `width` = 2^60 + 2^42. -/
def pins12 : Pins :=
  ⟨12, 7, 50, 19, 5, 17, 21, 13, 16, 13, 23, 37, 2 ^ 60 + 2 ^ 42, 15, 14, ⟨6, 19, 4, 2228222⟩,
    ⟨7, 15, 6, 294908⟩, 104, 8, 72, 4, [⟨4, 7, 64, 432509, 3⟩, ⟨5, 9, 48, 54052, 3⟩],
    [20, 16, 16]⟩

/-- Claims that each of the three size classes satisfies `Pins.Ok`. It also claims that each of its errors, with Q =
2^256, is at most 2^-218. -/
def LinesStmt : Prop :=
  ∀ P ∈ [pins8, pins10, pins12], P.Ok ∧ ∀ x ∈ P.lines (2 ^ 256), x ≤ 1 / 2 ^ 218

end Aggregate.Iop.Inner
