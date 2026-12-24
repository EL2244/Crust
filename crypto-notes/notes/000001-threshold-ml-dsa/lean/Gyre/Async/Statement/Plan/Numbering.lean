import Gyre.Async.Statement.Model.Parameters
/-! # The numbering of uniform values as a plan

This module defines the specification's numbering of uniform values (bytes A7 and A9) as fields of `Circ`. The
numbering holds for any counts f, t and m, any yields and any e. The plan sets the row counts, the attempt counts, the
values ν and μ, the zeros, the coefficients, the bits, the wires of each attempt and the packing. It lets a step run
only under a DEAL 1 that rule D12 allows, and only while the openings' bits pass the check of the specification. The
circuit's other fields stay a parameter, the base. `Sizes` holds the counts that bytes A7 to A9 read from the base. Another
module proves that the plan meets the fields of `Good` on one use.

Each uniform value of the specification is one scalar of F_q, which is `K` here. A wire holds a value of `A`, and the
plan reads only its scalar (`Ways.sc`). A zero is one scalar. A value of the specification's K is e scalars on the
basis of K. The value v_g of a chunk takes one scalar for each coordinate. So `A` holds scalars, values of the
specification's K, chunks and openings.

The plan leaves out the places inside an attempt (bytes A8) and inside key generation's trits (bytes A9); the base
gives them. The plan names the masks of the proofs of rules K6 and M2 (`Use1.mask` and `Use2.mask`), for which `Circ`
has no field. -/

namespace Gyre.Async.Plan

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A]

/-- `lg x` is ⌈log2 x⌉, with `lg 1 = 0`, as in bytes A1. Here `lg 0` is 0 as well. -/
def lg (x : ℕ) : ℕ := if x ≤ 1 then 0 else Nat.log2 (x - 1) + 1

/-- ⌈x / y⌉, and 0 when y is 0. -/
def cdiv (x y : ℕ) : ℕ := (x + y - 1) / y

/-- The sum of the sizes of the blocks before block k. -/
def before (size : ℕ → ℕ) (k : ℕ) : ℕ := ((List.range k).map size).sum

/-- Bytes A7 sets Y_b = m' - f in DEAL b and makes value rY_b + g the sum of k^g a_k over row r. This function gives the
dealing, the row and the place of value p of DEAL b at the yield Y. -/
def placeIn (b Y p : ℕ) : ℕ × ℕ × ℕ := (b, p / Y, p % Y)

/-- Bytes A7 takes the later values from DEAL 2 first and then from DEAL 3. DEAL 2 has L rows at the yield Y2, and DEAL 3
has the yield Y3. -/
def placeLater (L Y2 Y3 p : ℕ) : ℕ × ℕ × ℕ := if p < L * Y2 then placeIn 2 Y2 p else placeIn 3 Y3 (p - L * Y2)

/-- Bytes A7 lets a value of K take e values in turn. This function lists the places of the n values of a line from value
p on. -/
def inTurn (place : ℕ → ℕ × ℕ × ℕ) (p n : ℕ) : List (ℕ × ℕ × ℕ) := (List.range n).map fun i => place (p + i)

/-- The uniform value at a dealing, a row and a place. -/
def wireAt (q : ℕ × ℕ × ℕ) : Wire := .a q.1 q.2.1 q.2.2

/-- How the plan reads scalars and puts them together in `A`. -/
structure Ways (K A : Type) [CommRing K] [CommRing A] [Algebra K A] where
  /-- Reads the scalar of a uniform value. -/
  sc : A →ₗ[K] K
  /-- `basis e n` is X^n in the specification's K of degree e. Here K is F_q[X]/(X^e - 10), and a value of K is its e
  coefficients, X^0 first (bytes A1). -/
  basis : ℕ → ℕ → A
  /-- `unit n` is coordinate n of a chunk or an opening. -/
  unit : ℕ → A
  /-- The scalar 1/2. The specification takes the bit of an opened value as (1 + a/s)/2, with s the root of a^2. -/
  half : K
  /-- `slope w` is 1/(2s) for the opened value w of a·a, with s the root of w. -/
  slope : A → K

/-- The value in `A` of scalar n of a packed value. Way 0 is one scalar, and way 1 is a chunk. Way 2 + e is a value of the
specification's K of degree e. -/
def Ways.coeff (W : Ways K A) (k n : ℕ) : A :=
  if k = 0 then 1 else if k = 1 then W.unit n else W.basis (k - 2) n

/-- The field `Circ.pack` computes this value: the scalar of the uniform value at place n, times its value in `A` under
way k. -/
def Ways.pack (W : Ways K A) (k n : ℕ) : A →ₗ[K] A := W.sc.smulRight (W.coeff k n)

/-- The counts that bytes A7 to A9 read from the base. -/
structure Sizes (P A : Type) where
  /-- The degree of the specification's K in a session. -/
  e : Sid P A → ℕ
  /-- The count of attempts that rule X3 sets. -/
  B : ℕ
  /-- The count of an attempt's values (bytes A8). -/
  perAttempt : ℕ
  /-- The count of key generation's trit slots (bytes A9). -/
  slots : ℕ
  /-- The count of key generation's values ω (bytes A9). -/
  omegas : ℕ
  /-- The length of each chunk (bytes A9). -/
  clen : ℕ → ℕ
  /-- The count of bits of an opening (bytes A9). -/
  obits : ℕ
  /-- The count of spare bits (bytes A9). -/
  spares : ℕ
  /-- The count of steps `pre` in the plan's order. -/
  nsteps : Sid P A → ℕ
  /-- Marks the Multiply steps among the steps `pre`. -/
  isMul : Sid P A → ℕ → Bool
  /-- `len s τ k` is the L of step k in a session with τ attempts. L is the step's count of values when every attempt is
  live. -/
  len : Sid P A → ℕ → ℕ → ℕ

/-- A use of DEAL 1's values. -/
inductive Use1 where
  /-- Attempt r (bytes A8). -/
  | attemptNo (r : ℕ)
  /-- Key generation's trit slots and values ω (bytes A9). -/
  | head
  /-- The value v_g of chunk k (bytes A9). -/
  | coef (k g : ℕ)
  /-- The openings' bits (bytes A9). -/
  | bits
  /-- The value ν_i of step k (bytes A7). -/
  | nu (k i : ℕ)
  /-- Mask n of member j's proof at step k (bytes A7). -/
  | mask (k j n : ℕ)

/-- A use of the later values at step k (bytes A7). -/
inductive Use2 where
  /-- The zero z_i of v_g in column u at step k. -/
  | zero (k u g i : ℕ)
  /-- Member j's value μ_g at step k. -/
  | mu (k j g : ℕ)
  /-- Mask n of member j's proof at step k. -/
  | mask (k j n : ℕ)

/-- Bytes A7 sets the shapes of a DEAL 1 that rule D12 allows. Such a DEAL counts T to m dealers and holds statements of T
to m members, and the two counts may differ. This predicate holds for such a shape in a session whose committee has f
below t. The shape records the count of dealers minus f as `eta`. It records in `proved` whether the count of
statements is at most 3f. -/
def Allowed (s : Sid P A) (η : Shape) : Prop :=
  s.f < s.t ∧ ∃ x ∈ Finset.Icc s.t s.m ×ˢ Finset.Icc s.t s.m, η.eta = x.1 - s.f ∧ η.proved = decide (x.2 ≤ 3 * s.f)

instance (s : Sid P A) (η : Shape) : Decidable (Allowed s η) := by unfold Allowed; infer_instance

/-- Bytes A1 orders "each member" by position over the OPEN's list, and ranks and places count from 0. `rank s j` is
member j's index in `s.members`. -/
def rank (s : Sid P A) (j : ℕ) : ℕ := s.members.idxOf j

/-- The number k of a step `pre k`, and 0 for any other step. -/
def preNo : Step → ℕ
  | .pre k => k
  | _ => 0

namespace Sizes

variable (z : Sizes P A) (s : Sid P A)

/-- The count H_0 of bytes A9: two values for each trit slot plus the values ω in key generation, and 0 in any other
session. The specification gives 11,292 in key generation and 0 in resharing. -/
def h0 : ℕ := if s.hd.kind = .keygen then 2 * z.slots + z.omegas else 0

/-- The count V' of bytes A9: the values of the new output's chunks. The specification gives 2,828 in key generation and
1,280 in resharing. -/
def width : ℕ := before z.clen s.chunks'

/-- The count of the values a of the openings' bits, position by position as in a share, followed by the spares (bytes
A9). The specification has 8 spares. -/
def nbits : ℕ := s.n' * s.chunks' * z.obits + z.spares

/-- The circuit's own values (bytes A7, counted by bytes A8 and A9). In signing, τ attempts take `perAttempt` values each.
In other sessions the count is H_0, then d' times V', then the openings' bits. -/
def own (τ : ℕ) : ℕ := if s.hd.kind = .sign then τ * z.perAttempt else z.h0 s + s.d' * z.width s + z.nbits s

/-- The 2c_K + 4 masks of bytes A7, with c_K = lg(L) for the L of step k. -/
def masksK (τ k : ℕ) : ℕ := 2 * lg (z.len s τ k) + 4

/-- The count C = ⌈L/(f + 1)⌉ of bytes A7. -/
def cols (τ k : ℕ) : ℕ := cdiv (z.len s τ k) (s.f + 1)

/-- The count of a member's masks 0 to 2c_M + 3 (bytes A7), that is 2c_M + 4. Here c_C = lg(C) and c_M = c_C + lg(f + 1). -/
def masksM (τ k : ℕ) : ℕ := 2 * (lg (z.cols s τ k) + lg (s.f + 1)) + 4

/-- The block of step k in DEAL 1 (bytes A7). It holds ν_1 to ν_f once. If steps are proved, it then holds 2c_K + 4 masks
for each of the m members in turn. Each entry is a value of K and takes e values. A step that is not a Multiply step
has an empty block. -/
def size1 (τ : ℕ) (pr : Bool) (k : ℕ) : ℕ :=
  if z.isMul s k then (s.f + if pr then s.m * z.masksK s τ k else 0) * z.e s else 0

/-- The count need_1 of bytes A7: the circuit's own values plus the blocks of all steps in DEAL 1. -/
def need1 (τ : ℕ) (pr : Bool) : ℕ := z.own s τ + before (z.size1 s τ pr) (z.nsteps s)

/-- A member's values of K in the later block of step k (bytes A7): μ_0 to μ_f and its masks 0 to 2c_M + 3. -/
def perMember (τ k : ℕ) : ℕ := s.f + 1 + z.masksM s τ k

/-- The block of step k among the later values (bytes A7). It holds f^2 C zeros of one value each. Then, member by member,
it holds the member's values of K, which take e values each. A step that is not a Multiply step has an empty block. -/
def size2 (τ k : ℕ) : ℕ := if z.isMul s k then s.f * s.f * z.cols s τ k + s.m * z.perMember s τ k * z.e s else 0

/-- The first place of the value ι among the later values (bytes A7). It follows the blocks of all steps. -/
def saltAt (τ : ℕ) : ℕ := before (z.size2 s τ) (z.nsteps s)

/-- The count need_2 of bytes A7: the blocks of all steps among the later values, and then the e values of ι. The value ι
never opens, and a member hashes its point of it into each salt. The model draws salts as ideal bytes, so no act reads
ι. -/
def need2 (τ : ℕ) : ℕ := z.saltAt s τ + z.e s

/-- The count Λ_1 of bytes A7, which reads need_1 for proved steps. In signing it is the larger of ⌈need_1(B)/(m - f)⌉ and
⌈need_1(1)/(T - f)⌉. In other sessions it is ⌈need_1/(T - f)⌉. -/
def rows1 : ℕ :=
  if s.hd.kind = .sign then max (cdiv (z.need1 s z.B true) (s.m - s.f)) (cdiv (z.need1 s 1 true) (s.t - s.f))
  else cdiv (z.need1 s 0 true) (s.t - s.f)

/-- The most attempts whose need_1 fits in Λ_1 Y at the yield Y, with masks when steps are proved (bytes A7, rule X3). An
attempt owns at least one value, so the search stops above the count of values. -/
def most (Y : ℕ) (pr : Bool) : ℕ :=
  Nat.findGreatest (fun τ => z.need1 s τ pr ≤ z.rows1 s * Y) (z.rows1 s * Y + 1)

/-- The count τ of bytes A7: the largest count of attempts whose need_1 fits in Λ_1 Y_1, in the held DEAL 1's own mode. τ
has no cap at B. It is 0 outside signing and for a shape that rule D12 does not allow. -/
def tau (η : Shape) : ℕ := if s.hd.kind = .sign ∧ Allowed s η then z.most s η.eta η.proved else 0

/-- The count τ* of bytes A7: the largest τ over all pairs of counts that rule D12 allows. It is 0 outside signing. -/
def tauMax : ℕ :=
  if s.hd.kind = .sign then
    (Finset.Icc s.t s.m ×ˢ Finset.Icc s.t s.m).sup fun x => z.most s (x.1 - s.f) (decide (x.2 ≤ 3 * s.f))
  else 0

/-- The count Λ_2 = ⌈need_2/Y_1⌉ of bytes A7, with need_2 taken at the τ of the held DEAL 1. -/
def rows2 (y1 : Shape) : ℕ := cdiv (z.need2 s (z.tau s y1)) y1.eta

/-- The count Λ_3 of bytes A7. If Λ_2 Y_2 < need_2, then Λ_3 = ⌈(need_2 - Λ_2 Y_2)/(T - f)⌉, and Λ_3 is 0 otherwise. -/
def rows3 (y1 y2 : Shape) : ℕ := cdiv (z.need2 s (z.tau s y1) - z.rows2 s y1 * y2.eta) (s.t - s.f)

/-- The first value of each use in DEAL 1's line. Attempt r, counted from 0, owns the values from r times `perAttempt` on
(bytes A8). Value g of chunk k starts at H_0 + V'(g - 1) plus the lengths of the chunks before k, and the a of the
openings' bits come next (bytes A9). The circuit's own values come first (bytes A7). A block for each Multiply step
follows in step order: ν_1 to ν_f once, and then, if steps are proved, 2c_K + 4 masks for each member in turn, in the
order of bytes A3. -/
def start1 (τ : ℕ) (pr : Bool) : Use1 → ℕ
  | .attemptNo r => r * z.perAttempt
  | .head => 0
  | .coef k g => z.h0 s + (g - 1) * z.width s + before z.clen k
  | .bits => z.h0 s + s.d' * z.width s
  | .nu k i => z.own s τ + before (z.size1 s τ pr) k + (i - 1) * z.e s
  | .mask k j n => z.own s τ + before (z.size1 s τ pr) k + (s.f + (rank s j * z.masksK s τ k + n)) * z.e s

/-- The count of values of each use in DEAL 1's line. -/
def count1 : Use1 → ℕ
  | .attemptNo _ => z.perAttempt
  | .head => z.h0 s
  | .coef k _ => z.clen k
  | .bits => z.nbits s
  | .nu .. | .mask .. => z.e s

def Live1 (τ : ℕ) (pr : Bool) : Use1 → Prop
  | .attemptNo r => s.hd.kind = .sign ∧ r < τ
  | .head | .bits => s.hd.kind ≠ .sign
  | .coef k g => s.hd.kind ≠ .sign ∧ k < s.chunks' ∧ 1 ≤ g ∧ g ≤ s.d'
  | .nu k i => k < z.nsteps s ∧ z.isMul s k = true ∧ 1 ≤ i ∧ i ≤ s.f
  | .mask k j n => k < z.nsteps s ∧ z.isMul s k = true ∧ pr = true ∧ j ∈ s.members ∧ n < z.masksK s τ k

/-- The first value of each use in the later line, following bytes A7. Each Multiply step has a block, and the blocks
follow in step order. A step's block starts with its f^2 C zeros. The zero z_i of v_g in column u sits at place ((g -
1) f + i - 1) C + u within the block. Then, member by member, the block holds that member's μ_0 to μ_f and its masks 0
to 2c_M + 3, in the order of bytes A3. -/
def start2 (τ : ℕ) : Use2 → ℕ
  | .zero k u g i => before (z.size2 s τ) k + (((g - 1) * s.f + (i - 1)) * z.cols s τ k + u)
  | .mu k j g => before (z.size2 s τ) k + s.f * s.f * z.cols s τ k + (rank s j * z.perMember s τ k + g) * z.e s
  | .mask k j n =>
    before (z.size2 s τ) k + s.f * s.f * z.cols s τ k + (rank s j * z.perMember s τ k + (s.f + 1 + n)) * z.e s

/-- The count of values of each use in the later line: one for a zero and e for any other use. -/
def count2 : Use2 → ℕ
  | .zero .. => 1
  | _ => z.e s

def Live2 (τ : ℕ) : Use2 → Prop
  | .zero k u g i => k < z.nsteps s ∧ z.isMul s k = true ∧ u < z.cols s τ k ∧ 1 ≤ g ∧ g ≤ s.f ∧ 1 ≤ i ∧ i ≤ s.f
  | .mu k j g => k < z.nsteps s ∧ z.isMul s k = true ∧ j ∈ s.members ∧ g ≤ s.f
  | .mask k j n => k < z.nsteps s ∧ z.isMul s k = true ∧ j ∈ s.members ∧ n < z.masksM s τ k

/-- The places of a use's values under a DEAL 1 of the shape η. -/
def places1 (η : Shape) (u : Use1) : List (ℕ × ℕ × ℕ) :=
  inTurn (placeIn 1 η.eta) (z.start1 s (z.tau s η) η.proved u) (z.count1 s u)

/-- The placement rule for the second run under DEALs of the shapes `ys`. It applies `placeLater` to the rows that the
second run gives the first shape, and to the `eta` of the second and of the third shape in `ys`. -/
def later (ys : List Shape) : ℕ → ℕ × ℕ × ℕ :=
  placeLater (z.rows2 s (.first ys)) (Shape.first (ys.drop 1)).eta (Shape.first (ys.drop 2)).eta

/-- The places of the values of use `u` in the second run under DEALs of the shapes `ys`. The list holds `count2 s u`
places. They follow one another from `start2` under the placement rule `later`. -/
def places2 (ys : List Shape) (u : Use2) : List (ℕ × ℕ × ℕ) :=
  inTurn (z.later s ys) (z.start2 s (z.tau s (.first ys)) u) (z.count2 s u)

/-- The opened values that carry bits, after bytes A9: bit p is the p-th value a whose square is not 0. The function reads
the opened values of step `pre 0` from `vals`. In key generation it first skips the `slots` values for the trits, and
in resharing it skips none. It then takes the first `nbits` values, pairs each with its index among them, and keeps
the pairs whose value is not 0. In resharing, step 1 multiplies (a, a) for each bit. In key generation, step 1
multiplies (a, a) minus one for each trit slot and then (a, a) for each bit. -/
def kept [DecidableEq A] (vals : List (Step × List A)) : List (A × ℕ) :=
  (((valsAt vals (.pre 0)).drop (if s.hd.kind = .keygen then z.slots else 0)).take (z.nbits s)).zipIdx.filter
    fun w => w.1 ≠ 0

/-- The number of the bit at coordinate `y` of the opening of chunk `k` toward position `j`. The formula is ((j - 1) ·
`chunks'` + k) · `obits` + y. Bytes A9 let the bits run position by position, as in a share. -/
def bitNo (k j y : ℕ) : ℕ := ((j - 1) * s.chunks' + k) * z.obits + y

end Sizes

/-- The form for the opening of chunk `k` toward position `j`. The specification draws each opening as 3,584 bits.
Coordinate `y` is the bit (1 + a/s)/2 of its kept value a. Here s is the root whose wire the form reads, and the form
computes `half` plus `slope a` times that wire. A bit index past the kept values adds nothing to the linear part. In
that case `bitsPass` fails, and `mayRun` stops `.give`. -/
def bitsForm [DecidableEq A] (z : Sizes P A) (W : Ways K A) (s : Sid P A) (η : Shape) (vals : List (Step × List A))
    (k j : ℕ) : Form K A Wire where
  lin := ∑ y ∈ Finset.range z.obits, (((z.kept s vals)[z.bitNo s k j y]?).map fun w =>
    W.sc.smulRight (W.slope w.1 • W.unit y) ∘ₗ LinearMap.proj
      (wireAt (placeIn 1 η.eta (z.start1 s (z.tau s η) η.proved .bits + w.2)))).getD 0
  cst := ∑ y ∈ Finset.range z.obits, W.half • W.unit y

/-- The check that the opened values `vals` yield all the bits of the openings. Under the specification, resharing and key
generation have no result if a bit's a² is a non-residue or if there are fewer bits than the plan places. The check
passes if the kept values number at least `n' · chunks' · obits`. Each kept value a must also satisfy `slope a ^ 2 • a
= half ^ 2 • 1`, so that its root is 1/(2 `slope a`). -/
def bitsPass [DecidableEq A] (z : Sizes P A) (W : Ways K A) (s : Sid P A) (vals : List (Step × List A)) : Bool :=
  decide (s.n' * s.chunks' * z.obits ≤ (z.kept s vals).length) &&
    (z.kept s vals).all fun w => decide (W.slope w.1 ^ 2 • w.1 = W.half ^ 2 • 1)

/-- Whether step `st` may run, given the opened values `vals`. Under the specification, a member with no result starts no
later step of the section and no `.give`. In a signing session every step except `.give` runs, since signing has no
`.give`. In resharing and key generation, a step other than `.give` may run while step `pre 0` has no opened values.
Any step, `.give` included, may run once `bitsPass` holds. The base circuit keeps the rules of the specification on
attempts, slots and trits. -/
def mayRun [DecidableEq A] (z : Sizes P A) (W : Ways K A) (s : Sid P A) (vals : List (Step × List A)) (st : Step) :
    Bool :=
  if s.hd.kind = .sign then decide (st ≠ .give)
  else decide (st ≠ .give ∧ vals.lookup (.pre 0) = none) || bitsPass z W s vals

/-- The plan: the base circuit with the numbering of uniform values from bytes A7 and A9. It sets `rows`, `nattempts`,
`maxAttempts`, `nu`, `mu`, `zero`, `coef`, `bits`, `attemptWires` and `pack`. Bytes A7 size the plan only for a DEAL 1
that rule D12 allows. So `runs` lets a step run only under such a DEAL, only when `mayRun` allows it, and only when
the base allows it. All other fields come from `base`. -/
def circ [DecidableEq A] (z : Sizes P A) (W : Ways K A) (base : Circ K A P) : Circ K A P :=
  { base with
    rows := fun s prev => match prev with
      | [] => z.rows1 s
      | [y1] => z.rows2 s y1
      | [y1, y2] => z.rows3 s y1 y2
      | _ => 0
    nattempts := z.tau
    maxAttempts := z.tauMax
    runs := fun s η vals st => decide (Allowed s η) && mayRun z W s vals st && base.runs s η vals st
    nu := fun s η st i => .pk (2 + z.e s) (z.places1 s η (.nu (preNo st) i))
    mu := fun s ys st j g => .pk (2 + z.e s) (z.places2 s ys (.mu (preNo st) j g))
    zero := fun s ys st u g i => .pk 0 (z.places2 s ys (.zero (preNo st) u g i))
    coef := fun s η k g => .pk 1 (z.places1 s η (.coef k g))
    bits := bitsForm z W
    attemptWires := fun s η r => (z.places1 s η (.attemptNo r)).map wireAt
    pack := W.pack }

/-- Mask `n` of member `j`'s proof at step `pre k` in the first run, after rules K6 and P4. The mask is a value of K,
placed by `places1`. `Circ` has no field for it. -/
def mask1 (z : Sizes P A) (s : Sid P A) (η : Shape) (k j n : ℕ) : Wire := .pk (2 + z.e s) (z.places1 s η (.mask k j n))

/-- Mask `n` of member `j`'s proof at step `pre k` in the second run, after rules M2 and P4. The mask is a value of K,
placed by `places2` under DEALs of the shapes `ys`. `Circ` has no field for it. -/
def mask2 (z : Sizes P A) (s : Sid P A) (ys : List Shape) (k j n : ℕ) : Wire :=
  .pk (2 + z.e s) (z.places2 s ys (.mask k j n))

end Gyre.Async.Plan
