import Gyre.Async.Statement.Model.Base
import Gyre.Async.Statement.Model.Types
/-! # The parameters: constants, ideal functions, the proofs of box P and the circuit

This module defines the parameters of the model: the constants, the ideal functions, the forms of the proofs of box P,
and the circuits with their plan. The claims hold for all parameters that meet the premises `Good`. The streams, the
weights of rule D5, the forms of the proofs of box P, the circuits of the specification and the functions of FIPS 204
may be any functions with the stated interface.

Each of the following is one value of `A` here: a value of K (ν_i or μ_g), a vector v_k of a chunk, and an opening.
Rule X1 lets one value of K take e uniform values. Bytes A9 give each coordinate of v_k a uniform value of its own. A
plan may therefore pack such a value from several uniform values, across rows, places and dealings (`Wire.pk`). `Good`
states the single use that rule R11 demands for the uniform values that each such value reads. The module
Gyre.Async.Statement.Plan.Numbering writes the specification's numbering as such a plan.

`A` has 3,584 coordinates or more, one for each bit of an opening, sign included, since rule D1 deals openings there.
The specification reads the plan only on the fields that the rules form, since rule R3 drops all others. The
parameters are total functions. A plan with no step, attempt or row on other fields meets `Good` there; the model
argues this but does not prove it. -/

namespace Gyre.Async

/-- A value of the ideal arithmetic of the specification. It is one of three things: the uniform value `g` of row `r` of
dealing `b` (rule X1), chunk `c` of the values of the session's output (rule X2), or a packed value. By rule X1, one
value of K takes e uniform values. The packed value `pk k ps` reads the uniform values that `ps` names by dealing, row
and place, in the way `k` of the plan (`Circ.pack`). -/
inductive Wire where
  /-- Rule X1: the uniform value `g` of row `r` of dealing `b`. -/
  | a (b r g : ℕ)
  /-- Rule X2: chunk `c` of the values of the session's output. -/
  | key (c : ℕ)
  /-- A packed value in the way `k` of the plan. It reads the uniform values that `ps` names by dealing, row and place. -/
  | pk (k : ℕ) (ps : List (ℕ × ℕ × ℕ))
  deriving DecidableEq

/-- The support of a wire. For a packed value it is the list of uniform values that the packed value reads; for any other
wire it is the wire itself. -/
def Wire.supp : Wire → List Wire
  | .pk _ ps => ps.map fun p => .a p.1 p.2.1 p.2.2
  | w => [w]

/-- The supports of the two wires share a value. -/
def Wire.Meets (w w' : Wire) : Prop := ∃ v ∈ w.supp, v ∈ w'.supp

/-- A uniform value that the Multiply step `pre k` reads beside its products. `zero` is the value z_i that place g of
column `col` adds (rule M1). `mu` is the mask μ_g of member j (rule M1). `nu` is ν_i (rule K5). -/
inductive MulUse where
  | zero (k col g i : ℕ)
  | mu (k j g : ℕ)
  | nu (k i : ℕ)

/-- Rule R11 gives each uniform value one use. A use of a uniform value of DEAL 1 is attempt r (`attemptNo`), ν_i of step
`pre k` (rule K5), v_g of chunk k (`coef`), the blank output's values in key generation (`secret`), or the openings'
bits (`bits`). One use may span several steps. `unread` marks a wire that no use reads. -/
inductive Role where
  | attemptNo (r : ℕ)
  | nu (k i : ℕ)
  | coef (k g : ℕ)
  | secret
  | bits
  | unread

/-- An affine form in values named by `ι`: a `K`-linear part `lin` plus a constant `cst`. -/
structure Form (K A ι : Type) [CommRing K] [CommRing A] [Algebra K A] where
  /-- The `K`-linear part of the form. -/
  lin : (ι → A) →ₗ[K] A
  /-- The constant part of the form. -/
  cst : A

/-- The circuits of the specification and their plan. Most functions read the session, the shape η of DEAL 1, and the
taken values of the steps that they may read. The count B of rule X3 fixes Λ alone. Since `rows` gives Λ, the plan has
no field for B. -/
structure Circ (K A P : Type) [CommRing K] [CommRing A] [Algebra K A] where
  /-- Rule X3: the number of rows of the dealing that follows the DEALs of these shapes. For dealing 1 it is Λ. -/
  rows : Sid P A → List Shape → ℕ
  /-- The number of steps that read no MSG and no FIX. It is 0 if the rows cannot carry the circuit. -/
  npre : Sid P A → Shape → ℕ
  /-- Rule X3: the number of attempts of the session, as many as its values allow. -/
  nattempts : Sid P A → Shape → ℕ
  /-- The largest number of attempts in the plan. -/
  maxAttempts : Sid P A → ℕ
  /-- Box C: the size w of an attempt set, a constant from 1 to 4. -/
  attemptSet : ℕ
  /-- The way in which the step `pre k` opens its values. -/
  mode : Sid P A → Shape → ℕ → Mode
  /-- Rule R8: the steps whose taken values a step reads, together with the steps that fix its shape. -/
  reads : Sid P A → Shape → Step → List Step
  /-- The values that a step opens, as affine forms, for the steps `pre`, `w`, `psi` and `lam`. -/
  forms : Sid P A → Shape → Option ℕ → List (Step × List A) → Step → List (Form K A Wire)
  /-- The triples (x, y, l) of the step `pre k`, which form the step's list in box K. In the specification, a
  multiplication opens the value v = x y - l for shared x, y and l. -/
  prods : Sid P A → Shape → List (Step × List A) → ℕ → List (Form K A Wire × Form K A Wire × Form K A Wire)
  /-- Rule M1: the uniform value z_i for the value v_g of a column. Its arguments are the shapes of the DEALs that box M
  reads, the step, the column, g and i. -/
  zero : Sid P A → List Shape → Step → ℕ → ℕ → ℕ → Wire
  /-- Rule M1: the mask μ_g of prover j. Its arguments are the shapes of the DEALs that box M reads, the step, j and g. -/
  mu : Sid P A → List Shape → Step → ℕ → ℕ → Wire
  /-- Rule K5: the uniform value ν_i of K for a step, from the step and i. A step uses ν_1 to ν_f. -/
  nu : Sid P A → Shape → Step → ℕ → Wire
  /-- Whether the step runs on the values that it reads. It does not run once there is no result. -/
  runs : Sid P A → Shape → List (Step × List A) → Step → Bool
  /-- Box C: whether attempt `r` stays live after steps 1 to 5. It reads the taken values of the steps `pre`. -/
  live : Sid P A → Shape → List (Step × List A) → ℕ → Bool
  /-- Whether the values of step 6 void attempt `r`. -/
  voids : Sid P A → Shape → List (Step × List A) → ℕ → Bool
  /-- Step 7 of the signing circuit: whether attempt `r` is accepted on its opened values. -/
  accepts : Sid P A → Shape → List (Step × List A) → ℕ → Bool
  /-- Step 8 and rule R13: the signature that attempt `r` gives on the message, if any. -/
  result : Sid P A → Shape → ℕ → List (Step × List A) → ℕ → Option A
  /-- Rule R11: the uniform values that steps 6 to 8 of attempt `r` read. -/
  attemptWires : Sid P A → Shape → ℕ → List Wire
  /-- Chunk `c` of the values of the blank output in key generation. -/
  secret : Sid P A → Shape → List (Step × List A) → ℕ → Form K A Wire
  /-- Step 1 of key generation: the uniform vector v_g for chunk `k`, from `k` and `g`. -/
  coef : Sid P A → Shape → ℕ → ℕ → Wire
  /-- Step 1 of key generation: the bits of the opening of chunk `c` toward position `j` of the target. -/
  bits : Sid P A → Shape → List (Step × List A) → ℕ → ℕ → Form K A Wire
  /-- Step 4 of key generation: ω, as forms on the chunks of the blank output. -/
  omega : List (Form K A ℕ)
  /-- Step 4 of key generation: t = A s1 + s2, as forms on the chunks of the blank output. It is built from the values of ω. -/
  tee : List A → List (Form K A ℕ)
  /-- The pair (rho, t), from the values of the steps `rho` and `pub`. -/
  key : List A → List A → A × A
  /-- Rule X1: one value of K takes e uniform values. In the way `k`, a packed value is the sum of `pack k n` over its
  uniform values, each at its place `n` in the list. A plan that packs no value keeps the default 0. -/
  pack : ℕ → ℕ → A →ₗ[K] A := fun _ _ => 0

/-- The parameters of the model: constants, ideal functions, the forms of the proofs of box P, and the circuit. `Good`
asks nothing of the weights or of χ. Leaves that the weights fail to catch fall under a separate probability bound,
and separate premises state when χ hides Σ. -/
structure Ctx (K A P : Type) [CommRing K] [CommRing A] [Algebra K A] where
  /-- The inverses of the numbers that Lagrange weights need. -/
  I : Nodes K
  /-- The corrupt set, fixed in advance. -/
  cor : P → Bool
  /-- The session that stands for the line of a session. Two sessions lie in one line if `line` gives them the same value.
  In box L, a line is given by a sequencer, a kind, an output, a target and a tag. `Good` does not ask for this
  grouping, so the claims cover more groupings than the specification has. -/
  line : Sid P A → Sid P A
  /-- The number that stands for a DEAL's hash in its shape. It need not be injective, so equal shapes do not give equal
  DEALs, and the claims hold for every tag. -/
  dealTag : Stmts P A → ℕ
  /-- The number of masks of the proof of the dealing that follows the DEALs of these shapes. -/
  nmask : Sid P A → List Shape → ℕ
  /-- The pad of rule S1. Its arguments are the party (whose storage seed it uses), the sid, the target position, fresh
  bytes and the chunk. -/
  pad : P → Sid P A → ℕ → ℕ → ℕ → A × A
  /-- The stream of rule D2. Its arguments are the sid, b, i, l, k_l(0), and the use with its index. -/
  strm : Sid P A → ℕ → ℕ → ℕ → A → Use → A
  /-- The weight of column `u` from call 0 of rule D5. That call hashes the sid, i, the DEALs before, N and the roots of
  the positions. A value of `A` may hold many values of the specification, so the weight is a linear map that weighs
  them and adds them up. The default is a constant weight, which serves witnesses only. -/
  colW : Sid P A → ℕ → List Shape → List ℕ → List (List (Leaf P A)) → ℕ → A →ₗ[K] A := fun _ _ _ _ _ _ => .id
  /-- The weight of coefficient `g` from call 1 of rule D5. That call hashes the inputs of call 0 and the root of the
  totals. The default is the constant 1, which serves witnesses only. -/
  coefW : Sid P A → ℕ → List Shape → List ℕ → List (List (Leaf P A)) → ℕ → A := fun _ _ _ _ _ _ => 1
  /-- The matrix B1 of the commitment. -/
  b1 : A →ₗ[K] A
  /-- The matrix B2 of the commitment. -/
  b2 : A →ₗ[K] A
  /-- Rule D5: the masked values of an honest dealer's proof. Its arguments are the sid, i, the DEALs before, N, the roots
  and the values at 0. -/
  masked : Sid P A → ℕ → List Shape → List ℕ → List (List (Leaf P A)) → (Val → A) → List A
  /-- Rule D5: the affine forms of F′, G′ and S′, from the inputs of `masked` and the masked values, through the challenges. -/
  forms : Sid P A → ℕ → List Shape → List ℕ → List (List (Leaf P A)) → List A → ℕ → Form K A Val
  /-- Rule K4: the weight w_v from the call on the digest. -/
  digestW : Digest P A → ℕ → A
  /-- The masked values of the proof of rule K6, from the digest and U_j. It plays the role that `masked` plays for rule D5. -/
  chkMasked : Sid P A → Shape → Pub P A → Step → ℕ → Digest P A → A → (Wire → A) → List A
  /-- The affine forms of the proof of rule K6. It plays the role that `forms` plays for rule D5. -/
  chkForms : Sid P A → Shape → Pub P A → Step → ℕ → Proof P A → ℕ → Form K A Wire
  /-- Rule M2: the weight of a column from call 0. That call hashes the DEALs that the step reads, the step, j and the
  hashes of the vectors. -/
  weight : Sid P A → List (Stmts P A) → Step → ℕ → List (List A × ℕ) → ℕ → A
  /-- The masked values of the proof of rule M2. It plays the role that `masked` plays for rule D5. -/
  mulMasked : Sid P A → List Shape → Pub P A → Step → ℕ → List (List A × ℕ) → List A → (Wire → A) → List A
  /-- The affine forms of the proof of rule M2. It plays the role that `forms` plays for rule D5. -/
  mulForms : Sid P A → List Shape → Pub P A → Step → ℕ → Proof P A → ℕ → Form K A Wire
  /-- The circuits and their plan. -/
  circ : Circ K A P

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A]

/-- The value of a form: its linear part applied to `x`, plus its constant. -/
def Form.ev {ι : Type} (φ : Form K A ι) (x : ι → A) : A := φ.lin x + φ.cst

/-- The form reads only the uniform values whose use under `role` is ρ. It may also read the output's values (the `key`
wires). -/
def Form.Serves (φ : Form K A Wire) (role : Wire → Role) (ρ : Role) : Prop :=
  ∀ x y : Wire → A, (∀ k, x (.key k) = y (.key k)) → (∀ w, role w = ρ → x w = y w) → φ.lin x = φ.lin y

/-- A use that the circuits of the specification read through the steps `pre`. Every use counts except ν_i (`nu`), v_g
(`coef`) and `unread`. -/
def Role.InCircuit : Role → Prop
  | .nu .. | .coef .. | .unread => False
  | _ => True

/-- Rule R11 on packed values. If a packed value has a use, then each uniform value that it reads has that same use. -/
def Role.OnPacks (role : Wire → Role) : Prop :=
  ∀ k ps, role (.pk k ps) ≠ .unread → ∀ v ∈ (Wire.pk k ps).supp, role v = role (.pk k ps)

/-- Rule R8: the decision that a step reads besides its DEALs. The steps `w`, `psi` and `lam` read a MSG, the steps
`coms`, `rho` and `pub` read a FIX, and all other steps read neither. -/
def Step.needs : Step → Option Need
  | .w _ | .psi _ | .lam _ => some .msg
  | .coms | .rho | .pub => some .fix
  | _ => none

/-- An order on steps in which each step reads only lower steps. The steps of an attempt lie above the steps of earlier
attempts. -/
def Step.rank (m : ℕ) : Step → ℕ
  | .pre k => k
  | .give | .coms | .rho => m
  | .pub => m + 1
  | .w r => m + 3 * r
  | .psi r => m + 3 * r + 1
  | .lam r => m + 3 * r + 2

/-- Rule O1: cuts the values of a step into columns v_0 to v_f, filling the last column with zeros. -/
def colsOf (f : ℕ) (xs : List A) : List (List A) :=
  (List.range ((xs.length + f) / (f + 1))).map fun k => (List.range (f + 1)).map fun g => xs.getD (k * (f + 1) + g) 0

/-- The sum of k^g v_g over a column. -/
def evalCol (col : List A) (k : ℕ) : A := (col.zipIdx.map fun x => (k : A) ^ x.2 * x.1).sum

/-- Rule O1: the vector toward member `k`, with one entry for each column. -/
def kingVec (f : ℕ) (xs : List A) (k : ℕ) : List A := (colsOf f xs).map fun col => evalCol col k

/-- The values of a step together with the zeros that fill its last column. -/
def padded (f : ℕ) (xs : List A) : List A := (colsOf f xs).flatten

/-- The taken values of a step in a list of steps. The list is empty if the step is absent. -/
def valsAt (vals : List (Step × List A)) (st : Step) : List A := (vals.lookup st).getD []

/-- The sum of the entries of `xs`, where the entry at place `k` carries the weight `w k`. -/
def weighted (w : ℕ → A) (xs : List A) : A := (xs.zipIdx.map fun x => w x.2 * x.1).sum

/-- Rule X3: the values of DEAL 1 serve the circuit and box K. This function keeps the wires of DEAL 1 and of the output.
It sets to 0 the values of later dealings and each packed value that reads one of them. By rule R11, the two runs of a
step share their inputs x, y and l. -/
def onFirst (x : Wire → A) : Wire → A
  | .a b r g => if b = 1 then x (.a b r g) else 0
  | .key c => x (.key c)
  | .pk k ps => if ∀ p ∈ ps, p.1 = 1 then x (.pk k ps) else 0

namespace Ctx

variable (c : Ctx K A P)

/-- The commitment of the specification: Com(m; r) = (B1 r, B2 r + m). -/
def com (x : A × A) : A × A := (c.b1 x.2, c.b2 x.2 + x.1)

/-- Whether position `j` of the session's committee exists and its party is honest. -/
def honest (s : Sid P A) (j : ℕ) : Bool := (s.party j).any fun p => !c.cor p

/-- The session's target committee has a party at position j, and that party is honest. -/
def honest' (s : Sid P A) (j : ℕ) : Bool := (s.party' j).any fun p => !c.cor p

/-- Rule D5: whether the dealing that follows the DEALs of these shapes has a proof. Only dealing 1 of a session with
chunks has one. A dealing with no share has c = 0 and no proof. -/
def _root_.Gyre.Async.Sid.proves (s : Sid P A) (prev : List Shape) : Bool := prev.isEmpty && decide (s.chunks ≠ 0)

/-- Rule D1: the mask χ of K that each dealing holds. It comes after the masks of the proof. -/
def chi (s : Sid P A) (prev : List Shape) : Val := .mask (c.nmask s prev)

/-- Rule D1: the values that a member deals after the DEALs of the shapes `prev`. The list holds the rows, each one
uniform value, then the shares and the openings of the chunks for dealing 1 only, then the masks of the proof followed
by χ. The order serves only the model's lists of points and items. `parts` cuts these values apart for the columns of
rule D4. -/
def layout (s : Sid P A) (prev : List Shape) : List Val :=
  (List.range (c.circ.rows s prev)).map .a ++
    (if prev = [] then (List.range s.chunks).map .share ++ (List.range s.chunks).map .opn else []) ++
    (List.range (c.nmask s prev + 1)).map .mask

/-- Rule D4: the three parts of the dealt values that are cut apart into columns. The first part is χ alone, since column
0 over K holds χ and then f zeros. The second is the rows with the masks of the proof. The third is the shares with
the openings, for dealing 1 only. -/
def parts (s : Sid P A) (prev : List Shape) : List (List Val) :=
  [[c.chi s prev], (List.range (c.circ.rows s prev)).map .a ++ (List.range (c.nmask s prev)).map .mask,
    if prev = [] then (List.range s.chunks).map .share ++ (List.range s.chunks).map .opn else []]

/-- Rule D4: the columns of `f + 1` values, filled with zeros, of the parts `c.parts s prev`. The function cuts each part
into columns of `f + 1` values. A filler place past the end of a part is `none`. -/
def cols (s : Sid P A) (prev : List Shape) : List (List (Option Val)) :=
  (c.parts s prev).flatMap fun vs => (List.range ((vs.length + s.f) / (s.f + 1))).map fun k =>
    (List.range (s.f + 1)).map fun g => vs[k * (s.f + 1) + g]?

/-- Rule X3: box M reads the DEALs of these shapes. If DEAL 2 yields fewer values than box M needs, each member that holds
it deals dealing 3. The row count of dealing 3 (Λ_3 of bytes A7) gives the rest at yield T − f. So dealing 3 exists
exactly if it has rows. -/
def readsM (s : Sid P A) (ys : List Shape) : Bool :=
  decide (ys.length = if c.circ.rows s (ys.take 2) = 0 then 2 else 3)

/-- The number of attempt sets that a member may run in session `s`. It is the ceiling of `c.circ.maxAttempts s` divided
by the size `c.circ.attemptSet` of an attempt set. By the specification, a member skips an attempt set j above this
number. -/
def maxAttemptSets (s : Sid P A) : ℕ := (c.circ.maxAttempts s + c.circ.attemptSet - 1) / c.circ.attemptSet

/-- The steps that open values in session `s` with shape `η`. The list starts with the steps `pre k` for `k < c.circ.npre
s η`, and the kind of the session fixes the rest. A signing session adds the steps `w r`, `psi r` and `lam r` for each
attempt `r < c.circ.nattempts s η`. A resharing adds `coms`, and it also adds `rho` and `pub` if it starts from a
blank output. A key generation adds `coms`. By the specification, a key generation runs steps 1 to 3 toward a blank
output. From a blank output, step 3 also opens ω and a last step opens t. -/
def steps (s : Sid P A) (η : Shape) : List Step :=
  (List.range (c.circ.npre s η)).map .pre ++
    match s.hd.kind with
    | .sign => (List.range (c.circ.nattempts s η)).flatMap fun r => [.w r, .psi r, .lam r]
    | .reshare => if s.fromBlank then [.coms, .rho, .pub] else [.coms]
    | .keygen => [.coms]

/-- The way in which a step opens its values. A step `pre k` takes the mode `c.circ.mode s η k`. The steps `w r` and `lam
r` show their values (mode `.shw`), and all other steps open them (mode `.opn`). In the specification, a signing
attempt shows E − 1, opens ψ and ψ′, and shows m + 288 for the mask m. The steps of a key generation or resharing open
the values after FIX. No Multiply follows MSG or FIX in the plan's order. -/
def mode (s : Sid P A) (η : Shape) : Step → Mode
  | .pre k => c.circ.mode s η k
  | .w _ | .lam _ => .shw
  | _ => .opn

/-- The values of the step `pre k` on the wires `x`, given the values `vals` of the steps that it reads. The step reads
only the values of DEAL 1 and of the output (`onFirst x`). In a Multiply step (mode `.mul`), each value is `a * b - l`
for a triple of forms from `c.circ.prods`. In any other step, the values are those of the forms `c.circ.forms`. On the
true wires, these are the values that the step opens. On a member's points, they are the member's points, and in
Multiply they have degree 2f. -/
def preVals (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (k : ℕ) (x : Wire → A) : List A :=
  if c.circ.mode s η k = .mul then
    (c.circ.prods s η vals k).map fun p => p.1.ev (onFirst x) * p.2.1.ev (onFirst x) - p.2.2.ev (onFirst x)
  else (c.circ.forms s η none vals (.pre k)).map fun φ => φ.ev (onFirst x)

/-- Rule K5: member j's point U_j of the sum of w_v (x y − l), plus the sum of j^i ν_i for i = 1 to f. The function
weights j's points `xs` of the step's list with the weights `c.digestW dg` of the digest `dg`. It reads each ν_i from
j's points `x` on the wire `c.circ.nu s η st i`. -/
def chkPoint (s : Sid P A) (η : Shape) (st : Step) (j : ℕ) (dg : Digest P A) (xs : List A) (x : Wire → A) : A :=
  weighted (c.digestW dg) xs + ((List.range' 1 s.f).map fun i => (j : A) ^ i * x (c.circ.nu s η st i)).sum

/-- Rules K5 and K6: the check of member `j` on the point `u`. The check holds the digest `dg` and the single value `u`.
If the shape `η` is proved, it also holds the masked proof `c.chkMasked`, so the check is then also j's proof.
Otherwise its proof part is empty. -/
def mkCheck (s : Sid P A) (η : Shape) (pub : Pub P A) (st : Step) (j : ℕ) (dg : Digest P A) (u : A) (x : Wire → A) :
    Proof P A :=
  ⟨some dg, [], [u], if η.proved then c.chkMasked s η pub st j dg u x else []⟩

/-- Rules K6 and P3: the values of F′, G′ and S′ of the proof `pf` in member j's check, on the points `x`. -/
def chkEnds (s : Sid P A) (η : Shape) (pub : Pub P A) (st : Step) (j : ℕ) (pf : Proof P A) (x : Wire → A) : List A :=
  (List.range 3).map fun k => (c.chkForms s η pub st j pf k).ev x

/-- Rule M1: the columns of member j's points `xs`, with their zeros. Member j adds a sum to its point of each v_g with g
≥ 1, fillers included. The sum is that of j^i z_i for i = 1 to f, on f uniform values z_i for that v_g, read from the
wires `c.circ.zero`. The value at g = 0 of each column stays as it is. -/
def mulCols (s : Sid P A) (ys : List Shape) (st : Step) (j : ℕ) (xs : List A) (x : Wire → A) : List (List A) :=
  (colsOf s.f xs).zipIdx.map fun col => col.1.zipIdx.map fun v =>
    if v.2 = 0 then v.1 else v.1 + ((List.range' 1 s.f).map fun i =>
      (j : A) ^ i * x (c.circ.zero s ys st col.2 v.2 i)).sum

/-- Rule M1: prover j's points of its own uniform masks μ_0 to μ_f. Each mask is one value of `A`, read from the wire
`c.circ.mu s ys st j g`. -/
def mulMasks (s : Sid P A) (ys : List Shape) (st : Step) (j : ℕ) (x : Wire → A) : List A :=
  (List.range (s.f + 1)).map fun g => x (c.circ.mu s ys st j g)

/-- Rule M1: the vector for king `k` from the columns `cols` and the masks `ms`. For each column, the vector holds its
point of the sum of k^g v_g. After these, it holds its point of the sum of k^g μ_g. -/
def vecFor (cols : List (List A)) (ms : List A) (k : ℕ) : List A := (cols.map fun col => evalCol col k) ++ [evalCol ms k]

/-- Rule M2: the proof of prover j on the columns `cols`, the masks `ms` and its points `x`. The fresh bytes `salts` give
one salt for each position. U_g is j's point of μ_g plus the weighted sum of its points of v_g, with the weights from
`c.weight`. Rule M2 hashes a vector for each member. The model hashes one for each position in `s.positions`, and no
test reads the place of a position that holds no member. -/
def mkProof (s : Sid P A) (ys : List Shape) (pub : Pub P A) (st : Step) (j : ℕ) (cols : List (List A)) (ms : List A)
    (x : Wire → A) (salts : List ℕ) : Proof P A :=
  let hashes := s.positions.map fun k => (vecFor cols ms k, salts.getD (k - 1) 0)
  let ts := (List.range (s.f + 1)).map fun g =>
    ms.getD g 0 + weighted (c.weight s pub.deals st j hashes) (cols.map fun col => col.getD g 0)
  ⟨none, hashes, ts, c.mulMasked s ys pub st j hashes ts x⟩

/-- Rules M2 and P3: the values of F′, G′ and S′ of prover j's proof `pf`, on the points `x`. -/
def endVals (s : Sid P A) (ys : List Shape) (pub : Pub P A) (st : Step) (j : ℕ) (pf : Proof P A) (x : Wire → A) :
    List A :=
  (List.range 3).map fun k => (c.mulForms s ys pub st j pf k).ev x

/-- Rule P3: the ends meet if F' G' = S' at the place. The three values F', G', S' come from the list in that order, and a
missing value counts as 0. -/
def endsMeet (e : List A) : Prop := e.getD 0 0 * e.getD 1 0 = e.getD 2 0

/-- The commitment to chunk `k` of position `i` in the session's output. It is `none` if the session has no output or the
output has no such commitment. -/
def comOf (s : Sid P A) (i k : ℕ) : Option (A × A) := s.out.bind fun o => (o.body.coms[i - 1]?).bind (·[k]?)

/-- Rule D5: the claims hold on the values x of dealer i. In dealing 1 (empty `prev`), each opening is binary. Each chunk
with its opening gives the output's commitment at position i. -/
def Claims (s : Sid P A) (i : ℕ) (prev : List Shape) (x : Val → A) : Prop :=
  prev = [] → ∀ k < s.chunks, x (.opn k) * x (.opn k) = x (.opn k) ∧ comOf s i k = some (c.com (x (.share k), x (.opn k)))

/-- The values `xs` are those of a step that reads no MSG and no FIX, on the wires `x`. The relation follows the steps
`pre k` down through the steps that they read. -/
inductive PreOn (s : Sid P A) (η : Shape) (x : Wire → A) : Step → List A → Prop where
  /-- The step `pre k` has the values `xs` under three conditions. The steps that it reads, as listed by `c.circ.reads`,
  carry the values `vals`. Each of these steps has its values in the relation. The list `xs` is `c.preVals s η vals k
  x`, padded by `padded s.f`. -/
  | pre {k vals xs} : vals.map (·.1) = c.circ.reads s η (.pre k) → (∀ y ∈ vals, PreOn s η x y.1 y.2) →
      xs = padded s.f (c.preVals s η vals k x) → PreOn s η x (.pre k) xs

/-- The committee `r` has the form that the specification sets. Its parties are distinct, and its size N = `r.n` lies
between 3 and 128. The bound f = `r.f` and the threshold T = `r.t` satisfy f ≥ 1 and 2f + 1 ≤ T ≤ N. Twice N is at
most `c.I.N`, and at most f of the parties are corrupt. The bound by `c.I.N` gives the inverses that Lagrange weights
on the positions need. -/
def committeeOk [DecidableEq P] (r : Committee P) : Bool :=
  decide r.ps.Nodup && decide (3 ≤ r.n ∧ r.n ≤ 128) && decide (1 ≤ r.f ∧ 2 * r.f + 1 ≤ r.t ∧ r.t ≤ r.n) &&
    decide (2 * r.n ≤ c.I.N) && decide ((r.ps.filter c.cor).length ≤ r.f)

/-- Step `pre k` is a Multiply of the session that runs on the taken values `vals`. The list of shapes is nonempty. Each
DEAL yields at least T − f values per row, as each valid DEAL does (rules D12, X1). -/
def MulOn (s : Sid P A) (ys : List Shape) (vals : List (Step × List A)) (k : ℕ) : Prop :=
  k < c.circ.npre s (.first ys) ∧ c.circ.mode s (.first ys) k = .mul ∧ c.circ.runs s (.first ys) vals (.pre k) = true ∧
    ys ≠ [] ∧ ∀ y ∈ ys, s.t - s.f ≤ y.eta

/-- The use lies in such a Multiply. It is one of three kinds: a zero z_i of a place g of one of the Multiply's columns,
with i and g from 1 to f; a mask μ_0 to μ_f of one of its members; or a value ν_1 to ν_f. Zeros and masks require
DEALs that box M reads. -/
def UseIn (s : Sid P A) (ys : List Shape) (vals : List (Step × List A)) : MulUse → Prop
  | .zero k col g i => c.MulOn s ys vals k ∧ c.readsM s ys = true ∧
      col < ((c.circ.prods s (.first ys) vals k).length + s.f) / (s.f + 1) ∧ 1 ≤ g ∧ g ≤ s.f ∧ 1 ≤ i ∧ i ≤ s.f
  | .mu k j g => c.MulOn s ys vals k ∧ c.readsM s ys = true ∧ j ∈ s.members ∧ g ≤ s.f
  | .nu k i => c.MulOn s ys vals k ∧ 1 ≤ i ∧ i ≤ s.f

/-- The uniform value that a use names. -/
def useWire (s : Sid P A) (ys : List Shape) : MulUse → Wire
  | .zero k col g i => c.circ.zero s ys (.pre k) col g i
  | .mu k j g => c.circ.mu s ys (.pre k) j g
  | .nu k i => c.circ.nu s (.first ys) (.pre k) i

/-- Rule X3: the dealing b whose values a use takes. DEAL 1's values serve the circuit and box K, so ν_i comes from
dealing 1. Later values serve box M, so zeros and masks come from dealing 2 or later. -/
def UseFrom : MulUse → ℕ → Prop
  | .nu .., b => b = 1
  | _, b => 2 ≤ b

/-- Rule X1: the wire is a uniform value of dealing b that the DEALs of these shapes give. Its row is a row of that
dealing, and its place lies below that DEAL's yield. -/
def InRows (s : Sid P A) (ys : List Shape) (b : ℕ) (w : Wire) : Prop :=
  ∃ r g y, w = .a b r g ∧ 1 ≤ b ∧ ys[b - 1]? = some y ∧ r < c.circ.rows s (ys.take (b - 1)) ∧ g < y.eta

/-- Step 1 of the key generation in the specification: the wire of the uniform value v_g for chunk `k` of the new output. -/
def coefWire (s : Sid P A) (η : Shape) (k g : ℕ) : Wire := c.circ.coef s η k g

/-- The values of all wires, computed from the uniform values and chunks x. A packed value is the sum over its support,
with each value placed by `pack`. -/
def fill (x : Wire → A) : Wire → A
  | .pk k ps => (ps.zipIdx.map fun p => c.circ.pack k p.2 (x (.a p.1.1 p.1.2.1 p.1.2.2))).sum
  | w => x w

/-- The wire takes each value of M from its own support. A linear map gives, for each value of M, values on the support
and 0 on every other wire, under which the wire has that value. So a uniform support hides the values of M. One
uniform value is onto all of A. -/
def Onto (w : Wire) (M : Set A) : Prop :=
  ∃ σ : A →ₗ[K] (Wire → A), (∀ a, ∀ v ∉ w.supp, σ a v = 0) ∧ ∀ a ∈ M, c.fill (σ a) w = a

/-- The wire reads only uniform values of the dealings that `ok` names. Each of them lies inside the rows and yield of its
dealing (rule X1). The wire is also onto the values M that it hides. -/
def Takes (s : Sid P A) (ys : List Shape) (ok : ℕ → Prop) (w : Wire) (M : Set A) : Prop :=
  (∀ v ∈ w.supp, ∃ b, ok b ∧ c.InRows s ys b v) ∧ c.Onto w M

/-- The values that step `pre k` can give, on any wires. -/
def listVals (s : Sid P A) (η : Shape) (vals : List (Step × List A)) (k : ℕ) : Set A :=
  {v | ∃ x, v ∈ c.preVals s η vals k x}

/-- The values that a use hides. Rule M1 adds zeros to values of the step's list. Rules K5 and M2 add ν_i and μ_g to
weighted sums, so these hide each product of a weight and a list value. Rule K4 hashes the session id, so ν_i meets
only its own session's digest weights. -/
def hidden (s : Sid P A) (ys : List Shape) (vals : List (Step × List A)) : MulUse → Set A
  | .zero k .. => c.listVals s (.first ys) vals k
  | .mu k j _ => {a | ∃ ds hs q, ∃ v ∈ c.listVals s (.first ys) vals k, a = c.weight s ds (.pre k) j hs q * v}
  | .nu k _ => {a | ∃ dg q, dg.sid = s ∧ ∃ v ∈ c.listVals s (.first ys) vals k, a = c.digestW dg q * v}

/-- The values that chunk k of a blank output can have, in any key generation. Each v_g of chunk k hides them. This holds
in key generation and in each resharing, whose new values are those of chunk 0. -/
def chunkVals (k : ℕ) : Set A :=
  {a | ∃ s η vals x, s.hd.kind = .keygen ∧ a = (c.circ.secret s η vals k).ev (onFirst x)}

/-- Rule R11 for DEAL 1's uniform values, under step values V: `role` gives each value one use. Wires of signing attempt r
have use r. In each running step `pre`, every form or product reads one circuit use, and ν_i keeps its use. Where Give
runs, v_g keeps its use, and new key-generation values and opening bits read only their own use. `Role.OnPacks` holds. -/
def OneUse (s : Sid P A) (η : Shape) (V : Step → List A) (role : Wire → Role) : Prop :=
  let vals := fun st => (c.circ.reads s η st).map fun u => (u, V u)
  (s.hd.kind = .sign → ∀ r < c.circ.nattempts s η, ∀ w ∈ c.circ.attemptWires s η r, role w = .attemptNo r) ∧
  (∀ k < c.circ.npre s η, c.circ.runs s η (vals (.pre k)) (.pre k) = true →
    if c.circ.mode s η k = .mul then
      (∀ i ∈ List.range' 1 s.f, role (c.circ.nu s η (.pre k) i) = .nu k i) ∧
        ∀ p ∈ c.circ.prods s η (vals (.pre k)) k, ∃ ρ : Role, ρ.InCircuit ∧
          p.1.Serves role ρ ∧ p.2.1.Serves role ρ ∧ p.2.2.Serves role ρ
    else ∀ φ ∈ c.circ.forms s η none (vals (.pre k)) (.pre k), ∃ ρ : Role, ρ.InCircuit ∧ φ.Serves role ρ) ∧
  (s.hd.kind ≠ .sign → c.circ.runs s η (vals .give) .give = true → ∀ k < s.chunks',
    (∀ g ∈ List.range' 1 s.d', role (c.coefWire s η k g) = .coef k g) ∧
    (s.hd.kind = .keygen → (c.circ.secret s η (vals .give) k).Serves role .secret) ∧
    ∀ j ∈ s.positions', (c.circ.bits s η (vals .give) k j).Serves role .bits) ∧
  Role.OnPacks role

/-- The premises on the parameters. `binds` says B1 sends no two binary openings to one value. `complete`, `chkComplete`
and `mulComplete` say honest proofs pass. `forms_dealt` says the forms read dealt values alone. The fresh, attempt and
`oneUse` fields state rule R11 on one use of uniform values. `attempts_max` bounds the attempts of a session. -/
structure Good : Prop where
  binds : ∀ r r' : A, r * r = r → r' * r' = r' → c.b1 r = c.b1 r' → r = r'
  complete : ∀ s i prev N roots x, c.Claims s i prev x →
    (c.forms s i prev N roots (c.masked s i prev N roots x) 0).ev x *
        (c.forms s i prev N roots (c.masked s i prev N roots x) 1).ev x =
      (c.forms s i prev N roots (c.masked s i prev N roots x) 2).ev x
  forms_dealt : ∀ s i prev N roots ms k (x y : Val → A), (∀ v ∈ c.layout s prev, x v = y v) →
    (c.forms s i prev N roots ms k).lin x = (c.forms s i prev N roots ms k).lin y
  chkComplete : ∀ s η (pub : Pub P A) k j dg x, c.circ.mode s η k = .mul → η.proved = true →
    endsMeet (c.chkEnds s η pub (.pre k) j (c.mkCheck s η pub (.pre k) j dg
      (c.chkPoint s η (.pre k) j dg (c.preVals s η pub.vals k x) x) x) x)
  mulComplete : ∀ s ys (pub : Pub P A) k j x salts, c.circ.mode s (.first ys) k = .mul →
    endsMeet (c.endVals s ys pub (.pre k) j (c.mkProof s ys pub (.pre k) j
      (c.mulCols s ys (.pre k) j (c.preVals s (.first ys) pub.vals k x) x) (c.mulMasks s ys (.pre k) j x) x salts) x)
  mulFresh : ∀ s ys vals vals' u u', c.UseIn s ys vals u → c.UseIn s ys vals' u' →
    c.Takes s ys (UseFrom u) (c.useWire s ys u) (c.hidden s ys vals u) ∧
      ((c.useWire s ys u).Meets (c.useWire s ys u') → u = u')
  attemptIn : ∀ s η r, r < c.circ.nattempts s η → ∀ w ∈ c.circ.attemptWires s η r, c.InRows s [η] 1 w
  attemptFresh : ∀ s η r r', r ≠ r' → ∀ w ∈ c.circ.attemptWires s η r, w ∉ c.circ.attemptWires s η r'
  attemptOnly : ∀ s η m vals st r (x y : Wire → A), st.attemptNo = some r → (∀ k, x (.key k) = y (.key k)) →
    (∀ w ∈ c.circ.attemptWires s η r, x w = y w) → ∀ φ ∈ c.circ.forms s η m vals st, φ.lin x = φ.lin y
  coefFresh : ∀ s η vals, s.hd.kind ≠ .sign → c.circ.runs s η vals .give = true →
    ∀ k < s.chunks', ∀ g ∈ List.range' 1 s.d', c.Takes s [η] (· = 1) (c.coefWire s η k g) (c.chunkVals k) ∧
      ∀ k' < s.chunks', ∀ g' ∈ List.range' 1 s.d', (c.coefWire s η k g).Meets (c.coefWire s η k' g') → k = k' ∧ g = g'
  oneUse : ∀ s η V, ∃ role, c.OneUse s η V role
  reads_lower : ∀ s η st, ∀ r ∈ c.circ.reads s η st,
    r ∈ c.steps s η ∧ r.rank (c.circ.npre s η) < st.rank (c.circ.npre s η) ∧ (r.needs = none ∨ r.needs = st.needs)
  psi_reads : ∀ s η r, s.hd.kind = .sign → r < c.circ.nattempts s η →
    Step.w r ∈ c.circ.reads s η (.psi r) ∧ Step.psi r ∈ c.circ.reads s η (.lam r) ∧
      Step.w r ∈ c.circ.reads s η (.lam r)
  attempts_max : ∀ s η, c.circ.nattempts s η ≤ c.circ.maxAttempts s
  attemptSet_size : 1 ≤ c.circ.attemptSet ∧ c.circ.attemptSet ≤ 4
  pub_reads : ∀ s η, s.fromBlank = true → Step.rho ∈ c.circ.reads s η .pub
  coms_reads : ∀ s η, c.circ.reads s η .coms = c.circ.reads s η .give

variable {c}

theorem InRows.takes {s : Sid P A} {ys : List Shape} {ok : ℕ → Prop} {b : ℕ} {w : Wire} (h : c.InRows s ys b w)
    (hb : ok b) (M : Set A) : c.Takes s ys ok w M := by
  obtain ⟨r, g, y, rfl, hr⟩ := h
  refine ⟨fun v hv => ?_, LinearMap.single K (fun _ : Wire => A) (.a b r g), fun a v hv => ?_, fun a _ => ?_⟩
  · obtain rfl := List.mem_singleton.1 hv
    exact ⟨b, hb, r, g, y, rfl, hr⟩
  · exact Pi.single_eq_of_ne (M := fun _ : Wire => A) (fun e => hv (List.mem_singleton.2 e)) a
  · exact Pi.single_eq_same (M := fun _ : Wire => A) _ a

theorem InRows.eq_of_meets {s s' : Sid P A} {ys ys' : List Shape} {b b' : ℕ} {w w' : Wire} (h : c.InRows s ys b w)
    (h' : c.InRows s' ys' b' w') (hm : w.Meets w') : w = w' := by
  obtain ⟨r, g, y, rfl, -⟩ := h
  obtain ⟨r', g', y', rfl, -⟩ := h'
  obtain ⟨v, h1, h2⟩ := hm
  exact (List.mem_singleton.1 h1).symm.trans (List.mem_singleton.1 h2)

theorem mulFresh_of_wires (h : ∀ s ys vals vals' u u', c.UseIn s ys vals u → c.UseIn s ys vals' u' →
      (∃ b, UseFrom u b ∧ c.InRows s ys b (c.useWire s ys u)) ∧ (c.useWire s ys u = c.useWire s ys u' → u = u')) :
    ∀ s ys vals vals' u u', c.UseIn s ys vals u → c.UseIn s ys vals' u' →
      c.Takes s ys (UseFrom u) (c.useWire s ys u) (c.hidden s ys vals u) ∧
        ((c.useWire s ys u).Meets (c.useWire s ys u') → u = u') := fun s ys vals vals' u u' hu hu' => by
  obtain ⟨⟨b, hb, hw⟩, he⟩ := h s ys vals vals' u u' hu hu'
  obtain ⟨⟨b', -, hw'⟩, -⟩ := h s ys vals' vals' u' u' hu' hu'
  exact ⟨hw.takes hb _, fun hm => he (hw.eq_of_meets hw' hm)⟩

theorem coefFresh_of_wires (h : ∀ s η vals, s.hd.kind ≠ .sign → c.circ.runs s η vals .give = true →
      ∀ k < s.chunks', ∀ g ∈ List.range' 1 s.d', c.InRows s [η] 1 (c.coefWire s η k g) ∧
        ∀ k' < s.chunks', ∀ g' ∈ List.range' 1 s.d', c.coefWire s η k g = c.coefWire s η k' g' → k = k' ∧ g = g') :
    ∀ s η vals, s.hd.kind ≠ .sign → c.circ.runs s η vals .give = true →
      ∀ k < s.chunks', ∀ g ∈ List.range' 1 s.d', c.Takes s [η] (· = 1) (c.coefWire s η k g) (c.chunkVals k) ∧
        ∀ k' < s.chunks', ∀ g' ∈ List.range' 1 s.d', (c.coefWire s η k g).Meets (c.coefWire s η k' g') →
          k = k' ∧ g = g' := fun s η vals hk hr k h1 g h2 =>
  ⟨(h s η vals hk hr k h1 g h2).1.takes (ok := (· = 1)) rfl _, fun k' h1' g' h2' hm => (h s η vals hk hr k h1 g h2).2 k' h1' g' h2'
    ((h s η vals hk hr k h1 g h2).1.eq_of_meets (h s η vals hk hr k' h1' g' h2').1 hm)⟩

end Ctx

theorem Role.onPacks_of_unread {role : Wire → Role} (h : ∀ k ps, role (.pk k ps) = .unread) : Role.OnPacks role :=
  fun k ps hne => absurd (h k ps) hne

end Gyre.Async
