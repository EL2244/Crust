import Aggregate.Circuit.Statement.Fidelity.Joint
import Aggregate.Circuit.Statement.Fidelity.Value
import Aggregate.Inner.Statement.RingPinned
/-! # The start and ring check of the inner proof in the circuit: statements

This module lists the transcript steps that the inner verifier of the ring digest (section 1 of specs/two-layer-variants.md) takes
after the cap of O1: the claim on O1 (section 4 of specs/aggregate-inner-proof.md), the ring check with its key-table queries
(section 5), and the samples on O2 and O3, with the other steps of sections 6 to 9 passed in. It defines the words
absorbed before that cap and the condition that the bitmap words give the inner proof's bitmap. It maps the six claims
that leave an inner proof to the records of the fold of claims (section 8 of specs/aggregate-proof-system.md), and states when a list
of entries stacks the inner proof's six fixed tables as tables 8 to 13. Its statements say that, once the parameters
agree with the size class, the entries stack these tables and the parts for sections 6 to 9 force their own steps, the
rows of one inner proof in the circuit fix the claims that leave and make the inner verifier accept on these steps for
the statement that the words name, with the 27 message words or with the 7-word message digest. They also say that the
verifier's draws follow these steps
if those of the other parts
do. -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fields Aggregate.Iop.MessageClaim

open Finset hiding val
open Classical

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (σ : ℕ → K)

/-- The nine words of draw `i` in a run of `ChalF` draws, taken from the squeezed words `ws`. Each `ChalF` squeezes seven
words and then two, so draw `i` is words `9 * i` to `9 * i + 8`. -/
noncomputable def nine (ws : List K) (i : ℕ) : Fin 9 → K := wordVec 9 (ws.drop (9 * i))

/-- The step that reads `Both(a, b)`. It reads `5 * a` proof words for half 0, runs a `Boundary`, and then reads `5 * b`
words for half 1. It returns, for each half, word `w` of value `j`, with 0 past the words read. -/
noncomputable def readS (a b : ℕ) : Step K :=
  .msg (M := Read K a b) [.k (5 * a), .boundary, .k (5 * b)] fun ws =>
    (fun j w => ws.getD (5 * j + w) 0, fun j w => ws.getD (5 * a + 5 * j + w) 0)

/-- One round of the ring check. It reads `Both(a, b)`, grinds with `g` bits, and draws one `ChalF` as seven words and
then two. -/
noncomputable def roundS (g a b : ℕ) : List (Step K) := readS a b :: groundSteps X g [7, 2] (nine · 0)

/-- The first steps of the ring check in section 5 of specs/aggregate-inner-proof.md. A grind of `p.gW` bits precedes the draws of `wr`
and the `p.n` coordinates of `tf`. Then come the round on `quot` with `Both(256, 256)`, one round with `Both(3, 2)`
for each slot bit, and the round with `Both(18, 11)` that draws `phi`. -/
noncomputable def stepsA (p : Top.Pins) : List (Step K) :=
  groundSteps X p.gW (List.replicate (p.n + 1) [7, 2]).flatten
    (fun ws => (nine ws 0, fun i : Fin p.n => nine ws (i + 1))) ++ roundS X p.gR 256 256 ++
    ((List.range p.n).flatMap fun _ => roundS X p.gSlot 3 2) ++ roundS X p.gPhi 18 11

/-- These steps are the grind of `p.gReg` bits, then `p.queries` single-word draws for the queries to the key table, then
the ChalF draw of mq. Query j of family f takes the drawn word at offset j after the words of all larger families. The
draw yields each query's word as a number, together with the nine words of mq. -/
noncomputable def stepsQ (p : Top.Pins) : List (Step K) :=
  let t := p.queries
  groundSteps X p.gReg (List.replicate t 1 ++ [7, 2]) fun ws =>
    (fun q : Query t p.capLog => num X (ws.getD (t / 2 ^ (q.1.val + 1) * 2 ^ (q.1.val + 1) + q.2) 0),
      nine (ws.drop t) 0)

/-- The `p.n + 6` rounds on keys of the ring check, each with `Both(2, 2)`, a grind of `p.gRound` bits and one `ChalF`.
They run over bits 5 to 0 of `l`, then bits nu - 1 to 0 of the key. The last step reads `fs` and `us` with `Both(2,
2)`. -/
noncomputable def stepsR (p : Top.Pins) : List (Step K) :=
  ((List.range (p.n + 6)).flatMap fun _ => roundS X p.gRound 2 2) ++ [readS 2 2]

/-- The draw of a point of `n` elements of E_4 with `ChalE`, followed by the read of one element of E_4 as the claimed
value. This is the part of a sample that follows its cap. -/
noncomputable def stepsS (n : ℕ) : List (Step K) := [drawE X φ n (vec n), msgE X φ 1 false first]

/-- All steps of the inner verifier after the cap of `O1`. In order, they are the sample on `O1`, the ring check up to
`phi`, the cap of `O2` and its sample, the key-table queries, and the rounds on keys. The cap of `O3` and its sample
follow, then the given steps `sm`, `sl`, `sb` and `so` of the arithmetic table, link 1, the Boolean half and the
opening, and a final `Boundary`. -/
noncomputable def innerSteps (p : Top.Pins) (sm sl sb so : List (Step K)) : List (Step K) :=
  let w := p.logMsg + 6 + (p.kappa - 1)
  stepsS X φ (p.n + 13) ++ stepsA X p ++ [.cap 2 p.cap2] ++ stepsS X φ w ++
    stepsQ X p ++ stepsR X p ++ [.cap 3 p.cap3] ++ stepsS X φ w ++ sm ++ sl ++ sb ++ so ++
    [.skip [.boundary]]

/-- The numbers in the circuit's parameters `p` agree with those of the size class `c` and the statement `Z`. `front`
fixes the slot bits, query count, cap size, 512 columns, row word counts and tree steps of the key table. `nonces`
fixes the grinding values, and `oracles` fixes the word bits, the opening's group 1 shape, the 2928 clear words and
the bounds on the start words. `trees` fixes the key table's tag and domains and the cap sizes, `clear` fixes the
offsets of the clear items, and `stack` fixes the layout of the tables, with the inner proof's tables from table 8 on. -/
structure Agree (p : Top.Pins) (c : Ran.Class) (Z : Statement) : Prop where
  front : p.n = Z.pins.n ∧ p.queries = Z.pins.t ∧ p.capLog = Z.pins.capLog ∧ p.lnc = 9 ∧
    p.lw0 = (276 + np p.n) / 2 ∧ p.lw1 = (128 + np p.n) / 2 ∧
    p.steps = List.replicate ((22 - p.capLog) / 2) 2 ++ List.replicate ((22 - p.capLog) % 2) 1
  nonces : p.gW = Z.pins.gW ∧ p.gR = Z.pins.gR ∧ p.gSlot = Z.pins.gSlot ∧ p.gPhi = Z.pins.gPhi ∧
    p.gReg = Z.pins.gReg ∧ p.gRound = Z.pins.gRound
  oracles : p.logWords = 13 ∧ p.logMsg = Z.pins.g₁.logMsg ∧ p.kappa = Z.pins.g₁.kappa ∧
    p.clearWords = 2928 ∧ (∀ x ∈ p.vk ++ p.pre, x < 2 ^ 64) ∧ p.vk.length + p.pre.length + p.pad < 2 ^ 8
  trees : p.innerTag = c.treeTag ∧ p.dl = c.regLeaf ∧ p.dn = c.regNode ∧ p.innerTag < 2 ^ 64 ∧
    ((Ran.sizes Z).take 4).map (2 ^ ·.1) = [2 ^ p.capLog, p.cap1, p.cap2, p.cap3]
  clear : p.clearAt = (List.range (Z.M.n + 1 + Z.M.nItems)).map Z.M.clearAt ∧
    p.clearEnd ≤ Z.M.nclear ∧ ∀ x ∈ Z.M.kw, p.clearEnd ≤ x.1
  stack : p.lc = Z.M.lc ∧ p.lmc = Z.M.lmc ∧ p.lm = Z.M.lm ∧ p.lv1 = Z.M.lv1 ∧ p.l3 = Z.M.l3 ∧
    p.ty0 = 8 ∧ p.stack.lty = 4

/-- `opening0` lists the words that the inner transcript absorbs before the cap of the first oracle, as in section 4 of
specs/aggregate-inner-proof.md. Here `st` is the words of `p.pre`, then `com`, `bitmap`, the count `s`, `digest` and
`p.pad` zero words. The result is the words of `p.vk`, then `lanes`, then one word equal to the length of `st` plus
the number of digest words `clear`, then `st`, `clear` and the salt words `salt`. -/
noncomputable def opening0 (p : Top.Pins) (lanes com bitmap : List K) (s : K) (digest clear salt : List K) :
    List K :=
  let st := p.pre.map Fields.word ++ com ++ bitmap ++ [s] ++ digest ++ List.replicate p.pad 0
  p.vk.map Fields.word ++ lanes ++ [Fields.word (st.length + clear.length)] ++ st ++ clear ++ salt

/-- `IsBitmap` says that the words `bitmap` hold the bitmap of the statement `Z`. For each offset i below 2^n, i lies in
`Z.M.bm` exactly when bit i mod 64 of word i div 64 of `bitmap` is set. -/
def IsBitmap (Z : Statement) (bitmap : List (Lc R)) : Prop :=
  ∀ i < 2 ^ Z.pins.n, i ∈ Z.M.bm ↔ (Ran.num (vk σ (bitmap.getD (i / 64) []))).testBit (i % 64)

/-- This record of the fold over E_4 holds the values of the six claims that leave: the claim `t` on tables 8 and 9, with
the first 13 coordinates of its column point moved to the end, the four claims `ws` on gamma, beta, alpha and omega,
and the slot point and value of the claim `c` on the message table, whose row point is taken from `t`. For each claim
in `ws`, `order` picks a point R from its row point and a column part from its column point, with the two points
swapped for gamma. The row part is coordinates 0 to 3 of R, a zero, and the coordinates of R from 6 on, and the
selector starts at coordinate 4 of R. -/
noncomputable def leftOf (p : Top.Pins) (t : TableClaim R) (ws : List (Wire R))
    (c : MessageClaim R) : InnerClaims E4 :=
  let w (i : ℕ) := ws.getD (i - 1) ⟨[], [], []⟩
  let r (i : ℕ) := (order p (i - 1)).2.1.map ((if i = 1 then (w i).col else (w i).row).getD · [])
  { zo := vals φ σ c.slot, zc := vals φ σ t.row, col₁ := vals φ σ (t.col.drop 13 ++ t.col.take 13)
    lam := val φ σ t.lambda, Mv := val φ σ c.value
    col := fun i => vals φ σ
      ((order p (i - 1)).2.2.map ((if i = 1 then (w i).row else (w i).col).getD · []))
    row := fun i => vals φ σ ((r i).take 4 ++ [[]] ++ (r i).drop 6)
    sel := fun i => vals φ σ ((r i).drop 4)
    v := fun i => val φ σ (if i = 0 then t.value else (w i).value) }

/-- `moved` is the entry of the stacked tables at table `ty`, matrix `sel`, row `x` and column `y` that comes from the
inner proof's fixed tables in `Z.data`, with zero outside each table's bounds. Tables 8 and 9 take `T` and `Kc` from
the first table, and tables 10 to 13 take the wirings `gamma`, `beta`, `alpha` and `omega`, with rows and columns
moved as section 10 of specs/aggregate-inner-proof.md says. A wiring has no entry where bit 4 of `x` is set, and
`beta` and `alpha` have none at a place r of 2^(lc + 4) or more. -/
noncomputable def moved (Z : Statement) (ty sel x y : ℕ) : E4 :=
  let D := Z.data
  let at' (k : Fin 5) (r c : ℕ) := if r < 2 ^ D.rb k ∧ c < 2 ^ D.cb k then D.tab k r c else 0
  let r := x % 16 + 16 * sel + 64 * (x / 32)
  let cell := r / 16 + 2 ^ Z.M.lc * (r % 16)
  if ty < 10 then
    (if y < 2 ^ 19 then at' 0 (x % 16 + 16 * sel + 64 * (x / 16)) (y + 2 ^ 19 * (ty - 8)) else 0)
  else if x.testBit 4 then 0
  else if ty = 10 then at' 1 y r
  else if ty = 13 then at' 4 r y
  else if 2 ^ (Z.M.lc + 4) ≤ r then 0
  else if ty = 11 then
    at' 2 cell (y / 8 % 2 ^ Z.M.lm + 2 ^ Z.M.lm * (y % 8) + 2 ^ (Z.M.lm + 3) * (y / 2 ^ (Z.M.lm + 3)))
  else at' 3 cell y

/-- `Stacked` says that the entries `key` place the inner proof's fixed tables in a stack of `2^MU` columns and `2^M`
rows. It requires bounds on the sizes of the inner proof's tables, with `Cz` from 19 to `MU` and `M` at least 18, and
every entry of `key` to have a table below 16, a matrix below 4, a row below 2^M and a column below 2^MU. For tables 8
to 13, the entries of `key` at each place sum to `moved` there. -/
def Stacked (Z : Statement) (MU M Cz : ℕ) (key : List (Entry E4)) : Prop :=
  (19 ≤ Cz ∧ Cz ≤ MU ∧ 18 ≤ M ∧ Z.data.rb 1 ≤ Cz ∧ 6 ≤ Z.data.cb 1 ∧ Z.data.cb 1 ≤ 19 ∧
    Z.M.lm + 3 ≤ Z.M.lv1 ∧ ∀ k : Fin 5, 2 ≤ k.val → Z.data.cb k ≤ Cz ∧ Z.data.rb k ≤ 19) ∧
  (∀ a ∈ key, a.ty < 16 ∧ a.sel < 4 ∧ a.x < 2 ^ M ∧ a.y < 2 ^ MU) ∧
  ∀ ty ∈ Icc 8 13, ∀ sel < 4, ∀ x < 2 ^ M, ∀ y < 2 ^ MU,
    ((key.filter fun a => a.ty = ty ∧ a.sel = sel ∧ a.x = x ∧ a.y = y).map (·.e)).sum =
      moved Z ty sel x y

/-- The opening `o` of a committed row, read through `σ`. It holds the opening's words as elements of K and the number
that its bits spell. -/
noncomputable def opened (o : Opn R) : Opening K := o.read σ

/-- This record holds the words of one run of the inner verifier in the circuit, read through `σ`: the count `s`, the
digest words, the salt words read from the proof, the caps and the transcript's final state. Cap 0 is the commitment
`com` without its first word, caps 1 to 3 are those of O1, O2 and O3, and later caps come from `rd`. It also holds the
opened rows of the key table followed by those that `rd` reads from the opening, and the leaving claims given by
`leftOf`, with an empty claim in place of the claim on the message table if the run leaves none. -/
noncomputable def runOf {G : Type} (p : Top.Pins) (rd : G → List (Opening K) × (ℕ → List K))
    (r : Leaves R G × Lc R × List (Lc R) × Tr R) : Ran.Run :=
  let v := List.map (vk σ)
  { s := Ran.num (vk σ r.2.1), clear := v r.1.clear, spare := v r.1.spare
    cap := fun i => if i = 0 then (v r.1.com).drop 1 else if i = 1 then v r.1.cap1
      else if i = 2 then v r.1.cap2 else if i = 3 then v r.1.cap3 else (rd r.1.rest).2 i
    last := view X σ r.2.2.2
    opened := r.1.opened.map (opened σ) ++ (rd r.1.rest).1
    left := leftOf φ σ p r.1.table r.1.wires (r.1.message.getD ⟨[], [], []⟩) }

/-- The four other parts of the inner verifier meet their specifications on the step lists `sm`, `sl`, `sb` and `so`.
`machine` covers the arithmetic table, `links` and `weights` cover the link and its weights, and `boolean` covers the
Boolean half. `message` says that a claim on the message table leaves when `each` is true, `none` says that none
leaves otherwise, and `opening` covers the opening. -/
structure PartsOk {P G : Type} (p : Top.Pins) (Y : Parts R P G) (c : Ran.Class) (Z : Statement)
    (salt : ℕ → K) (rd : G → List (Opening K) × (ℕ → List K)) (each : Bool)
    (sm sl sb so : List (Step K)) : Prop where
  machine : MachineOk X φ σ p Y Z sm
  links : LinksOk X φ σ Y Z sl
  weights : ∀ q a ps pj, Spec X σ (Y.linkEval q a ps pj) fun _ => True
  boolean : BooleanOk X φ σ Y Z sb
  message : each = true → LeavesMessage X σ Y Z
  none : each = false → LeavesNone X σ Y
  opening : OpeningOk X φ σ Y Z c salt rd so

/-- This states what the rows of one inner proof force on the result `r` of its run: all inputs are words, and either 27
message words come with no digest or a 7-word message digest comes with none. The key table's cap is `com` without its
first word, and the lengths of `com`, the bitmap, the clear words, the salt and the cap of `O1` are right. Also `s` is
below 2^(n + 1), each opened row climbs to its cap, the five leaving claims have the values of `MessageClaim.claim`,
and a claim on the message table leaves exactly when `each` is true, with `n` slot coordinates and the table claim's
20-coordinate row point. If the bitmap, `s`, the digest words and the messages match `Z`, then `innerQ` accepts along
`ss` from the transcript state `m₀` after the start words and the cap of `O1`, on any trees with these caps and rows.
Its outgoing claims then hold on `Z.data` once the five claims hold on `key`. -/
def Forced {G : Type} (p : Top.Pins) (c : Ran.Class) (Z : Statement) (salt : ℕ → Lc R)
    (rd : G → List (Opening K) × (ℕ → List K)) (each : Bool) (ss : List (Step K)) (Cz : ℕ)
    (key : List (Entry E4)) (lanes digest com bitmap : List (Lc R))
    (r : Left R (Leaves R G × Lc R × List (Lc R) × Tr R)) : Prop :=
  let v := List.map (vk σ)
  let sg := fun l => vk σ (salt l)
  let t := runOf X φ σ p rd r.rest
  let claim := MessageClaim.claim p.stack.mu p.stack.m Cz p.n 0 t.left
  let m₀ := ((Mach.init X sg (Fields.word p.tag)).absorbAll X (opening0 p (v lanes) (v com)
    (v bitmap) (Fields.word t.s) (v digest) t.clear t.spare)).digests X p.cap1 (t.cap 1)
  (∀ a ∈ lanes ++ com ++ bitmap ++ digest ++ r.rest.1.clear, IsWord σ a) ∧
  (lanes.length = 27 ∧ digest = [] ∨ lanes = [] ∧ digest.length = 7) ∧
  t.cap 0 = (v com).drop 1 ∧
  com.length = 1 + 7 * 2 ^ p.capLog ∧ bitmap.length = 2 ^ p.n / 64 ∧ t.clear.length = 2928 ∧
  t.spare.length = p.saltWords ∧ (t.cap 1).length = 7 * p.cap1 ∧ t.s < 2 ^ (p.n + 1) ∧
  (∀ o ∈ t.opened, ∃ tr ∈ (Ran.sizes Z)[o.tree]?, Ran.Opens X c sg tr (t.cap o.tree) o) ∧
  (r.claims.map fun a => (a.1.map (val φ σ), val φ σ a.2)) =
    (List.range 5).map (fun i => (List.ofFn (claim i).1, (claim i).2)) ∧
  (each = true → r.rest.1.message = some ⟨r.slot, r.row, r.value⟩ ∧ r.slot.length = p.n ∧
    r.row.length = 20 ∧ r.row = r.rest.1.table.row) ∧ (each = false → r.rest.1.message = none) ∧
  (IsBitmap σ Z bitmap → Z.M.s = t.s → IsDigest σ Z r.rest.1.clear →
    IsMessages φ σ Z lanes r.rest.1.message →
    ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e : Trees K Row), e.cap = t.cap →
      Holding wd e t.opened → ∃ out, RunsQ X e (innerQ wd Ran.e4 Z) ss m₀ out t.last ∧
        ((∀ i < 5, ClaimFold.Holds (entrySum p.stack.mu p.stack.m key) (claim i)) →
          ∀ x ∈ out, x.Holds Z.data))

/-- This claims that the circuit's run `verify` of one inner proof satisfies `Forced` with the steps `innerSteps`. The
hypotheses are that the model is tied to E_4, `Z` fits, and the parameters agree with the size class. It also assumes
that `key` holds the inner proof's tables in the stack and that the four other parts meet their specifications. -/
def InnerStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R) (σ : ℕ → K)
    (P G : Type) (p : Top.Pins) (Y : Parts R P G) (c : Ran.Class) (Z : Statement) (salt : ℕ → Lc R)
    (rd : G → List (Opening K) × (ℕ → List K)) (each : Bool) (sm sl sb so : List (Step K))
    (Cz : ℕ) (key : List (Entry E4)) (lanes digest com bitmap : List (Lc R)),
    Tied X φ lb → Z.Fits → Agree p c Z → Stacked Z p.stack.mu p.stack.m Cz key →
    PartsOk X φ σ p Y c Z (fun l => vk σ (salt l)) rd each sm sl sb so →
    Spec X σ (verify X.O salt p Y lanes digest com bitmap)
      (Forced X φ σ p c Z salt rd each (innerSteps X φ p sm sl sb so) Cz key lanes digest com bitmap)

/-- The place among the digest words of word `x` of spare slot `k`'s plane block, where the word lies in block x div 16 at
offset x mod 16. Blocks 7 to 14 go to run 8 k + (block - 7), and blocks 20 to 24 of slots `k` below 11 go to run 128 +
5 k + (block - 20), each run holding 16 words. Every other word has no place. -/
def clearAt (k x : ℕ) : Option ℕ :=
  if x / 16 ∈ Icc 7 14 then some (16 * (8 * k + (x / 16 - 7)) + x % 16)
  else if x / 16 ∈ Icc 20 24 ∧ k < 11 then some (16 * (128 + 5 * k + (x / 16 - 20)) + x % 16) else none

/-- This is the form of `InnerStmt` for the ring digest with a message digest: `verify` takes no message words, and
`digest` holds the message digest. It assumes `Tied X φ lb`, that the parameters and tables of the size class `c` lie
in `pinnedClasses`, that the column numbers `c.ids₁` lie below 2^`c.pins.g₀.kappa`, that `c` has the tag, pad and
count of salt words of `p` and 2,928 digest words, and that `c.before` is `p.vk`, the length word and `p.pre`. It also
assumes, for all `bm`, `s`, `cl` and `ρ`, that the statement `Z` given by `(c.head clearAt bm s cl).on ρ 0` satisfies
`Agree` with `p` and `Stacked` with `key`, and, if `Z.Fits`, satisfies `PartsOk` under the salt's values with `each`
true, the case that leaves a claim on the message table. Then, at an assignment `σ` that meets the rows of `verify`,
the forms in `com`, `bitmap` and `digest` hold words, and the five claims `r.claims` evaluate to claims 0 to 4 of
`MessageClaim.claim` on `t.left`, where `t` is the run read from the result. The claim on the message table has a slot
point of `p.n` coordinates, a row point of 20 coordinates and a value, which evaluate to `zo`, `zc` and `Mv` of
`t.left`, and `Ran.Forces` holds for `t` on the steps `innerSteps`. -/
def ForcesStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R) (σ : ℕ → K)
    (P G : Type) (p : Top.Pins) (Y : Parts R P G) (c : Ran.Class) (salt : ℕ → Lc R)
    (rd : G → List (Opening K) × (ℕ → List K)) (sm sl sb so : List (Step K)) (Cz : ℕ)
    (key : List (Entry E4)) (digest com bitmap : List (Lc R)),
    let sg := fun l => vk σ (salt l)
    Tied X φ lb → (c.pins, c.tabs) ∈ pinnedClasses → c.ids₁ ⊆ range (2 ^ c.pins.g₀.kappa) →
    c.tag = p.tag → c.pad = p.pad → c.clear = 2928 → c.spare = p.saltWords →
    c.before = p.vk ++ [p.pre.length + (1 + 7 * 2 ^ p.capLog) + 2 ^ p.n / 64 + 8 + p.pad + 2928] ++ p.pre →
    (∀ bm s cl ρ, let Z := (c.head clearAt bm s cl).on ρ 0
      Agree p c Z ∧ Stacked Z p.stack.mu p.stack.m Cz key ∧
        (Z.Fits → PartsOk X φ σ p Y c Z sg rd true sm sl sb so)) →
    Spec X σ (verify X.O salt p Y [] digest com bitmap) fun r =>
      let v := List.map (vk σ)
      let t := runOf X φ σ p rd r.rest
      let claim := MessageClaim.claim p.stack.mu p.stack.m Cz p.n 0 t.left
      (∀ a ∈ com ++ bitmap ++ digest, IsWord σ a) ∧
      (r.claims.map fun a => (a.1.map (val φ σ), val φ σ a.2)) =
        (List.range 5).map (fun i => (List.ofFn (claim i).1, (claim i).2)) ∧
      (r.slot.length = p.n ∧ vals φ σ r.slot = t.left.zo) ∧
      (r.row.length = 20 ∧ vals φ σ r.row = t.left.zc) ∧ val φ σ r.value = t.left.Mv ∧
      Ran.Forces X c clearAt (innerSteps X φ p sm sl sb so) p.stack.mu p.stack.m Cz key sg (v com)
        (v bitmap) (v digest) t

/-- This claims that the inner verifier `innerQ` follows the steps `innerSteps`, so each draw of its start, ring check and
queries has the distribution of its node. The hypotheses are that the model is tied to E_4, `Z` fits, and the
parameters agree with the size class. It also assumes that the arithmetic table, link 1, the Boolean half and the
opening follow their step lists `sm`, `sl`, `sb` and `so`. -/
def InnerFollowsStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R)
    (p : Top.Pins) (c : Ran.Class) (Z : Statement) (sm sl sb so : List (Step K)) (Row : Type)
    [Inhabited Row] (wd : Row → ℕ → K), Tied X φ lb → Z.Fits → Agree p c Z →
    (∀ t, Follows (Z.parts.machine t) sm) → Follows Z.parts.link1 sl →
    (∀ l₀ l₁ p₁ v₁, Follows (Z.parts.boolean l₀ l₁ p₁ v₁) sb) →
    (∀ a cs (out : List (Leaving E4)), FollowsQ (openingQ wd Ran.e4
      (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ a cs out) so) →
    FollowsQ (innerQ wd Ran.e4 Z) (innerSteps X φ p sm sl sb so)

end Aggregate.Iop.Fidelity.Top
