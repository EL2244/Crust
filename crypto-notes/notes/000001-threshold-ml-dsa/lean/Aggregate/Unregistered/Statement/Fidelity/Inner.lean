import Aggregate.Circuit.Statement.Fidelity.InnerMeaning
import Aggregate.Unregistered.Statement.Fidelity.Joint
/-! # The inner verifier for unregistered keys in the circuit: start, ring check and claims that leave

This module states what the outer circuit's rows for one inner verifier force, in the form for unregistered keys. It
covers the start, the samples of the oracles, the ring check and the claims that leave (section 5 of specs/unregistered-keys.md), and the place of the six fixed
tables in the stack. The arithmetic table, the links, the Boolean half
and the opening enter as hypotheses, collected in `PartsOk`. `InnerStmt` and `ForcesStmt` say that satisfied rows make
the verifier `innerQ` accept, and `InnerFollowsStmt` says that `innerQ` takes the listed transcript steps. -/
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner.Any Aggregate.Iop.InnerGame.Any

open Finset hiding val
open Classical

namespace Aggregate.Iop.Fidelity.Top.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Inner (Leaving np)
open Aggregate.Iop.Inner.Any (pinnedClasses)
open Aggregate.Iop.InnerGame.Any (openingQ)
open Aggregate.Circuit.Unregistered.Gm (claimK)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (σ : ℕ → K)

/-- The transcript steps of the ring check from its first nonce to the draw of phi. After a nonce of `p.gW` bits come `p.n
+ 1` draws in F_hf, each a squeeze of 7 and then 2 words, which give wr and tf. Then come the round on the quotient,
which reads Both(256, 256), the `p.n` slot rounds, which read Both(3, 2), and the round of phi, which reads Both(11,
11). -/
noncomputable def stepsA (p : Top.Pins) : List (Step K) :=
  groundSteps X p.gW (List.replicate (p.n + 1) [7, 2]).flatten
    (fun ws => (nine ws 0, fun i : Fin p.n => nine ws (i + 1))) ++ roundS X p.gR 256 256 ++
    ((List.range p.n).flatMap fun _ => roundS X p.gSlot 3 2) ++ roundS X p.gPhi 11 11

/-- All transcript steps of the inner verifier after the cap of O1. In order they are the sample of O1 on `p.n + 17`
coordinates, `stepsA`, the cap and sample of O2, the queries to the pair table, the rounds that follow them, and the
cap and sample of O3. Then come the steps `sm` of the arithmetic table, two squeezes of four words for u and u', the
steps `sb` of the Boolean half, the steps `so` of the opening and a last Boundary. -/
noncomputable def innerSteps (p : Top.Pins) (sm sb so : List (Step K)) : List (Step K) :=
  let w := p.logMsg + 6 + (p.kappa - 1)
  stepsS X φ (p.n + 17) ++ stepsA X p ++ [.cap 2 p.cap2] ++ stepsS X φ w ++
    stepsQ X p ++ stepsR X p ++ [.cap 3 p.cap3] ++ stepsS X φ w ++ sm ++ [.more 4, .more 4] ++ sb ++ so ++
    [.skip [.boundary]]

/-- The circuit's parameters `p` are those of the size class `c` and of the inner statement `Z`. `front` fixes nu, the
count of queries, the cap height, `p.lnc` as 9, the words of each half in a row of the pair table and the steps of its
tree (two bits each, and one last bit if 22 - `p.capLog` is odd); `nonces` fixes the six nonces of the ring check;
`oracles` fixes slots of 2^17 words, the shape of group 1 and 2,928 digest words, and keeps the words of `p.vk` and
`p.pre` below 2^64 and their count plus the pad below 2^8. `trees` fixes the trees' tag `p.innerTag` and keeps it
below 2^64, and fixes the two domains of the pair table's tree and the cap sizes of the first four trees; `clear`
fixes the offsets of the clear items, and puts their end at or below `Z.M.nclear` and every offset of Kw; `stack`
fixes the sizes of the wirings, the first table number 8 and four table coordinates. -/
structure Agree (p : Top.Pins) (c : Ran.Any.Class) (Z : Digested) : Prop where
  front : p.n = Z.pins.n ∧ p.queries = Z.pins.t ∧ p.capLog = Z.pins.capLog ∧ p.lnc = 9 ∧
    p.lw0 = (132 + np p.n) / 2 ∧ p.lw1 = (128 + np p.n) / 2 ∧
    p.steps = List.replicate ((22 - p.capLog) / 2) 2 ++ List.replicate ((22 - p.capLog) % 2) 1
  nonces : p.gW = Z.pins.gW ∧ p.gR = Z.pins.gR ∧ p.gSlot = Z.pins.gSlot ∧ p.gPhi = Z.pins.gPhi ∧
    p.gReg = Z.pins.gReg ∧ p.gRound = Z.pins.gRound
  oracles : p.logWords = 17 ∧ p.logMsg = Z.pins.g₁.logMsg ∧ p.kappa = Z.pins.g₁.kappa ∧
    p.clearWords = 2928 ∧ (∀ x ∈ p.vk ++ p.pre, x < 2 ^ 64) ∧ p.vk.length + p.pre.length + p.pad < 2 ^ 8
  trees : p.innerTag = c.treeTag ∧ p.dl = c.regLeaf ∧ p.dn = c.regNode ∧ p.innerTag < 2 ^ 64 ∧
    ((Ran.Any.sizes Z).take 4).map (2 ^ ·.1) = [2 ^ p.capLog, p.cap1, p.cap2, p.cap3]
  clear : p.clearAt = (List.range (Z.M.n + 1 + Z.M.nItems)).map Z.M.clearAt ∧
    p.clearEnd ≤ Z.M.nclear ∧ ∀ x ∈ Z.M.kw, p.clearEnd ≤ x.1
  stack : p.lc = Z.M.lc ∧ p.lmc = Z.M.lmc ∧ p.lm = Z.M.lm ∧ p.lv1 = Z.M.lv1 ∧ p.l3 = Z.M.l3 ∧
    p.ty0 = 8 ∧ p.stack.lty = 4

/-- The values under `σ` of the six claims that leave and of the claim `c` on the record table, in the form that the fold
takes. The claim `s` on the signature circuit gives the row point, the challenge lb, ps (its column coordinates from
14 on) and pj (coordinate i for i < 8, else i - 4, so the unread places 8 to 11 hold filler), while `b` gives only its
value. Claims 2 to 5 come from `ws`, reordered by `order` and with row and column exchanged for claim 2; the reordered
row point R gives the row part R[0..4], 0, R[6..] and the selector from R[4] on. -/
noncomputable def leftOf (p : Top.Pins) (s b : TableClaim R) (ws : List (Wire R)) (c : MessageClaim R) : Circuit.Unregistered.Gm.InnerK E4 :=
  let w (i : ℕ) := ws.getD (i - 2) ⟨[], [], []⟩
  let r (i : ℕ) := (order p (i - 2)).2.1.map ((if i = 2 then (w i).col else (w i).row).getD · [])
  { pS := vals φ σ (s.col.drop 14), pJ := fun i => vals φ σ s.col (if i < 8 then i else i - 4)
    zc := vals φ σ s.row, lam := val φ σ s.lambda
    col := fun i => vals φ σ
      ((order p (i - 2)).2.2.map ((if i = 2 then (w i).row else (w i).col).getD · []))
    row := fun i => vals φ σ ((r i).take 4 ++ [[]] ++ (r i).drop 6)
    sel := fun i => vals φ σ ((r i).drop 4)
    v := fun i => val φ σ (if i = 0 then s.value else if i = 1 then b.value else (w i).value)
    cs := vals φ σ c.slot, cw := vals φ σ c.row, Pv := val φ σ c.value }

/-- The entry that table `ty` of the stack must hold at selector `sel`, row `x` and column `y`, read from the five tables
of `Z.data`, with zero outside their ranges; it is used for `ty` from 8 to 13. Tables 8 and 9 read data table 0 at row
x mod 16 + 16 sel + 64 (x div 16) and column y + 2^20 (ty - 8), for y < 2^20. Tables 10 to 13 are zero where bit 4 of
`x` is set and otherwise use r = x mod 16 + 16 sel + 64 (x div 32): table 10 reads data table 1 at (y, r), table 13
reads data table 4 at (r, y), and tables 11 and 12 read data tables 2 and 3 at row r div 16 + 2^lc (r mod 16) for r <
2^(lc + 4), where table 11 also moves the low three bits of `y` above the next `Z.M.lm` bits. -/
noncomputable def moved (Z : Digested) (ty sel x y : ℕ) : E4 :=
  let D := Z.data
  let at' (k : Fin 5) (r c : ℕ) := if r < 2 ^ D.rb k ∧ c < 2 ^ D.cb k then D.tab k r c else 0
  let r := x % 16 + 16 * sel + 64 * (x / 32)
  let cell := r / 16 + 2 ^ Z.M.lc * (r % 16)
  if ty < 10 then
    (if y < 2 ^ 20 then at' 0 (x % 16 + 16 * sel + 64 * (x / 16)) (y + 2 ^ 20 * (ty - 8)) else 0)
  else if x.testBit 4 then 0
  else if ty = 10 then at' 1 y r
  else if ty = 13 then at' 4 r y
  else if 2 ^ (Z.M.lc + 4) ≤ r then 0
  else if ty = 11 then
    at' 2 cell (y / 8 % 2 ^ Z.M.lm + 2 ^ Z.M.lm * (y % 8) + 2 ^ (Z.M.lm + 3) * (y / 2 ^ (Z.M.lm + 3)))
  else at' 3 cell y

/-- The entry list `key` holds the inner proof's six fixed tables in a stack with `MU` column bits and `M` row bits: each
entry lies inside the 16 tables of 4 matrices, and at each place of tables 8 to 13 the entries sum to `moved`. The
sizes satisfy 20 ≤ `Cz` ≤ `MU`, 18 ≤ `M` and `Z.M.lm` + 3 ≤ `Z.M.lv1`. Data table 1 has at most `Cz` row bits and 6 to
19 column bits, and data tables 2 to 4 have at most `Cz` column bits and at most 19 row bits. -/
def Stacked (Z : Digested) (MU M Cz : ℕ) (key : List (Entry E4)) : Prop :=
  (20 ≤ Cz ∧ Cz ≤ MU ∧ 18 ≤ M ∧ Z.data.rb 1 ≤ Cz ∧ 6 ≤ Z.data.cb 1 ∧ Z.data.cb 1 ≤ 19 ∧
    Z.M.lm + 3 ≤ Z.M.lv1 ∧ ∀ k : Fin 5, 2 ≤ k.val → Z.data.cb k ≤ Cz ∧ Z.data.rb k ≤ 19) ∧
  (∀ a ∈ key, a.ty < 16 ∧ a.sel < 4 ∧ a.x < 2 ^ M ∧ a.y < 2 ^ MU) ∧
  ∀ ty ∈ Icc 8 13, ∀ sel < 4, ∀ x < 2 ^ M, ∀ y < 2 ^ MU,
    ((key.filter fun a => a.ty = ty ∧ a.sel = sel ∧ a.x = x ∧ a.y = y).map (·.e)).sum =
      moved Z ty sel x y

/-- The record of a run of `verify`, with each wire read as its value under `σ`. It holds the digest words, the prover's
salt words, the caps, the final transcript state, the opened rows and the claims of `leftOf`. Cap 0 is `com` without
its first word, caps 1 to 3 are those of the three oracles, and `rd` reads the further caps and opened rows from the
output of the opening. -/
noncomputable def runOf {G : Type} (p : Top.Pins) (rd : G → List (Opening K) × (ℕ → List K))
    (r : Leaves R G × List (Lc R) × Tr R) : Ran.Any.Run :=
  let v := List.map (vk σ)
  { clear := v r.1.clear, spare := v r.1.spare
    cap := fun i => if i = 0 then (v r.1.com).drop 1 else if i = 1 then v r.1.cap1
      else if i = 2 then v r.1.cap2 else if i = 3 then v r.1.cap3 else (rd r.1.rest).2 i
    last := view X σ r.2.2
    opened := r.1.opened.map (opened σ) ++ (rd r.1.rest).1
    left := leftOf φ σ p r.1.sig r.1.block r.1.wires r.1.pub }

/-- The hypotheses on the other parts `Y` of the circuit's inner verifier, for the statement `Z` and the assignment `σ`.
`machine` covers the arithmetic table with steps `sm`, `links` the links, `boolean` the Boolean half with steps `sb`,
and `opening` the opening with steps `so` under `salt`, read by `rd`. `weights` asks `Spec` of `Y.linkEval` on all
arguments with the trivial conclusion, and `two` is the condition `LeavesTwo` on `Y`. -/
structure PartsOk {P G : Type} (p : Top.Pins) (Y : Parts R P G) (c : Ran.Any.Class) (Z : Digested)
    (salt : ℕ → K) (rd : G → List (Opening K) × (ℕ → List K)) (sm sb so : List (Step K)) : Prop where
  machine : MachineOk X φ σ p Y Z sm
  links : LinksOk X φ σ Y Z
  weights : ∀ l q ps pj, Spec X σ (Y.linkEval l q ps pj) fun _ => True
  boolean : BooleanOk X φ σ Y Z sb
  two : LeavesTwo X σ Y
  opening : OpeningOk X φ σ Y Z c salt rd so

/-- What the rows of one inner verifier force on its output `r`. The wires `com`, `cnt` (the count s), `digest` (the seven
words of md) and the 2,928 digest words hold words, all lengths are right, cap 0 is `com` without its first word, and
s < 2^(nu + 1). Each opened row climbs to its cap, under the salt `ts` for the pair table and `salt` for all other
trees. The six claims that leave have the points and values of `claimK`, and the claim on the record table has the
point z^(2^i) on 13 address coordinates and z^(2^(13 + i)) on nu slot coordinates, for some z. If `Z` has this count,
these digest words (`IsDigest`) and this claim (`IsPublic`), then on any trees with these caps and rows `innerQ` runs
the steps `ss` from the transcript state after the start and the cap of O1 to the final state, and its output claims
hold on `Z.data` once the six claims hold on `key`. -/
def Forced {G : Type} (p : Top.Pins) (c : Ran.Any.Class) (Z : Digested) (salt ts : ℕ → Lc R)
    (rd : G → List (Opening K) × (ℕ → List K)) (ss : List (Step K)) (Cz : ℕ)
    (key : List (Entry E4)) (digest com : List (Lc R)) (cnt : Lc R)
    (r : Left R (Leaves R G × List (Lc R) × Tr R)) : Prop :=
  let v := List.map (vk σ)
  let sg := fun l => vk σ (salt l)
  let t := runOf X φ σ p rd r.rest
  let claim := claimK p.stack.mu p.stack.m Cz p.n 0 t.left
  let m₀ := ((Mach.init X sg (Fields.word p.tag)).absorbAll X (opening0 p [] (v com) [] (vk σ cnt) (v digest)
    t.clear t.spare)).digests X p.cap1 (t.cap 1)
  (∀ a ∈ com ++ [cnt] ++ digest ++ r.rest.1.clear, IsWord σ a) ∧ digest.length = 7 ∧
  t.cap 0 = (v com).drop 1 ∧ com.length = 1 + 7 * 2 ^ p.capLog ∧ t.clear.length = 2928 ∧
  t.spare.length = p.saltWords ∧ (t.cap 1).length = 7 * p.cap1 ∧ Ran.num (vk σ cnt) < 2 ^ (p.n + 1) ∧
  (∀ o ∈ t.opened, ∃ tr ∈ (Ran.Any.sizes Z)[o.tree]?,
    Ran.Any.Opens X c (if o.tree = 0 then fun l => vk σ (ts l) else sg) tr (t.cap o.tree) o) ∧
  (r.claims.map fun a => (a.1.map (val φ σ), val φ σ a.2)) =
    (List.range 6).map (fun i => (List.ofFn (claim i).1, (claim i).2)) ∧
  (r.rest.1.pub = ⟨r.slot, r.row, r.value⟩ ∧
    ∃ z : E4, Vals φ σ r.slot p.n (fun i => z ^ 2 ^ (13 + i)) ∧ Vals φ σ r.row 13 fun i => z ^ 2 ^ i) ∧
  (Z.M.s = Ran.num (vk σ cnt) → IsDigest σ Z r.rest.1.clear → IsPublic φ σ Z r.rest.1.pub →
    ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e : Trees K Row), e.cap = t.cap →
      Holding wd e t.opened → ∃ out, RunsQ X e (innerQ wd Ran.e4 Z) ss m₀ out t.last ∧
        ((∀ i < 6, ClaimFold.Holds (entrySum p.stack.mu p.stack.m key) (claim i)) →
          ∀ x ∈ out, x.Holds Z.data))

/-- Fidelity of the circuit for one inner proof and one statement `Z`. Fix any assignment `σ`. Assume that the model `X`
is tied to E_4 by `φ` (`Tied`), that `Z` fits, that the parameters agree (`Agree`), that `key` holds the six fixed
tables (`Stacked`) and that the other parts satisfy `PartsOk` for this `σ`, with the values of `salt`. Then the rows
of `verify` under `σ` force `Forced` on its output, with the steps `innerSteps`. -/
def InnerStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R) (σ : ℕ → K)
    (P G : Type) (p : Top.Pins) (Y : Parts R P G) (c : Ran.Any.Class) (Z : Digested) (salt ts : ℕ → Lc R)
    (rd : G → List (Opening K) × (ℕ → List K)) (sm sb so : List (Step K))
    (Cz : ℕ) (key : List (Entry E4)) (digest com : List (Lc R)) (cnt : Lc R),
    Tied X φ lb → Z.Fits → Agree p c Z → Stacked Z p.stack.mu p.stack.m Cz key →
    PartsOk X φ σ p Y c Z (fun l => vk σ (salt l)) rd sm sb so →
    Spec X σ (verify X.O salt ts p Y digest com cnt)
      (Forced X φ σ p c Z salt ts rd (innerSteps X φ p sm sb so) Cz key digest com cnt)

/-- The claim of `InnerStmt` for a whole size class `c`, in the form that the soundness game of the inner proof takes.
Assume `Tied`, that the pair of `c.pins` and `c.tabs` lies in `pinnedClasses`, that the columns of O1 are in range,
that `c` counts 2,928 digest words, and that its tag, pad, count of salt words and first absorbed words (vk, the
length word, `p.pre`) match `p`. Assume also that each statement `Z` that the class builds satisfies `Agree` and
`Stacked`, and `PartsOk` for the assignment `σ` if it fits. Then the rows of `verify` under `σ` force that `com`,
`cnt` and `digest` hold words, and that the six claims and the claim on the record table have the points and values of
the run `runOf`. They also force `Ran.Any.Forces` for this run with the steps `innerSteps`. -/
def ForcesStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R) (σ : ℕ → K)
    (P G : Type) (p : Top.Pins) (Y : Parts R P G) (c : Ran.Any.Class) (salt ts : ℕ → Lc R)
    (rd : G → List (Opening K) × (ℕ → List K)) (sm sb so : List (Step K)) (Cz : ℕ)
    (key : List (Entry E4)) (digest com : List (Lc R)) (cnt : Lc R),
    let sg := fun l => vk σ (salt l)
    Tied X φ lb → (c.pins, c.tabs) ∈ pinnedClasses → c.ids₁ ⊆ range (2 ^ c.pins.g₀.kappa) →
    c.tag = p.tag → c.pad = p.pad → c.clear = 2928 → c.spare = p.saltWords →
    c.before = p.vk ++ [p.pre.length + (1 + 7 * 2 ^ p.capLog) + 8 + p.pad + 2928] ++ p.pre →
    (∀ s cl ρ, let Z := (c.head clearAt s cl).on ρ 0 0
      Agree p c Z ∧ Stacked Z p.stack.mu p.stack.m Cz key ∧ (Z.Fits → PartsOk X φ σ p Y c Z sg rd sm sb so)) →
    Spec X σ (verify X.O salt ts p Y digest com cnt) fun r =>
      let v := List.map (vk σ)
      let t := runOf X φ σ p rd r.rest
      let claim := claimK p.stack.mu p.stack.m Cz p.n 0 t.left
      (∀ a ∈ com ++ [cnt] ++ digest, IsWord σ a) ∧
      (r.claims.map fun a => (a.1.map (val φ σ), val φ σ a.2)) =
        (List.range 6).map (fun i => (List.ofFn (claim i).1, (claim i).2)) ∧
      (r.slot.length = p.n ∧ vals φ σ r.slot = t.left.cs) ∧
      (r.row.length = 13 ∧ vals φ σ r.row = t.left.cw) ∧ val φ σ r.value = t.left.Pv ∧
      Ran.Any.Forces X c clearAt (innerSteps X φ p sm sb so) p.stack.mu p.stack.m Cz key sg (fun l => vk σ (ts l))
        (v com) (vk σ cnt) (v digest) t

/-- The verifier `innerQ` takes the steps `innerSteps`, and each draw has the distribution that its round asks for, in the
sense of `FollowsQ`. The hypotheses are `Tied`, `Agree`, and that `Z` fits once its list is replaced by some list, so
the list of `Z` itself may have any length. The arithmetic table, the Boolean half and the opening must follow `sm`,
`sb` and `so` on all their inputs. -/
def InnerFollowsStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R)
    (p : Top.Pins) (c : Ran.Any.Class) (Z : Digested) (sm sb so : List (Step K)) (Row : Type)
    [Inhabited Row] (wd : Row → ℕ → K), Tied X φ lb → (∃ l, Digested.Fits { Z with l := l }) → Agree p c Z →
    (∀ t, Follows (Z.parts.machine t) sm) → (∀ l p₁ v₁, Follows (Z.parts.boolean l p₁ v₁) sb) →
    (∀ a cs (out : List (Leaving E4)), FollowsQ (openingQ wd Ran.e4
      (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ a cs out) so) →
    FollowsQ (innerQ wd Ran.e4 Z) (innerSteps X φ p sm sb so)

end Aggregate.Iop.Fidelity.Top.Any
