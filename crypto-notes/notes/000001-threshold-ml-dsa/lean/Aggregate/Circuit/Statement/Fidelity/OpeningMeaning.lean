import Aggregate.Circuit.Statement.Fidelity.Elements
import Aggregate.Circuit.Statement.Fidelity.Joint
import Aggregate.Circuit.Statement.Fidelity.Opening
/-! # The inner proof's opening in the circuit: its steps and what the rows force

This module lists the transcript steps that the opening of section 9 of specs/aggregate-inner-proof.md takes when the
outer circuit runs it. It also fixes when a schedule fits the opening's parameters and when an opened row climbs to
its cap. It states that the circuit's rows force the opening to run to its end. Trees 1 to 3 are the oracles O1, O2
and O3, and trees 4 and 5 are the two levels. -/
open Aggregate.Iop.Fields Aggregate.Iop.Inner

open Classical Finset

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fidelity.Top (PcsClaim Tied IsClaim IsPoint)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4)

/-- Reads the word `k` as a number below 2^64. It returns some `n` with `X.wd n = k`, or 0 if there is none. -/
noncomputable def number (k : K) : Fin (2 ^ 64) :=
  if h : ∃ n : Fin (2 ^ 64), X.wd n = k then h.choose else 0

/-- The step of ReadList(n): a message of `n` elements of E_4 in limb-major order, where limb `l` of element `i` is word
`n * l + i`. A missing word reads as 0, and `parse` turns the elements into the step's value. -/
noncomputable def listed {M : Type} (n : ℕ) (parse : (ℕ → E4) → M) : Step K :=
  .msg [.list n] fun ws => parse fun i => Ran.e4 fun l => ws.getD (n * l + i) 0

/-- The steps of `n` Plain rounds. Each round reads the two elements c0 and c2 of E_4, then squeezes four words for the
challenge y. The value of the draw is a pair: y and the element in the next four words, which a later `.more 4` step
may squeeze. -/
noncomputable def roundSteps : ℕ → List (Step K)
  | 0 => []
  | n + 1 => msgE X φ 2 false pair :: .draw [4] [4] (fun ws => pair (elems X φ ws)) :: roundSteps n

/-- The steps of a group's ring switch in section 9 of specs/aggregate-inner-proof.md. They draw the two challenges ch_0
and ch_1, then run `kappa` Plain rounds that give the column point cp. -/
noncomputable def switchSteps (kappa : ℕ) : List (Step K) := drawE X φ 2 pair :: roundSteps X φ kappa

/-- Splits the drawn words after a grinding nonce into the tested word, the `t` query fields and gq. With w = (t + 2) / 3
index words, query `q` takes word 1 + (q mod w), shifted right by 21 floor(q / w) and reduced modulo 2^21. The element
gq comes from the words after the index words. -/
noncomputable def fields (t : ℕ) (ws : List K) : Fin (2 ^ 64) × ((Fin t → Fin (2 ^ 21)) × E4) :=
  let w := (t + 2) / 3
  (number X (ws.getD 0 0),
    fun q => Fin.ofNat _ (number X (ws.getD (1 + q % w) 0) / 2 ^ (21 * (q / w))),
    elems X φ (ws.drop (1 + w)) 0)

/-- The steps from a grinding nonce to the folding rounds of a level. They read the nonce word of Grind in a `.skip` step
that gives no value, then draw the tested word, ceil(t / 3) index words and gq, parsed by `fields`. Then they run
`rounds` Plain rounds. -/
noncomputable def drawnSteps (t rounds : ℕ) : List (Step K) :=
  .skip [.k 1] :: .draw (1 :: List.replicate ((t + 2) / 3) 1 ++ [4]) [] (fields X φ t) ::
    roundSteps X φ rounds

/-- The steps of a level that commits to the running table of `tot` variables as tree `i`. They read its cap of 2^b
digests, with b equal to `capBits lv.queries (tot - lv.fold + lv.rate)`, draw zd and read vd. Then `drawnSteps` runs
with `t` queries and `lv.fold` rounds. -/
noncomputable def commitSteps (i : ℕ) (lv : Lvl) (tot t : ℕ) : List (Step K) :=
  .cap i (2 ^ capBits lv.queries (tot - lv.fold + lv.rate)) :: drawE X φ 1 first ::
    msgE X φ 1 false first :: drawnSteps X φ t lv.fold

/-- This list holds all steps of the opening, first group 0's u, list of 64 elements and ring switch, then group 1's u, `6
+ S.g1.kappa + S.g1.logMsg` rounds, list of 64 elements and ring switch. Level 0 then commits as tree 4, zj follows,
level 1 commits as tree 5, and the final list of `2 ^ S.last` elements and `drawnSteps` with `S.last` rounds end the
opening. A `.more 4` step squeezes each u and zj: group 0's u is dropped, and group 1's u and zj are each held by the
draw of the round before. -/
noncomputable def steps (S : Sched) : List (Step K) :=
  (.more 4 :: listed 64 (vec 64) :: switchSteps X φ S.g0.kappa) ++
  (.more 4 :: roundSteps X φ (6 + S.g1.kappa + S.g1.logMsg) ++
    listed 64 (vec 64) :: switchSteps X φ S.g1.kappa) ++
  commitSteps X φ 4 S.a S.g0.logMsg S.g0.queries ++
  .more 4 :: commitSteps X φ 5 S.b (S.g1.logMsg + 1) (S.a.queries + S.g1.queries) ++
  listed (2 ^ S.last) id :: drawnSteps X φ S.b.queries S.last

/-- The list `l` holds the column numbers `ids` in strictly rising order. Every entry of `l` is below 2^`kappa`. -/
def Lists (l : List ℕ) (ids : Finset ℕ) (kappa : ℕ) : Prop :=
  l.Pairwise (· < ·) ∧ l.toFinset = ids ∧ ∀ c ∈ l, c < 2 ^ kappa

/-- A query set of `queries` queries fits if its families are the set bits of `queries`, from the largest down. Its row
bits `n` plus its `rate` are at most 32. -/
def SetFits (n rate queries : ℕ) : Prop :=
  families queries = queries.bitIndices.reverse ∧ n + rate ≤ 32

/-- The schedule `S` states the opening's parameters `P`, with the columns `ids₂` of oracle O2 and `ids₃` of O3. Field
`ok` says that `S` passes its own check. Fields `g0` and `g1` match each group's column bits, row bits, rate and
queries, `levels` matches the two levels' (fold, rate, queries), and `pow` matches the three grinding values and makes
them positive. Field `kappas` makes both groups' column bits positive, `columns` lists group 0's columns and the
disjoint columns of O2 and O3 whose union is group 1's, and `sets` makes the four query sets fit. Field `basis` makes
table `omega` equal to the Cantor map `Fields.cm` below 2^32, and `unfrob` gives for each i < 64 the 64 words whose
(i, z) entry raised to 2^i is `Fields.β z`, as the ring switch needs. -/
structure Fits (S : Sched) (P : Open.Pins) (ids₂ ids₃ : Finset ℕ) : Prop where
  ok : S.ok = true
  g0 : P.g₀.kappa = S.g0.kappa ∧ P.g₀.logMsg = S.g0.logMsg ∧ P.g₀.rate = S.g0.rate ∧ P.q₀ = S.g0.queries
  g1 : P.g₁.kappa = S.g1.kappa ∧ P.g₁.logMsg = S.g1.logMsg ∧ P.g₁.rate = S.g1.rate ∧ P.q₁ = S.g1.queries
  levels : P.levels.map (fun l => (l.fold, l.rate, l.queries)) =
    [(S.a.fold, S.a.rate, S.a.queries), (S.b.fold, S.b.rate, S.b.queries)]
  pow : P.pow 0 = S.pow0 ∧ P.pow 1 = S.pow1 ∧ P.pow 2 = S.pow2 ∧ 0 < S.pow0 ∧ 0 < S.pow1 ∧ 0 < S.pow2
  kappas : 0 < S.g0.kappa ∧ 0 < S.g1.kappa
  columns : ∃ l₁ l₂ l₃, S.g0.oracles = [l₁] ∧ S.g1.oracles = [l₂, l₃] ∧ Lists l₁ P.ids₀ S.g0.kappa ∧
    Lists l₂ ids₂ S.g1.kappa ∧ Lists l₃ ids₃ S.g1.kappa ∧ Disjoint ids₂ ids₃ ∧ P.ids₁ = ids₂ ∪ ids₃
  sets : SetFits S.g0.logMsg S.g0.rate S.g0.queries ∧ SetFits S.g1.logMsg S.g1.rate S.g1.queries ∧
    SetFits S.g1.logMsg S.a.rate S.a.queries ∧ SetFits S.last S.b.rate S.b.queries
  basis : ∀ x < 2 ^ 32, omega X S.basis x = cm x
  unfrob : ∀ i < 64, (S.unfrob i).length = 64 ∧
    ∀ z : Fin 64, X.wd ((S.unfrob i).getD z 0) ^ 2 ^ i = β z

variable (σ : ℕ → K)

/-- For tree `i`, this gives its depth (row bits plus rate), the count of its set's queries and the count of words in a
row. Trees 1 to 3 are group 0's oracle, O2 and O3, whose rows hold their listed columns. Tree 4 is the first level and
any other number the second, whose rows hold 4 * 2^fold words. -/
def Sched.tree (S : Sched) : ℕ → ℕ × ℕ × ℕ
  | 1 => (S.g0.logMsg + S.g0.rate, S.g0.queries, (S.g0.oracles.getD 0 []).length)
  | 2 => (S.g1.logMsg + S.g1.rate, S.g1.queries, (S.g1.oracles.getD 0 []).length)
  | 3 => (S.g1.logMsg + S.g1.rate, S.g1.queries, (S.g1.oracles.getD 1 []).length)
  | 4 => (S.g1.logMsg + S.a.rate, S.a.queries, 4 * 2 ^ S.a.fold)
  | _ => (S.last + S.b.rate, S.b.queries, 4 * 2 ^ S.b.fold)

/-- The opening `o` climbs to its cap `cap`. The cap has 7 * 2^b words, where b is the tree's count of cap bits, the row
has the tree's length and the index `o.x` lies below 2^depth. The row and its siblings hash, one bit a step under the
salt, the tag and the row and node domains of `S`, to the cap's entry for `o.x`. -/
def Climbed (S : Sched) (salt : ℕ → K) (cap : List K) (o : Opening K) : Prop :=
  let t := S.tree o.tree
  let b := capBits t.2.1 t.1
  cap.length = 7 * 2 ^ b ∧ o.row.length = t.2.2 ∧ o.x < 2 ^ t.1 ∧
    Opens X salt (X.wd S.tag) S.dl S.dn (List.replicate (t.1 - b) 1) (capOf t.2.1 t.1 cap) o.x o.row o.kids

/-- The trees `e` hold, as trees 4 and 5, the caps of the two levels that the forms `r` read, mapped to words by `vk σ`.
Each row that `r` opened is marked as seen in `e` at its tree and index. Its words in `e` equal the opened words, with
zeros past their end. -/
def Shows {Row : Type} (wd : Row → ℕ → K) (e : Trees K Row) (r : Out R) : Prop :=
  e.cap 4 = r.capA.map (vk σ) ∧ e.cap 5 = r.capB.map (vk σ) ∧ ∀ o ∈ r.opened.map (Opn.read σ),
    e.seen o.tree o.x ∧ ∀ i, wd (e.row o.tree o.x) i = o.row.getD i 0

/-- Assume the model is tied to the map into E4, has its shifts, and the schedule `S` fits the parameters `P`. Then words
that meet the rows of `verify` put every opened row in a tree from 1 to 5 and make it climb to its cap: `c1`, `c2`,
`c3` for the groups, `r.capA`, `r.capB` for the levels. Moreover, for the point claim on group 0 and the nine claims
on group 1 that the forms hold, and for all trees that show the recorded rows, the machine runs `openingQ` through
`steps` to its end. -/
def OpenRowsStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (lb : R → ℕ → R) (φ : R →ₐ[K] E4) (σ : ℕ → K)
    (S : Sched) (P : Open.Pins) (ids₂ ids₃ : Finset ℕ) (salt : ℕ → Lc R) (c1 c2 c3 : List (Lc R))
    (c : PcsClaim R) (cs : List (PcsClaim R)), Tied X φ lb → Shifts X → Fits X S P ids₂ ids₃ →
    SpecT X σ (verify X.O salt S c1 c c2 c3 cs) fun m r m' =>
      (∀ o ∈ r.opened.map (Opn.read σ), 1 ≤ o.tree ∧ o.tree ≤ 5 ∧ Climbed X S (fun l => vk σ (salt l))
        (([[], c1, c2, c3, r.capA, r.capB].getD o.tree []).map (vk σ)) o) ∧
      ∀ (Row T : Type) [Inhabited Row] (wd : Row → ℕ → K) (e : Trees K Row) (out : T)
        (pc : PointClaim E4) (cl : Fin 9 → Inner.Claim E4), IsPoint φ σ P.g₀ c pc →
        List.Forall₂ (IsClaim φ σ P.g₁) cs (List.ofFn cl) → Shows σ wd e r →
        RunsQ X e (openingQ wd Ran.e4 P ids₂ ids₃ pc cl out) (steps X φ S) m out m'

/-- Assume the model is tied to the map into E4 and the schedule `S` fits the parameters `P`. Then `openingQ` takes
exactly the steps `steps X φ S`. Uniform words give each draw the distribution that its node prescribes. -/
def OpenFollowsStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] [Fintype K] (X : Model K R) (lb : R → ℕ → R) (φ : R →ₐ[K] E4)
    (S : Sched) (P : Open.Pins) (ids₂ ids₃ : Finset ℕ), Tied X φ lb →
    Fits X S P ids₂ ids₃ → ∀ (Row T : Type) [Inhabited Row] (wd : Row → ℕ → K)
      (e4 : (Fin 4 → K) → E4) (out : T) (pc : PointClaim E4) (cl : Fin 9 → Inner.Claim E4),
      FollowsQ (openingQ wd e4 P ids₂ ids₃ pc cl out) (steps X φ S)

/-- The trees of the schedule `S` are those of the inner proof `Z` in size class `c`. The tag and the row and node domains
of `S` are those of `c`. For each tree from 1 to 5, the sizes of `Z` list its cap bits, its one-bit steps and its row
length as `S.tree` gives them. -/
def Sized (S : Sched) (c : Ran.Class) (Z : Statement) : Prop :=
  S.tag = c.treeTag ∧ S.dl = c.leaf ∧ S.dn = c.node ∧ ∀ i, 1 ≤ i → i ≤ 5 →
    let t := S.tree i
    let b := capBits t.2.1 t.1
    (Ran.sizes Z)[i]? = some (b, List.replicate (t.1 - b) 1, t.2.2)

/-- This reads the rows that the forms `r` opened as openings under `σ`. It also gives the cap words of each level:
`r.capA` for tree 4 and `r.capB` for any other number. -/
noncomputable def Out.read {R : Type} [Field R] [Algebra K R] (σ : ℕ → K) (r : Out R) :
    List (Opening K) × (ℕ → List K) :=
  (r.opened.map (Opn.read σ), fun i => (if i = 4 then r.capA else r.capB).map (vk σ))

/-- Assume the model is tied to the map into E4 and has its shifts, and the opening part of `Y` is `verify`. Assume also
that `S` fits the parameters that `Z` pins and has the trees of `Z` in size class `c`. Then the circuit's opening
meets the joint condition that the inner verifier's top layer takes of the opening, with the rows and caps of
`Out.read` and the steps `steps X φ S`. -/
def OpenJointStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (lb : R → ℕ → R) (φ : R →ₐ[K] E4) (σ : ℕ → K)
    (Q : Type) (Y : Top.Parts R Q (Out R)) (S : Sched) (c : Ran.Class) (Z : Statement) (salt : ℕ → Lc R),
    Tied X φ lb → Shifts X → Y.opening = verify X.O salt S →
    Fits X S (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃ → Sized S c Z →
    Top.OpeningOk X φ σ Y Z c (fun l => vk σ (salt l)) (Out.read σ) (steps X φ S)

end Aggregate.Iop.Fidelity.Opening
