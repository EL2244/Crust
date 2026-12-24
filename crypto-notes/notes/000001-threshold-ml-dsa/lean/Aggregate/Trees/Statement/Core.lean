import Aggregate.Circuit.Statement.Fidelity.FoldMeaning
import Aggregate.Circuit.Statement.Fidelity.OpeningMeaning
import Aggregate.More.Statement
import Aggregate.More.Statement.Scalar
import Aggregate.Trees.Statement.Recorder
open Aggregate.Flat3 Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields Aggregate.Iop.Inner.Open

/-!
# The verifier of a middle proof inside a circuit: what its rows force

`middleQ` lists the check of a middle proof with its two committed trees, and `steps` names the words that each of its
nodes takes from the transcript. Words that meet the rows of the recorded verifier give a run of this listing under the
inner hash, on rows that climb to their caps, unless two different rows are opened at one place. The verifier defers one test. It reads the value of the system's matrices
at a point, and hands on the point and the value as its fresh claim. So the run holds for all matrices that have this
value there. The fold of claims is read in the same way. The permutation is any function here, and no claim speaks of
its security.
-/

noncomputable section
namespace Aggregate.Tree.Core
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Top (Tied)
open Aggregate.More (Linear powers Pinned middles)
open Aggregate.Flat3 (bind)
open Aggregate.Iop.Fields (K E4 cm)

/-! ## The listing with its trees -/
section Listing
variable {Row : Type} (wd : Row → ℕ → K) (S : More.System K E4) (y : Pinned)

/-- The rounds before the opening. -/
def frontP : Prot (Linear E4) :=
  (More.Bare.layers S.ly).bind fun o => draw ((E4 × E4) × E4) fun d =>
  More.rest S (ringClaim S.β d.1 o.2, Open.ringWeight S.ly.mu d.1 o.1) (0, 0) (powers d.2)

/-- The opening. Tree 0 holds the table, and tree 1 the folded table. After the last round the prover sends the value
of the matrices, and the listing takes the true value in its place. -/
def openingQ (c : Linear E4) : Iop Row Unit :=
  let c₀ := y.plan.c₀; let c₁ := y.plan.c₁
  .after (Flat3.bind c₀.n y.plan.k₀ c.1 0) fun o =>
  .commit 1 Unit fun _ => .after (draw E4 fun z => send E4 fun v => ret (z, v)) fun s =>
  .after (queries y.plan.g₀ c₀.queries fun fld (γ : E4) => ret (fld, γ)) fun d =>
  let xs (i : Fin c₀.queries) := c₀.pos i (d.1 i)
  .read 0 _ xs fun rows =>
  .after (Flat3.bind c₁.n y.plan.k₁ (o.1 + d.2 * s.2 + ∑ i : Fin c₀.queries, d.2 ^ (c₀.queries + 1 - i) *
    Open.ext y.plan.k₀ (fun j => if j < y.cols then algebraMap K E4 (wd (rows i) j) else 0) (drop c₀.n o.2)) 0) fun o' =>
  .send (Fin (2 ^ c₁.n) → E4) fun fin =>
  .after (queries y.plan.g₁ c₁.queries fun fld (γ : E4) => ret (fld, γ)) fun d' =>
  let xs' (i : Fin c₁.queries) := c₁.pos i (d'.1 i)
  .read 1 _ xs' fun rows' =>
  let w r := let p := Open.mix c₁.n r o'.2
    c.2 (Open.mix c₀.n p o.2) + (More.queried cm c₀.n _ 1 xs 0 d.2).2 p + d.2 * eqPt c₀.n (fun b => s.1 ^ 2 ^ (c₀.n - 1 - b)) p +
      (More.queried cm c₁.n _ 0 xs' 0 d'.2).2 r
  .after ((Flat3.bind 0 c₁.n (o'.1 + ∑ i : Fin c₁.queries, d'.2 ^ (c₁.queries + 0 - i) *
      Open.ext y.plan.k₁ (fun j => Ran.e4 fun l => wd (rows' i) (4 * j + l)) (drop c₁.n o'.2)) 0).bind fun e =>
    send E4 fun _ => check (w e.2 * Open.ext c₁.n (pt0 fin) e.2 = e.1) (ret ())) fun u => .done (some u)

/-- The check of a middle proof, after the cap of tree 0. -/
def middleQ : Iop Row Unit := .after (frontP S) (openingQ wd y)
end Listing

/-! ## The words of each node -/
variable {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4)

/-- A message of `n` elements and one coin. -/
def turn {M : Type} (n : ℕ) (parse : (ℕ → E4) → M) : List (Step K) := [msgE X φ n false parse, drawE X φ 1 first]
/-- The first three elements. -/
def triple (v : ℕ → E4) : E4 × E4 × E4 := (v 0, v 1, v 2)
/-- The steps of the Keccak layers, of the rounds on rows, of `n` plain rounds and of a level's nonce and queries. -/
def layerSteps (ly : Layout) : List (Step K) :=
  ((drawE X φ 2 pair :: (((List.range (9 + ly.fv)).flatMap fun k =>
    turn X φ (degree ly.lu ly.lf k) (vec (degree ly.lu ly.lf k))) ++ turn X φ 5 (vec 5))) ++
  [4, 3, 2, 1, 0].flatMap fun _ => ((List.range (9 + ly.fv)).flatMap fun k =>
    if k < 9 then turn X φ 3 triple else turn X φ 2 (vec 2)) ++ turn X φ 5 (vec 5)) ++
  (((List.range (6 + ly.lf)).flatMap fun _ => turn X φ 2 pair) ++ [listed 64 (vec 64)])
@[inherit_doc layerSteps] def rowSteps : ℕ → List (Step K)
  | 0 => []
  | k + 1 => (if 5 ≤ k then turn X φ 2 pair else turn X φ 3 triple) ++ rowSteps k
@[inherit_doc layerSteps] def plainSteps : ℕ → List (Step K)
  | 0 => []
  | n + 1 => turn X φ 2 pair ++ plainSteps n
@[inherit_doc layerSteps] def askSteps (t : ℕ) : List (Step K) :=
  [.skip [.k 1], .draw (1 :: List.replicate ((t + 2) / 3) 1 ++ [4]) [] (Opening.fields X φ t)]
/-- The steps before the opening. Coins with no message between them belong to one node. The last coin of the second
such node is never squeezed. -/
def frontSteps (ly : Layout) : List (Step K) :=
  layerSteps X φ ly ++ drawL X φ 2 pair [4] (fun ws => first (elems X φ ws)) :: .more 4 :: (rowSteps X φ ly.m ++
    [msgE X φ 3 false triple,
      drawL X φ 2 (vec 2) [4, 4, 4, 4] fun ws => (first (elems X φ ws), vec 3 (elems X φ (ws.drop 4))),
      .more 4, .more 4, .more 4])
/-- All steps. A cap has 128 digests. -/
def steps (y : Pinned) : List (Step K) :=
  frontSteps X φ y.ly ++ (plainSteps X φ y.plan.k₀ ++ .cap 1 128 :: ([drawE X φ 1 first, msgE X φ 1 false first] ++
    (askSteps X φ y.plan.c₀.queries ++ (plainSteps X φ y.plan.k₁ ++ listed (2 ^ y.plan.c₁.n) (vec (2 ^ y.plan.c₁.n)) ::
      (askSteps X φ y.plan.c₁.queries ++ (plainSteps X φ y.plan.c₁.n ++ [msgE X φ 1 false first]))))))

/-! ## A run on words -/

/-- What a run holds beside the statement and the fresh claim: the table number, the word after the statement, the words
of both caps, the opened rows and the machine at the end. -/
structure Run where
  code : ℕ
  extra : K
  cap : ℕ → List K
  opened : List (Opening K)
  last : Mach K

/-- The row has the length of its tree and climbs to its entry of the cap, whose words stand in the order sent. -/
def Climbed (y : Pinned) (salt : ℕ → K) (tag : K) (cap : List K) (o : Opening K) : Prop :=
  let c := if o.tree = 0 then y.plan.c₀ else y.plan.c₁
  o.tree ≤ 1 ∧ o.row.length = (if o.tree = 0 then y.cols else 4 * 2 ^ y.plan.k₁) ∧ o.x < 2 ^ (c.n + c.rate) ∧
    Opens X salt tag 1 2 (List.replicate (c.n + c.rate - 7) 1) (capOrder (digestsOf 128 cap)) o.x o.row o.kids

/-- The listing accepts the statement `stmt` under the salt. It leaves out tests that a coin or a value is not zero, and
it reads the point only through the matrices. It leaves the fresh claim that the matrices have the value `v` at the point `P`. Word 0 is 1, words 23 to 31 are zero, and the level is an
odd number below 2^16, which tags the transcript and the trees. -/
def CoreRan (y : Pinned) (salt : ℕ → K) (stmt : List K) (P : List E4) (v : E4) (t : Run) : Prop :=
  let tag := stmt.getD 1 0
  stmt.head? = some 1 ∧ (∀ i, 23 ≤ i → i < 32 → stmt[i]? = some 0) ∧ (∃ n < 2 ^ 16, Odd n ∧ tag = word n) ∧
  t.code ≤ 1 ∧ P.length = 45 ∧ P.drop 41 = [(t.code : E4), 0, 0, 0] ∧ (∀ i ≤ 1, (t.cap i).length = 7 * 128) ∧
  (∀ o ∈ t.opened, Climbed X y salt tag (t.cap o.tree) o) ∧
  ∀ Ms (Row : Type) (wd : Row → ℕ → K) (e : Trees K Row), (y.system t.code Ms stmt).sys.tabLam 0 (P.getD · 0) = v →
    e.cap 1 = t.cap 1 → (∀ o ∈ t.opened, e.seen o.tree o.x ∧ ∀ i, wd (e.row o.tree o.x) i = o.row.getD i 0) →
    RunsQ X e (middleQ wd (y.system t.code Ms stmt) y) (steps X φ y)
      (Ran.started X salt tag (word t.code :: stmt.tail ++ [t.extra]) (t.cap 0)) () t.last

/-- The run that the words `σ` give to the recorded forms. -/
def Out.read (σ : ℕ → K) (o : Out R) : Run :=
  ⟨Ran.num (vk σ o.code), vk σ o.extra, fun i => (if i = 0 then o.cap else o.cap').map (vk σ), o.opened.map (Opn.read σ),
    view X σ o.last⟩

/-- The middle system of a size. -/
def pinned (c : Rec.Size) : Pinned := middles.getD (if c.lc = 8 then 0 else 1) ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0,
  ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, false⟩

/-- **The rows force the verifier.** -/
def RowsStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (lb : R → ℕ → R) (φ : R →ₐ[K] E4) (σ : ℕ → K) (salt : ℕ → Lc R),
    Tied X φ lb → Shifts X → ∀ c ∈ Rec.sizes, Spec X σ (core X.O salt c.kind) fun o =>
      o.stmt.length = c.kind.len ∧ (∀ a ∈ o.stmt, IsWord σ a) ∧ CoreRan X φ (pinned c) (fun l => vk σ (salt l))
        (o.stmt.map (vk σ)) (o.fresh.1.map (Walk.val φ σ)) (Walk.val φ σ o.fresh.2) (o.read X σ)

/-- **The listing takes these steps,** each draw has the law of its node, and each draw ends a round. -/
def FollowsStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] [Fintype K] (X : Model K R) (lb : R → ℕ → R) (φ : R →ₐ[K] E4), Tied X φ lb →
    ∀ y ∈ middles, Sound 1 (steps X φ y) ∧
      ∀ ty Ms stmt (Row : Type) (wd : Row → ℕ → K), FollowsQ (middleQ wd (y.system ty Ms stmt) y) (steps X φ y)

/-- **The listing is the one of the rounds' theorem.** If no table near the word of tree 0 is a witness, each round errs
with at most 2^-218. -/
def DoomedStmt : Prop :=
  ∀ y ∈ middles, ∀ ty Ms stmt (Row : Type) (wd : Row → ℕ → K) (ws : ℕ → ℕ → Row),
    y.Lost ty Ms stmt (fun x => wd (ws 0 x)) → Doomed (ENNReal.ofReal ((1 / 2 ^ 218 : ℚ) : ℝ)) (fun _ => True)
      ((middleQ wd (y.system ty Ms stmt) y).tree ws)

/-! ## The fold -/

/-- The fold of `J` claims with a round for each of the 45 coordinates. -/
abbrev folding (J : ℕ) : More.Fold := ⟨20, 19, none, J⟩
/-- Under the salt, the tag `lv XOR 1` and the key `kk`, the fold of the claims `(P j, v j)` returns `out` and leaves the
machine `m`. -/
def Folded (salt : ℕ → K) (lv : K) (kk : List K) {J : ℕ} (P : Fin J → Fin 45 → E4) (v : Fin J → E4)
    (out : (Fin 45 → E4) × E4) (m : Mach K) : Prop :=
  (1 ≤ J ∧ J < 2 ^ 16) ∧ ∃ ls, Fold.Spelled X φ P v ls ∧
    Runs X (ClaimFold.foldTree (folding J).order.toFinset (folding J).fix (folding J).order P v) (Fold.steps X φ 45)
      (Fold.opened X salt lv kk ls) out m

/-- **The rows force the fold.** Its output is the accumulator in the circuit's own statement, whose words 23 to 31 are
zero. -/
def FoldStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (σ : ℕ → K) (level : Lc R) (key : List (Lc R))
    (claims : List (Fidelity.Claim R)), X.wd 0 = 0 → Spec X σ (foldAll X.O Rec.stack level key claims) fun t =>
      (∀ c ∈ claims, c.1.length = 45) ∧ (∀ a ∈ level :: key, IsWord σ a) ∧ (∀ i, 23 ≤ i → i < 32 → σ (stmt i) = 0) ∧
      Folded X φ (fun l => σ (stmt (16 + l))) (vk σ level) (key.map (vk σ))
        (fun (j : Fin claims.length) k => Walk.val φ σ (claims[j].1.getD k [])) (fun j => Walk.val φ σ claims[j].2)
        (Fold.acc X φ σ 45) (view X σ t)

end Aggregate.Tree.Core
