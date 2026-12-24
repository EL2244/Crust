import Aggregate.Flat3.Statement.Words
import Aggregate.High.Statement.Systems
import Aggregate.Registered.Statement.Field
open Aggregate.Flat3 Aggregate.Iop.Inner.Open Aggregate.Iop.WordReading Aggregate.Registered

/-!
# The outer proof near category 3: the listing with its trees

The rounds are those of `More.high`. Here the committed words are read at the drawn rows alone, and each message and
each run of draws has its words. The first tree holds the table, and the second one the folded table.
-/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Flat3 (bind bindSteps el els two4 three4 list4)
open Aggregate.More (Linear powers limbs queried)
open Aggregate.Registered (E3 mod3 e3 elemOf listOf)
open Aggregate.Iop.Fields (K E4 cm)

/-! ## The rounds -/

/-- The powers `1, Z, Z^2` as a basis of the field of three words. -/
def limbBasis : Module.Basis (Fin 3) K E3 :=
  (AdjoinRoot.powerBasis' mod3_monic).basis.reindex (finCongr mod3_natDegree)

variable (X : More.System K E4) (y : More.Pinned)
/-- The rounds before the opening: the sample, the Keccak layers, the rows and the batch. -/
def front : Prot (Linear E4) :=
  draw E4 fun z => send E4 fun v => (Keccak.step3 (E := E3) X.ly).bind fun o => draw ((Fin 8 → E4) × E4) fun d =>
  More.rest X (limbs X.β limbBasis X.ly.mu (pt0 d.1) o.1 o.2) (v, eqPt X.ly.mu (powers z)) (powers d.2)

/-- What the check holds when the rows of the second tree are drawn: the claim with its weight, the coins that fold a
row, the last table and the rows. -/
structure Last where
  claim : Linear E4
  (coins table : ℕ → E4)
  rows : Fin y.plan.c₁.queries → Fin (2 ^ (y.plan.c₁.n + y.plan.c₁.rate))
/-- The opening up to that point. -/
def upTo (c : Linear E4) : Iop (ℕ → E4) (Last y) :=
  let c₀ := y.plan.c₀; let c₁ := y.plan.c₁
  .after (Flat3.bind c₀.n y.plan.k₀ c.1 0) fun o =>
  .commit 1 Unit fun _ => .after (draw E4 ret) fun z => .send E4 fun v =>
  .after (ground y.plan.g₀ ((Fin c₀.queries → Fin (2 ^ (c₀.n + c₀.rate))) × E4) ret) fun d =>
  .read 0 c₀.queries (fun i => d.1 i) fun rows =>
  let sum := ∑ i : Fin c₀.queries, d.2 ^ (c₀.queries + 1 - i) *
    Open.ext y.plan.k₀ (fun j => if j < y.cols then rows i j else 0) (drop c₀.n o.2)
  .after (Flat3.bind c₁.n y.plan.k₁ (o.1 + d.2 * v + sum) 0) fun o' =>
  let w r := let p := Open.mix c₁.n r o'.2
    c.2 (Open.mix c₀.n p o.2) + (queried cm c₀.n _ 1 (fun i => d.1 i) 0 d.2).2 p +
      d.2 * eqPt c₀.n (fun b => z ^ 2 ^ (c₀.n - 1 - b)) p
  .send (Fin (2 ^ c₁.n) → E4) fun fin =>
  .after (ground y.plan.g₁ (Fin c₁.queries → Fin (2 ^ (c₁.n + c₁.rate))) ret) fun xs =>
  .done (some ⟨(o'.1, w), drop c₁.n o'.2, pt0 fin, xs⟩)
/-- The value of the last table's codeword at row `x`. -/
def Last.code (a : Last y) (x : ℕ) : E4 := enc y.plan.c₁.n a.table (Open.pts E4 cm x)
/-- The rest. Each row of the second tree must fold to that value. After the last rounds the prover sends the value of
the system's matrices, and the listing takes the true value in its place. -/
def finish (a : Last y) : Iop (ℕ → E4) Unit :=
  .read 1 _ (fun i => a.rows i) fun rows => .after (check (∀ i, Open.ext y.plan.k₁ (rows i) a.coins = a.code y (a.rows i)) <|
    (Flat3.bind 0 y.plan.c₁.n a.claim.1 0).bind fun o => send E4 fun _ =>
    check (a.claim.2 o.2 * Open.ext y.plan.c₁.n a.table o.2 = o.1) (ret ())) fun u => .done (some u)

/-! ## The words of each step -/

/-- An element of three words, and a message, then a run of draws of the tested word and one such element. -/
abbrev el3 : Decode E3 := elemOf e3
@[inherit_doc el3]
def round3 {M : Type} (d : Decode M) : List Step := [.msg d, .draw (Decode.word.pair el3)]
/-- The steps of the Keccak layers and of the linear check. -/
def keccakSteps (ly : Layout) : List Step :=
  (.draw (Decode.word.pair (el3.pair (Decode.pi (9 + ly.fv) el3))) ::
    ((List.range (9 + ly.fv)).flatMap fun k => round3 (Decode.pi
      (if (6 ≤ k ∧ k < 9) ∨ (9 + (ly.lu - 3) ≤ k ∧ k < 9 + (ly.lu - 2 + ly.lf)) then 3 else 2) el3)) ++
    round3 (Decode.pi 5 el3)) ++
  ([4, 3, 2, 1, 0].flatMap fun _ => ((List.range (9 + ly.fv)).flatMap fun k =>
    if k < 9 then round3 (el3.pair (el3.pair el3)) else round3 (Decode.pi 2 el3)) ++ round3 (Decode.pi 5 el3)) ++
  (((List.range (6 + ly.lf)).flatMap fun _ => round3 (el3.pair el3)) ++ [.msg (Registered.listOf e3 64)])
/-- The steps of the rounds on rows. -/
def rowSteps : ℕ → List Step
  | 0 => []
  | k + 1 => (if 5 ≤ k then [.msg two4, .draw el] else [.msg three4, .draw el]) ++ rowSteps k
/-- The steps of `front`, `upTo` and `finish`. A root has six words. -/
def frontSteps (ly : Layout) : List Step := .draw el :: .msg el :: keccakSteps ly ++
  .draw ((els 8).pair el) :: (rowSteps ly.m ++ [.msg three4, .draw ((els 2).pair (el.pair (els 3)))])
@[inherit_doc frontSteps]
def upSteps : List Step :=
  let c₀ := y.plan.c₀; let c₁ := y.plan.c₁
  bindSteps el y.plan.k₀ ++ .msg (WordReading.map (Decode.pi 6 Decode.word) fun _ => ()) :: .draw el :: .msg el ::
    .draw (Decode.word.pair ((Decode.rows c₀.queries (c₀.n + c₀.rate)).pair el)) :: (bindSteps el y.plan.k₁ ++
    [.msg (list4 (2 ^ c₁.n)), .draw (Decode.word.pair (Decode.rows c₁.queries (c₁.n + c₁.rate)))])
@[inherit_doc frontSteps]
def endSteps : List Step := bindSteps el y.plan.c₁.n ++ [.msg el]
/-- For each run of draws up to the rows of the second tree, whether a nonce comes before it. -/
def nonces : List ℕ := 0 :: List.replicate (WordReading.rounds (keccakSteps y.ly)) 1 ++
  List.replicate (y.ly.m + y.plan.k₀ + 3) 0 ++ 1 :: List.replicate y.plan.k₁ 0 ++ [1]
/-- The two trees. -/
def trees : Flat3.Plan where
  trees := 2
  depth i := if i = 0 then y.plan.c₀.n + y.plan.c₀.rate else y.plan.c₁.n + y.plan.c₁.rate
  width i := if i = 0 then y.cols else 4 * 2 ^ y.plan.k₁
  queries i := if i = 0 then y.plan.c₀.queries else y.plan.c₁.queries
  round i := if i = 0 then 0 else WordReading.rounds (frontSteps y.ly) + y.plan.k₀

end Aggregate.High
