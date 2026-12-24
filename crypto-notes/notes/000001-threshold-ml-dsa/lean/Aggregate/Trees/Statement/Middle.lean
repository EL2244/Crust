import Aggregate.Trees.Statement.Form
open Aggregate.Iop.Fields Aggregate.Iop.Inner Compressed

/-!
# Middle proofs on a record of calls of the inner hash

This file reads a transcript as a middle proof. It shows that an accepted child in the tree game gives an accepted run
on the calls of its verifier, and that outside a bad event a table near the committed word meets the middle system. It
bounds the bad event where the inner hash is ideal.

The committed word is read from a record of the prover's calls, down from the cap of the first tree. The circuits
evaluate a fixed hash, which an adversary computes with no recorded call. So this reading is no extractor for the premise
`Witnessed`. The bound is evidence for that premise, and no theorem joins it to the bound on forgers. The list of near
tables is given as a set, with no decoder.
On the built hash two free calls give a collision, since the permutation can be inverted. So the events have content
only on the calls of a node, whose transcripts start at the salt. A challenger does not decide that no table or witness exists.
-/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Walk Aggregate.Tree.Rec Aggregate.Descent
open Aggregate.Iop.Fidelity.Shown (sorts cut)
open Aggregate.Iop.Fidelity.Built (asked chainOf cell)
open Aggregate.Iop.Fidelity.OneMessage (wordAt)
open Aggregate.Iop.Fields (K E4)

variable (c : Size) (Ms : ℕ → Fin 4 → ℕ → ℕ → E4)
/-- The steps of the verifier. The first message holds the table number, the statement after word 0, one more word and
the cap of the first tree. -/
abbrev Rec.Size.steps : List (Step K) := Core.steps limbs embAlg (Core.pinned c)
@[inherit_doc Rec.Size.steps] def Rec.Size.first : ℕ := c.kind.len + 897
/-- The counts of words in the calls of each round, and the words of the message of round `r`. -/
def Rec.Size.cuts : List (List ℕ) :=
  (Shown.dry c.steps (Ran.started limbs 0 0 (List.replicate (c.kind.len + 1) 0) (List.replicate 896 0))).ended.reverse.map
    fun r => r.reverse.map List.length
@[inherit_doc Rec.Size.cuts] def Rec.Size.said (r : ℕ) (m : sorts.Msg) : List K := Shown.unfill (c.cuts.drop r) m.1.reverse
/-- The round of the second tree's cap, and its place in the message. -/
def Rec.Size.second : ℕ × ℕ := let x := (sites 0 c.first c.steps).headD 0; (x.2.1, x.2.2.1)
/-- The two binary trees under the tag of the transcript, with caps of 128 digests. -/
def Rec.Size.trees (tag : K) : List (WalkGame.Shape sorts) := let y := Core.pinned c
  [⟨0, 0, 7, List.replicate 14 1, (tag, 1), (tag, 2), y.cols⟩, ⟨c.second.1, 0, 7, List.replicate 12 1, (tag, 1), (tag, 2), 128⟩]
/-- The system that a start cell names: the table by its number, on the statement. -/
def systemOf (st : Start sorts) : More.System K E4 := let w := c.said 0 st.msg
  (Core.pinned c).system (Ran.num (w.getD 0 0)) Ms (1 :: cut w 1 (c.kind.len - 1))
/-- A table in the list of the word `rows` meets the system. -/
def Near (S : More.System K E4) (rows : ℕ → sorts.Ws) : Prop := let y := Core.pinned c
  ∃ a ∈ listAt cm y.plan.group (range y.cols) fun x => wordAt (rows x), S.sys.Witness (y.plan.words a)
/-- How cells are read as a middle proof. -/
def middleReading : WalkGame.Reading sorts (List (List K)) (Fin 224 → K) Unit where
  admits st := (c.said 0 st.msg).length = c.first ∧ Ran.num ((c.said 0 st.msg).getD 0 0) ≤ 1
  weight _ := 0
  room _ := 0
  rounds _ := Walk.rounds c.steps
  dg _ := 0
  trees st := c.trees st.tag
  q st _ := Shown.reread (readQ (Core.middleQ wordAt (systemOf c Ms st) (Core.pinned c)) c.steps c.first) c.cuts
  items m _ := m.1.reverse
  stream v := v.2
  caps _ r m := (Ran.entries 1 (cut (c.said r m) (if r = 0 then c.kind.len + 1 else c.second.2) 896)).map (Shown.digest · 0)
  good _ _ := True
  derived _ _ := True
  found st rows _ _ := Near c (systemOf c Ms st) rows
  holds st _ _ := ∃ W, (systemOf c Ms st).sys.Witness W
  fill := default
  hw := 7
/-- The game of middle proofs. No tree is registered. -/
def middleGame : Game sorts :=
  { OneMessageWalk.game (middleReading c Ms) (1 / 2 ^ 218) (Shown.base PinsTie.doms) with isCom _ _ := False }
/-- The rows of the first tree as the database `D` defines them. -/
def committed (D : DB (Cell sorts) sorts.Val) (st : Start sorts) : ℕ → sorts.Ws :=
  (middleReading c Ms).rows st ((middleGame c Ms).words D (.first st)) 0
/-- The bad event: a collision, or a run that is accepted on the recorded calls `R` while the word that the database `D`
defines has no near table that meets the system. For a classical prover `D` is the record of all its calls. -/
def Unknown (R D : DB (Cell sorts) sorts.Val) : Prop := let G := middleGame c Ms
  G.system.ST R ∨ G.system.ST D ∨
    ∃ r, G.Accepted R r ∧ ¬ Near c (systemOf c Ms r.chain.start) (committed c Ms D r.chain.start)

/-- The transcript of a child's verifier, and all its calls. -/
def childChain (pub : Size × List ℕ) (π : MiddleRun) : Chain sorts :=
  chainOf limbs (fun i => saltIn pub i) (numbers π.words 1) π.run.last
@[inherit_doc childChain] def childCalls (pub : Size × List ℕ) (π : MiddleRun) : List (Cell sorts) :=
  let hash := cell (fun i => saltIn pub i) (numbers π.words 1)
  (childChain pub π).prefixes.map Chain.last ++ π.run.opened.flatMap fun o => hash 1 o.row :: o.kids.map (hash 2)

/-- **An accepted child has a witness, outside the bad event.** Let the lists pass their tests, and let a child pass its
verifier with a true fresh claim. Its calls then hold a collision or an accepted run. Outside the bad event, a table near the committed word meets the
middle system on the child's statement. This covers each accepted child of the tree game. -/
def MiddleShown : Prop := ∀ f : Files, f.Tested → ∀ (x : (parts f.entries).Middle) (π : MiddleRun × Size × Evaluation) s more,
  let c := x.pub.1; let G := middleGame c (f.matrices c); let y := Core.pinned c
  let R := asked limbs (childCalls x.pub π.1 ++ more); let ch := childChain x.pub π.1
  let shown := (G.system.ST R ∨ ∃ opened, G.Accepted R ⟨ch, [], default, opened⟩) ∧
    ∀ D, ¬ Unknown c (f.matrices c) R D → ∃ a ∈ listAt cm y.plan.group (range y.cols)
      fun i => wordAt (committed c (f.matrices c) D ch.start i), Satisfies f (.middle x π s) (y.plan.words a)
  (c ∈ sizes → Checked f.entries (x, π) → (parts f.entries).holds π.2 → shown) ∧
    ∀ j r n, Accepted (shape f) j ⟨r, n, .middle x π s⟩ → x.level = j + 1 → shown

/-- **The bad event under an ideal hash,** for each size class and a program with `q` calls in superposition in `d` layers
and `n` classical calls. In the quantum bound `D` is the measured database. -/
def IdealMiddle : Prop := ∀ c ∈ sizes, ∀ Ms (Mem : Type) [Fintype Mem] [Fintype (Cell sorts)] [Fintype sorts.Val] k
    (A : Prog (Cell sorts) sorts.Val Mem k) ψ (q d n : ℕ), A.Caps q d n → mass ψ = 1 →
  (q = 0 → A.prob ψ (fun D => Unknown c Ms D D) ≤ n / 2 ^ 218 + 161 * n ^ 2 / 2 ^ 449) ∧
    ∀ a e : ℝ, 0 < a → 0 < e → Chains.measured A ψ (Unknown c Ms) ≤ yBound InnerGame.nums q d n (n / 2 ^ 218) a e ^ 2

/-- **Controls.** An empty record is not bad. An accepted run on a statement with no witness is bad under each database.
Both parts follow from the definition, and no theorem shows an accepted run at any matrices. -/
def MiddleControls : Prop := ∀ c Ms, ¬ Unknown c Ms (fun _ => none) (fun _ => none) ∧
  ∀ R D r, (middleGame c Ms).Accepted R r → (¬ ∃ W, (systemOf c Ms r.chain.start).sys.Witness W) → Unknown c Ms R D

end Aggregate.Tree
