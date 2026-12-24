import Aggregate.Flat3.Statement.Systems
import Aggregate.Outer.Statement.Transcript
import Common.Laws
open Aggregate.Iop.Compile

/-!
# The transcript and the trees at category 3

A nonce is the next proof word, and it ends its message. One interpreter runs any check along
its steps.
-/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut)

/-- A value of the hash has the 8 words of a chaining value and then the stream of draws. -/
abbrev Val : Type := Fin 216 → Word
variable [F : Frame]
/-- A digest. -/
abbrev Dig : Type := Fin F.hw → Word
/-- The types of the game's cells. -/
abbrev Srt : Sorts :=
  { Row := Words Nw, Msg := Words Nw, Keys := Words Nw, Dig := Dig, CV := Fin 8 → Word, Val := Val, Y := Fin 208 → Word
    Wit := Option (Inner.Tab K), zero := 0 }
omit F in
/-- The chaining value, the digest and the stream in a value of the hash. -/
def cv (u : Val) : Fin 8 → Word := fun j => u (Fin.castLE (by norm_num) j)
@[inherit_doc cv]
def dig (u : Val) : Dig := fun j => u (Fin.castLE (F.small.trans (by norm_num)) j)
omit F in
@[inherit_doc cv]
def stream (u : Val) : Fin 208 → Word := fun j => u (Fin.natAdd 8 j)

/-- A program that calls the hash and ends with an output. -/
abbrev Calls (O : Type) : Type _ := Common.Prog (Cell Srt) (fun _ => Val) O

/-- The system's byte, the rounds that have ended, the last round's value, and the words absorbed since. -/
structure Link where
  cls : Cls
  past : Option (Chain Srt)
  val : Val
  msg : List Word
/-- The chain with the open round as its last. -/
def Link.next (l : Link) : Chain Srt :=
  l.past.elim (.first l.cls (cut l.msg)) fun ch => .next ch (ch.num + 1) (cv l.val) (cut l.msg)
/-- The open round ends with the value `u`. -/
def Link.closed (l : Link) (u : Val) : Link := ⟨l.cls, some l.next, u, []⟩

/-- The transcript, the words not read yet, and the rows and nodes hashed. -/
structure Tx where
  link : Link
  rest : List Word
  rows : Compile.Tree → Index → Option (Words Nw)
  nodes : Pos → Option (Dig × Dig)

/-- A step of the check. It refuses, or it gives a value and the next state. -/
def Act (A : Type) : Type _ := Tx → Calls (Option (A × Tx))
instance : Monad Act where
  pure a := fun t => .ret (some (a, t))
  bind a k := fun t => (a t).bind fun r => r.elim (.ret none) fun x => k x.1 x.2
/-- Refuses; refuses unless `p`; absorbs words that the check knows. -/
def refuse {A : Type} : Act A := fun _ => .ret none
@[inherit_doc refuse]
def need (p : Prop) : Act Unit := if p then pure () else refuse
@[inherit_doc refuse]
def absorb (w : List Word) : Act Unit := fun t => .ret (some ((), { t with link.msg := t.link.msg ++ w }))
/-- `n` proof words, not absorbed. -/
def hint (n : ℕ) : Act (List Word) := fun t =>
  .ret (if n ≤ t.rest.length then some (t.rest.take n, { t with rest := t.rest.drop n }) else none)
/-- `n` proof words, absorbed. -/
def recv (n : ℕ) : Act (List Word) := do
  let w ← hint n
  absorb w
  pure w
/-- The nonce if `g` is not zero, the call that ends the round, and a run of draws read by `d`. A run of more than 208
words is refused, and no system has one. -/
def draws {C : Type} (g : ℕ) (d : Decode C) : Act C := do
  let _ ← recv (min g 1)
  fun t => if h : d.w ≤ 208 then .ask t.link.next.last fun u => .ret (some
    (d.pad 208 h (stream u), { t with link := t.link.closed u })) else .ret none

/-- The call on a row, and the call on a node. -/
def hashLeaf (tree : Compile.Tree) (x : ℕ × List Word) : Act (ℕ × Dig) := fun t =>
  .ask (.leaf tree (leaf x.1) (cut x.2)) fun u => .ret (some ((x.1, dig u),
    { t with rows := fun i j => if i = tree ∧ j = leaf x.1 then some (cut x.2) else t.rows i j }))
@[inherit_doc hashLeaf]
def hashNode (tree : Compile.Tree) (h : ℕ) (x : ℕ × Dig × Dig) : Act (ℕ × Dig) := fun t =>
  let p : Pos := ⟨tree, Fin.ofNat _ h, leaf x.1⟩
  .ask (.node p x.2.1 x.2.2) fun u => .ret (some ((x.1, dig u),
    { t with nodes := fun q => if q = p then some x.2 else t.nodes q }))
/-- A digest with its sibling from the proof. -/
def beside (a : ℕ × Dig) : Act (ℕ × Dig × Dig) := do
  let w ← hint F.hw
  let s : Dig := fun i => w.getD i 0
  pure (a.1 / 2, if a.1 % 2 = 0 then (a.2, s) else (s, a.2))
/-- The inputs of the nodes above digests at rising indices. -/
def paired : List (ℕ × Dig) → Act (List (ℕ × Dig × Dig))
  | [] => pure []
  | [a] => do pure [← beside a]
  | a :: b :: l => if a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then do pure ((a.1 / 2, a.2, b.2) :: (← paired l))
    else do let p ← beside a; pure (p :: (← paired (b :: l)))
/-- The rows at rising indices open under the root. -/
def climb (tree : Compile.Tree) (depth : ℕ) (rows : List (ℕ × List Word)) (root : Dig) : Act Unit := do
  let top ← (List.range' 1 depth).foldlM (fun known h => do (← paired known).mapM (hashNode tree h))
    (← rows.mapM (hashLeaf tree))
  need (top.map Prod.snd = [root])

omit F in
/-- One check and then another. -/
def andThen {Row A B : Type} : Iop Row A → (A → Iop Row B) → Iop Row B
  | .done none, _ => .done none
  | .done (some a), k => k a
  | .send M c, k => .send M fun m => andThen (c m) k
  | .commit i M c, k => .commit i M fun m => andThen (c m) k
  | .chal C μ c, k => .chal C μ fun x => andThen (c x) k
  | .read i t xs c, k => .read i t xs fun rows => andThen (c rows) k

/-- A check along its steps, with the grinding value of each run of draws and the roots read so far. An opening takes
the rows at the distinct positions, in rising order, and then their siblings. What follows is a function
of the output and of the roots read so far. -/
def playOn {A B : Type} (p : Plan) (next : A → (ℕ → Dig) → Act B) : Iop F.Row A → List Step → List ℕ → (ℕ → Dig) → Act B
  | .done o, _, _, roots => o.elim refuse (next · roots)
  | .read i _ xs k, ss, gs, roots => do
    let rows ← ((univ.image xs).sort (· ≤ ·)).mapM fun x => do pure (x, ← hint (p.width i))
    climb (F.tree i) (p.depth i) rows (roots i)
    playOn p next (k fun h => F.row i ((rows.lookup (xs h)).getD [])) ss gs roots
  | .send M k, .msg (M := M') d :: ss, gs, roots => if h : M' = M then
    recv d.w >>= fun w => playOn p next (k (cast h (d.run fun i => w.getD i 0))) ss gs roots else refuse
  | .commit i M k, .msg (M := M') d :: ss, gs, roots => if h : M' = M then recv d.w >>= fun w =>
    playOn p next (k (cast h (d.run fun i => w.getD i 0))) ss gs (Function.update roots i fun j => w.getD j 0) else refuse
  | .chal C _ k, .draw (C := C') d :: ss, g :: gs, roots =>
    if h : C' = C then draws g d >>= fun c => playOn p next (k (cast h c)) ss gs roots else refuse
  | _, _, _, _ => refuse
/-- The interpreter, which returns the output. -/
def play {A : Type} (p : Plan) : Iop F.Row A → List Step → List ℕ → (ℕ → Dig) → Act A := playOn p fun a _ => pure a

end Aggregate.Flat3
