import Block.Refused.Joined.Statement
/-! # Blocks on the engine with shared matrices, for adversaries that keep an order of moves

The game of `Block.Joined` in the form that real messages compile to: a naming gives each task its matrices, and the rules around the
engine (`admit`) are gone. In their place, the entry of a session carries the number of the run of `i₀`, a block is named by this number,
and it enters only if an honest party that stores a share took it up. The claim holds for an adversary that is `Orderly`: it gives the true
number, it has no block taken up after a reply to its run, and it does not call the scheme's coin. The win is that of `Model.bearing`. -/
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Moulin Classical Block Block.Joined
open MoulinBlock.Engine (Crs Rest Draw Rules soundnessError factor)
open MoulinBlock.Engine.Shared (Naming)
open Block.Joined.Layout (overwrite)

/-! ## An order of moves -/
/-- A reply to run `c`, a command to take up the block `c`, a move that is not allowed, and all other moves. -/
inductive Mark | reply (c : ℕ) | join (c : ℕ) | bad | other
/-- No move is bad, and no block is taken up after a reply to its run. The set `D` holds the runs that had a reply. -/
def Orderly {Q α : Type} {R : Q → Type} (κ : Q → Mark) : Prog Q R α → Set ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, D => ∀ b, Orderly κ (k b) D
  | .ask x k, D => κ x ≠ .bad ∧ (∀ c ∈ D, κ x ≠ .join c) ∧ ∀ r, Orderly κ (k r) (D ∪ {c | κ x = .reply c})
def Mark.isJoin : Mark → Bool | .join _ => true | _ => false

/-! ## The game -/
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} (Q : Caps)
/-- A block takes the number of the run as its name. -/
def named (v : ℕ × Entry) (t : Job Z C R) : Entry := if t.kind matches .batch .. then { v.2 with sid := v.1 } else v.2
/-- A block was taken up by an honest party that stores a share. -/
def Taken (b : Prep) (v : ℕ × Entry) (t : Job Z C R) : Prop := t.kind matches .batch .. → v.1 ∈ b.joined
/-- The scheme's game as the protocol that follows the engine. -/
@[reducible] def rest (Z : Members) (C : Finset ℕ) (R : ℕ) : Rest (Z.setup C R) (Forgery τ) :=
  { Joined.rest Q Z C R with
    W := ℕ × Entry
    enter := fun v e w => if Taken w.1.shared.1.1 v e.t then (Joined.rest Q Z C R).enter (named v e.t) e w else pure ((), w)
    last := Refused.last Q Z C R }
abbrev face (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).face
abbrev after (Z : Members) (C : Finset ℕ) (R : ℕ) := (rest Q Z C R).after layout
/-- The final call as the written program of `Block.Joined`. -/
def draw (Z : Members) (C : Finset ℕ) (R : ℕ) : Draw (rest Q Z C R) := fun v a u out w =>
  if Taken w.1.shared.1.1 v a.t then Joined.draw Q false Z C R (named v a.t) a u out w else pure ((), w)
abbrev drawn (Z : Members) (C : Finset ℕ) (R : ℕ) := (draw Q Z C R).after layout
abbrev Play (Z : Members) (C : Finset ℕ) (R : ℕ) := Engine.Move (face Q Z C R)
/-- The marks of moves in the scheme's game and in the engine's network. -/
def onScheme : Move (scheme Q) → Mark
  | .step _ _ (.inl (.other (.coin c _))) => .join c | .ideal _ (.inl (.coin _)) => .bad | _ => .other
def onNet : Play Q Z C R → Mark
  | .base (.inl x) => onScheme Q x | .reply c .. => .reply c | .pass c v => if v.1 = c then .other else .bad | _ => .other

/-! ## The reduction -/
variable (ν : Naming (Z.setup C R)) (n : ℕ)
abbrev Net := (face Q Z C R).I × Crs ν.N → Prog (Play Q Z C R) Engine.Move.Reply (Forgery τ)
/-- `Joined.tossing` on the simulator for shared matrices. If the block was not taken up, no coin comes and the toss stays. -/
def tossing : Layer ((face Q Z C R).I × Crs ν.N) (Engine.Move.Reply (F := face Q Z C R)) (Forgery τ)
    (face Q Z C R).I (face Q Z C R).R (Forgery τ) :=
  { Engine.Shared.simulator ν (rules n) with
    host := fun
      | .reply c r held off, t => do
        let y ← (Engine.Shared.simulator ν (rules n)).host (.reply c r held off) t
        if (∃ a ∈ t.2.runs[c]?, Opens a.party a.dg) ∧ y.1.isSome then
          let k ← call (Sum.inl (Sum.inl (Move.ideal (S := scheme Q) none (.inl (.coin c)))))
          let write (g : Engine.Coins _) := ((g.1.1, k.join.elim g.1.2 (overwrite · g.1.2)), g.2)
          pure (y.1, y.2.1, { y.2.2 with tags := y.2.2.tags.modifyHead fun τ => { τ with coin := τ.coin.map write } })
        else pure y
      | x, t => (Engine.Shared.simulator ν (rules n)).host x t }
/-- The same call in the game of `Block.Joined`, under the name of the session. -/
def renamed : (x : (face Q Z C R).Q) → Prog (Joined.face Q Z C R).Q (Joined.face Q Z C R).R ((face Q Z C R).R x)
  | .inl x => .ask (.inl x) .ret
  | .inr (v, .toss ρ y) => .ask (.inr (v.map (·.2), .toss ρ y)) .ret
  | .inr (v, .final a u out) => .ask (.inr (v.map (named · a.t), .final a u out)) .ret
variable {Q ν}
/-- The adversary against the scheme. -/
def reduce (B : Net Q ν) : Adversary (scheme Q) (Forgery τ) :=
  translate Q (Z := Z) (C := C) (R := R) fun i => ((tossing Q ν n).run B i).via (renamed Q)

/-! ## The claims -/
/-- **An orderly forger in the network is a forger against the scheme**, but for the engine's terms, if it gives at most `Q.blocks` commands
to take up a block. -/
def NetToScheme : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (ν : Naming (Z.setup C R)) (n : ℕ) (B : Net Q ν),
  Z.Ok C → ν.Ok → (∀ i, Orderly (onNet Q) (B i) ∅) → (∀ i, Law.Calls (fun x => (onNet Q x).isJoin) (B i) Q.blocks) →
  (Engine.Shared.game ν (rules n) (after Q Z C R)).chance B ≤
    Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B + soundnessError n + factor n *
      (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B + Block.Refused.forgery Q C (reduce n B))
/-- Calls of oracles get the mark `a`, and other moves that may lead to a move of the scheme the mark `b`. -/
def counts (a b : Bool) : Play Q Z C R → Bool | .base (.inl x) => bif x.isOracle then a else b | .reply .. | .pass .. => b | _ => false
/-- **Calls of the reduction.** It passes each call of an oracle on once, and makes at most one move for each other move. -/
def NetCounted : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (ν : Naming (Z.setup C R)) (n : ℕ) (B : Net Q ν) a b k,
  (∀ i, Law.Calls (counts a b) (B i) k) → ∀ i, Law.Calls (fun x : Move (scheme Q) => bif x.isOracle then a else b) (reduce n B i) k
end MoulinBlock.Active
