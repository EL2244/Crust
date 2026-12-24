import MoulinHelped.Model.KeyOnly
import MoulinHelped.Adaptive.Witness.Copy
import MoulinHelped.Adaptive.Witness.Spec
/-! # The game with falls covers the static game

The static game refuses a move that passes a cap, and the game with falls reads the caps at the end. A guard around the adversary closes
this gap. One gap stays: in a resharing the static game lets the adversary name streams between two honest parties, which stands for
unequal keys, and the game with falls does not. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α : Type}

/-- What a guard remembers: the party and task of each run before and after the commit point, and the attempts that count. -/
structure Book (G : Setup) where (prep online : List (Party G × Task G)) (spent : ℕ)
section
variable [Bad]
/-- The guard answers a move that a cap of the static game refuses. It passes all other moves on, and learns from a look whether a run began. -/
def guard : (x : Move G) → Book G → Prog (Move G) Move.Reply (x.Reply × Book G)
  | .start j t, b => if t.IsLeader j ∧ t.cap.2 ≤ b.prep.countP (fun y => y.2.IsLeader y.1 ∧ y.2.cap.1 = t.cap.1) then pure (.quiet, b) else do
    let r ← call (Move.start j t); let n ← call Move.look
    pure (r, if n.2 = b.prep.length then b else { b with prep := b.prep ++ [(j, t)] })
  | .reply c r p, b => do
    let y ← call (Move.reply c r p); let n ← call (Move.online .look)
    pure (y, if n.2.1.length = b.online.length then b else { b with online := b.online ++ (b.prep[c]?.map fun a => (a.1, a.2.afterCommit)).toList })
  | .online (.sign c ts m), b => let more := b.online[c]?.elim 0 fun a => if a.2.IsSpender a.1 then ts.length else 0
    if G.maxAttempts < b.spent + more then pure (.quiet, b) else do
    let r ← call (Move.online (.sign c ts m)); let n ← call (Move.online .look)
    pure (r, if n.2.1.length = b.online.length then b else { b with online := b.online ++ b.online[c]?.toList, spent := b.spent + more })
  | .online (.fastSign c ts m x), b => let more := b.online[c]?.elim 0 fun a => if a.2.IsSpender a.1 then ts.length else 0
    if G.maxAttempts < b.spent + more then pure (.quiet, b) else do
    let r ← call (Move.online (.fastSign c ts m x)); let n ← call (Move.online .look)
    pure (r, if n.2.1.length = b.online.length then b else { b with online := b.online ++ b.online[c]?.toList, spent := b.spent + more })
  | x, b => (·, b) <$> call x
/-- The adversary behind the guard. -/
def guarded (A : Adversary G α) : Adversary G α := fun i => Prod.fst <$> (A i).serve guard ⟨[], [], 0⟩
/-- On each path of the static game, each reply in a resharing names streams with corrupt parties alone. -/
def NamesCorrupt : Prog (Move G) Move.Reply α → GameState G → Prop
  | .ret _, _ => True
  | .draw _ k, y => ∀ b, NamesCorrupt (k b) y
  | .ask x k, y => ((∃ c r p, x = .reply c r p) → Plain y x) ∧ Leaves (fun r => NamesCorrupt (k r.1) r.2) (host (mode realHooks fun _ _ _ => pure 0) x y)
end
/-- The premise of the static model on a setup with the corrupt set C is that the setup is fit and tolerates C. Each adversary of the static model
that names no stream between honest parties in a resharing has a counterpart in the game with falls. It lets the corrupt parties fall
first and wins with the same chance, under the plain verdict and under the verdict of the bounds. It keeps the bound on classical oracle
calls and makes at most twice the moves beside the falls. Counts of calls in superposition are not covered. -/
def CoversStatic : Prop := (∀ (G : Setup) (C : Finset (Party G)), (G.static C).Ok ↔ G.Fit ∧ G.Bears C) ∧
  ∀ (G : Setup) (l : List (Party G)) (A : MoulinHelped.Adversary (G.static l.toFinset) MoulinHelped.Win),
  l.Nodup → G.Bears l.toFinset → letI := Bad.of l.toFinset; let B := afterFalls l (guarded (upAdversary A))
  (NamesCorrupt (upAdversary A ()) GameState.init → ∀ all onMu,
    (gameFalls (Stand.wins onMu)).chance B = (MoulinHelped.game (MoulinHelped.adversaryWins onMu)).chance A ∧
    (gameFalls (stock all onMu)).chance B = (MoulinHelped.game (MoulinHelped.KeyOnly.stock all onMu)).chance A) ∧
  ∀ n M, (∀ i, Law.Calls MoulinHelped.Move.isOra (A i) n) → Sends MoulinHelped.Move.isOra A M →
    (∀ i, Law.Calls Act.isOra (B i) n) ∧ Sends Act.isOra B (l.length + 2 * M)
/-- The premise on names holds for each adversary if all parties form one committee, since no resharing can start there. It also holds
for each adversary whose replies, in any run, name streams with corrupt parties alone. -/
def NamesMet : Prop := ∀ (G : Setup) (C : Finset (Party G)) (A : Prog (Move G) Move.Reply Win), letI := Bad.of C
  ((∀ i j, G.committee i = G.committee j) → NamesCorrupt A GameState.init) ∧
  (A.Calls (fun x => decide (∃ c r p, x = .reply c r p ∧ ∃ i ∉ C, p.named i ≠ none)) 0 → NamesCorrupt A GameState.init)
end MoulinHelped.Adaptive.Witness
