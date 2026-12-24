import Rime.Proof.Adaptive.MoveDefs
import Rime.Proof.Adaptive.NarrowSpec
import Rime.Reasons.Model.AdaptiveGame
import Rime.Reasons.Statement.Reductions
/-! # Rime under adaptive corruption with reasons: the reductions

guess plays the static game with reasons, with a guessed corrupt set. It answers each move as the reduction of
Rime.Model.AdaptiveGame does. After a refusal it computes the reason of a party that it plays from that party's state,
by calls of its own, and it passes on the reason that the game below gave for any other party. move and carry take an
adversary to the world of a guess. wholeOf and fullOf mask whole streams for an adversary that sees fewer bytes.
forget drops each reason, and seize runs an adversary of the static game after the corruption of its corrupt set. -/
open Rime.Model Rime.Model.Adaptive
noncomputable section
namespace Rime.Reasons.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Model.Adaptive (Act Kept seenCall maskWhole toFull maskFull)
open Rime.Model.Adaptive.Moves (mvAct backAct mvCall carryCall mvOut backOra)
variable {ρ : Row} {W : World ρ.n} {α O O' : Type} {Rep : O → Type} {Rep' : O' → Type}

section
variable {Φ : Face (signer ρ W)} (tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans)
/-- Programs on the calls and moves of the static game with reasons. -/
abbrev Below (Φ : Face (signer ρ W)) := Prog (Φ.O ⊕ Move ρ W) (Reasons.Replies Φ (Option Why))
/-- Calls and moves go to the game below, and the reason of the last move is kept. -/
def heard : (y : Φ.O ⊕ Move ρ W) → Option Why → Below Φ (Model.Replies Φ y × Option Why)
  | .inl o, w => (·, w) <$> call (Sum.inl o)
  | .inr y, _ => call (Sum.inr y)
/-- The reason of a party of the guessed set that is honest so far, from what the reduction keeps. It fails for any other
party. -/
def mine : Act ρ W → Kept ρ W → Y (signer ρ W) Why
  | .move (.start j), k => do test (k.params.isSome ∧ j ∉ k.gone ∧ j ∈ W.C); pure .nobody
  | .move (.deliver m r), k => do
    let p ← need k.params; let (j, a) ← need k.runs[m]?; let a ← need a.join
    test (j ∉ k.gone); roundWhy p j (← roundKeys j a r) a r
  | .move (.recover j r), k => do
    let p ← need k.params; test (j ∉ k.gone ∧ j ∈ W.C); recoverWhy j r (← attempt (unboxed p (k.seed j) j r))
  | .move (.ack j _), k => do test (j ∉ k.gone ∧ j ∈ W.C); pure .nobody
  | .move (.request m y), k => do
    let (j, v) ← need k.procs[m]?; let (g, a) ← need v; test (j ∉ k.gone); sessionWhy a.i g.gid y (k.kept m)
  | .move (.name _), _ | .corrupt _, _ => failure
/-- How the reduction answers the adversary. It answers as the reduction of Rime.Model.AdaptiveGame does, and after a
refusal it gives the reason of mine, or else the one from below. -/
def reach (x : Tests) : (y : Φ.O ⊕ Act ρ W) → Kept ρ W → Below Φ (Replies Φ y × Kept ρ W)
  | .inl o, k => (·, k) <$> call (Sum.inl o)
  | .inr y, k => do
    let r ← (Model.Adaptive.reach tr x (.inr y) k).serve heard none
    (fun w => ((r.1.1, w), r.1.2)) <$> if refused y r.1.1 then (· <|> r.2) <$> here tr (mine y k).run else pure none
/-- The start of the reduction of Rime.Model.AdaptiveGame, which makes the keys of the guessed set and makes no move. -/
def start (vk : Keys ρ W) : Below Φ (Keys ρ W × Kept ρ W) := Prod.fst <$> (Model.Adaptive.start tr vk).serve heard none
/-- The reduction to the static game with reasons. It starts, then runs the adversary once and answers it by reach. -/
def guess (x : Tests) (A : Player Φ (Output ρ W)) : Reasons.Player Φ (Option Why) (Output ρ W) := fun vk =>
  start tr vk >>= fun z => Prod.fst <$> (A z.1).serve (reach tr x) z.2
end

section
variable (cs : Finset (Fin ρ.n) × Fin ρ.n)
/-- The answer on typed points, read back from the world of the guess cs. The reason stays. -/
def backCall : (y : (typed (signer ρ W)).O ⊕ Act ρ W) → Replies (typed (signer ρ (recast W cs))) (mvCall cs y) → Replies (typed (signer ρ W)) y
  | .inl z, r => backOra cs z r | .inr y, r => (backAct cs y r.1, r.2)
/-- The adversary on typed points, in the world of the guess cs. -/
def move (A : Player (typed (signer ρ W)) (Output ρ W)) : Player (typed (signer ρ (recast W cs))) (Output ρ (recast W cs)) :=
  fun vk => mvOut cs <$> (A vk).via fun y => .ask (mvCall cs y) fun r => .ret (backCall cs y r)
/-- The answer on a face whose calls do not name the world, read back from the world of the guess cs. The reason stays. -/
def carryBack : (y : O ⊕ Act ρ W) → Upper ρ (recast W cs) Rep (carryCall cs y) → Upper ρ W Rep y
  | .inl _, r => r | .inr y, r => (backAct cs y r.1, r.2)
/-- The adversary on a face whose calls do not name the world, in the world of the guess cs. -/
def carry (A : Keys ρ W → Prog (O ⊕ Act ρ W) (Upper ρ W Rep) (Output ρ W)) :
    Keys ρ (recast W cs) → Prog (O ⊕ Act ρ (recast W cs)) (Upper ρ (recast W cs) Rep) (Output ρ (recast W cs)) :=
  fun vk => mvOut cs <$> (A vk).via fun y => .ask (carryCall cs y) fun r => .ret (carryBack cs y r)
end

section
variable (e : O → O') (back : (o : O) → Rep' (e o) → Rep o)
/-- The answer to an oracle call comes back by back, and the reply to a move stays. -/
def seenBack : (y : O ⊕ Act ρ W) → Upper ρ W Rep' (seenCall e y) → Upper ρ W Rep y | .inl o, r => back o r | .inr _, r => r
/-- The adversary A, whose call o goes to e o and whose answer comes back by back. Moves pass unchanged. -/
def seenBy (A : Keys ρ W → Prog (O ⊕ Act ρ W) (Upper ρ W Rep) α) : Keys ρ W → Prog (O' ⊕ Act ρ W) (Upper ρ W Rep') α :=
  fun vk => (A vk).via fun y => .ask (seenCall e y) fun r => .ret (seenBack e back y r)
end
section
variable (C : Whole.Coding (signer ρ W))
/-- The adversary on the face bytes, moved to whole streams. Each answer is cut to the bytes that honest code reads. -/
def wholeOf (A : Player (bytes C false) α) : Player (bytes C true) α := seenBy (Rep := Whole.Hash.Ans C.L) id (maskWhole C) A
/-- The adversary on both hashes, moved to whole streams of both hashes. Each answer of SHAKE256 is cut to the bytes that
honest code reads. -/
def fullOf (A : Player (both C) α) : Player (Shake.full C) α :=
  seenBy (Rep := Two (fun _ : Wide.Spot => Wide.Stream) fun _ : Bytes => B C.L) toFull (maskFull C) A
end

/-- The answer without its reason. -/
def dropped (Φ : Face (signer ρ W)) : (y : Φ.O ⊕ Act ρ W) → Replies Φ y → Model.Adaptive.Replies Φ y | .inl _, r => r | .inr _, r => r.1
/-- An adversary of Rime.Model.AdaptiveGame, as an adversary of this game. It reads the first part of each reply alone. -/
def forget {Φ : Face (signer ρ W)} (A : Model.Adaptive.Player Φ α) : Player Φ α :=
  fun vk => (A vk).via fun y => .ask y fun r => .ret (dropped Φ y r)

section
variable {Φ : Face (signer ρ W)}
/-- Corrupts the listed parties and drops what they show. -/
def takeAll : List (Fin ρ.n) → Prog (Φ.O ⊕ Act ρ W) (Replies Φ) Unit
  | [] => .ret ()
  | j :: l => .ask (.inr (.corrupt j)) fun _ => takeAll l
/-- A call or move of the static game, made in the adaptive game. -/
def pass : (y : Φ.O ⊕ Move ρ W) → Prog (Φ.O ⊕ Act ρ W) (Replies Φ) (Reasons.Replies Φ (Option Why) y)
  | .inl o => .ask (.inl o) .ret
  | .inr y => .ask (.inr (.move y)) .ret
/-- Corrupts the world's set C at the start, then runs the static adversary B on the identity keys of the other parties. -/
def seize (B : Reasons.Player Φ (Option Why) α) : Player Φ α := fun vk =>
  takeAll W.C.toList >>= fun _ => (B fun j => if j ∈ W.C then none else vk j).via pass
end
end Rime.Reasons.Adaptive
