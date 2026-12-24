import Rime.Mldsa87.Proof.Adaptive.MoveBase
open Rime.Mldsa87.Encoding
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} (cs : Finset (Fin ρ.n) × Fin ρ.n)

def mvSecret (z : Secret ρ W) : Secret ρ (recast W cs) :=
  ⟨z.seed, z.coins, z.runs.map fun y => (y.1, y.2.map (mvInst cs)),
    z.procs.map fun y => (y.1, mvGroup cs y.2.1, mvHeld cs y.2.2.1, mvStore cs y.2.2.2)⟩
def mvAct : Act ρ W → Act ρ (recast W cs) | .move y => .move (moveMove cs y) | .corrupt i => .corrupt i
def backAct : (y : Act ρ W) → (mvAct cs y).Reply → y.Reply
  | .move y, r => backReply cs y r
  | .corrupt _, r => mvSecret (W := recast W cs) (W.C, W.h) r
def mvAState (s : State ρ W) : State ρ (recast W cs) := (mvState cs s.1, s.2)
def mvCall : (typed (signer ρ W)).O ⊕ Act ρ W → (typed (signer ρ (recast W cs))).O ⊕ Act ρ (recast W cs)
  | .inl z => .inl (mvOra cs z) | .inr y => .inr (mvAct cs y)
def backCall : (y : (typed (signer ρ W)).O ⊕ Act ρ W) → Replies (typed (signer ρ (recast W cs))) (mvCall cs y) → Replies (typed (signer ρ W)) y
  | .inl z, r => backOra cs z r | .inr y, r => backAct cs y r
def move (A : Player (typed (signer ρ W)) (Output ρ W)) : Player (typed (signer ρ (recast W cs))) (Output ρ (recast W cs)) :=
  fun vk => mvOut cs <$> (A vk).via fun y => .ask (mvCall cs y) fun r => .ret (backCall cs y r)

def wire (w : Wire (setting ρ W)) : Wire (setting ρ (recast W cs)) := ⟨w.suite, w.pre, w.vk, w.ek, w.ct, w.attempts⟩
variable {O : Type} {Rep : O → Type}
def carryCall : O ⊕ Act ρ W → O ⊕ Act ρ (recast W cs) | .inl o => .inl o | .inr y => .inr (mvAct cs y)
def carryBack : (y : O ⊕ Act ρ W) → Two Rep (Act.Reply (ρ := ρ) (W := recast W cs)) (carryCall cs y) →
    Two Rep (Act.Reply (ρ := ρ) (W := W)) y
  | .inl _, r => r | .inr y, r => backAct cs y r
def carry (A : Keys ρ W → Prog (O ⊕ Act ρ W) (Two Rep (Act.Reply (ρ := ρ) (W := W))) (Output ρ W)) :
    Keys ρ (recast W cs) → Prog (O ⊕ Act ρ (recast W cs)) (Two Rep (Act.Reply (ρ := ρ) (W := recast W cs))) (Output ρ (recast W cs)) :=
  fun vk => mvOut cs <$> (A vk).via fun y => .ask (carryCall cs y) fun r => .ret (carryBack cs y r)
end Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
