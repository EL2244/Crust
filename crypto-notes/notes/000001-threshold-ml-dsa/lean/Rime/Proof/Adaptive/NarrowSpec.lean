import Rime.Model.AdaptiveGame
import Rime.Proof.Shake.Game
noncomputable section
namespace Rime.Model.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α : Type}

section
variable {O O' : Type} {Rep : O → Type} {Rep' : O' → Type} (e : O → O') (back : (o : O) → Rep' (e o) → Rep o)
def seenCall : O ⊕ Act ρ W → O' ⊕ Act ρ W | .inl o => .inl (e o) | .inr y => .inr y
def seenBack : (y : O ⊕ Act ρ W) → Two Rep' Act.Reply (seenCall e y) → Two Rep Act.Reply y
  | .inl o, r => back o r | .inr _, r => r
def seenBy (A : Keys ρ W → Prog (O ⊕ Act ρ W) (Two Rep Act.Reply) α) : Keys ρ W → Prog (O' ⊕ Act ρ W) (Two Rep' Act.Reply) α :=
  fun vk => (A vk).via fun y => .ask (seenCall e y) fun r => .ret (seenBack e back y r)
end
variable (C : Whole.Coding (signer ρ W))
def maskWhole : (o : Whole.Hash) → o.Ans C.L → o.Ans C.L | .o y, r => Whole.shown C false y r | .a _, r => r
def wholeOf (A : Player (bytes C false) α) : Player (bytes C true) α := seenBy (Rep := Whole.Hash.Ans C.L) id (maskWhole C) A
def toFull : Wide.Spot ⊕ Bytes → Shake.Hash | .inl p => .inl (Shake.spot p) | .inr y => .inr y
def maskFull : (o : Wide.Spot ⊕ Bytes) → Shake.Ans C.L (toFull o) → Two (fun _ => Wide.Stream) (fun _ => B C.L) o
  | .inl _, r => r | .inr y, r => Whole.shown C false y r
def fullOf (A : Player (both C) α) : Player (Shake.full C) α :=
  seenBy (Rep := Two (fun _ : Wide.Spot => Wide.Stream) fun _ : Bytes => B C.L) toFull (maskFull C) A

def Keeps {I Q Q' α : Type} {R : Q ⊕ Act ρ W → Type} {R' : Q' ⊕ Act ρ W → Type} (A : I → Prog _ R α) (B : I → Prog _ R' α) : Prop :=
  (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft B) ∧ (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft B N) ∧
  ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (B i) q
def Passes : Prop := ∀ (ρ : Row) (W : World ρ.n) (C : Whole.Coding (signer ρ W)) (α : Type),
  (∀ A : Player (bytes C false) α, Keeps A (wholeOf C A)) ∧ ∀ A : Player (both C) α, Keeps A (fullOf C A)
end Rime.Model.Adaptive
