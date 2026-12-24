import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.Mldsa87.Model.AdaptiveGame
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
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
abbrev Seen (L : ℕ) : Wide.Spot ⊕ Bytes → Type := Two (fun _ => Wide.Stream) fun _ => B L
def byCalls (L : ℕ) : (z : Whole.Hash) → Prog (Wide.Spot ⊕ Bytes) (Seen L) (z.Ans L)
  | .o y => .ask (.inr y) .ret | .a rho => Wide.expandA (fun p => .ask (.inl p) .ret) rho
variable (C : Whole.Coding (signer ρ W))
def text (z : Ora (signer ρ W)) : Prog (both C true).O (both C true).Rep z.Ans := (C.text z).via (byCalls C.L)
def mask : (o : Wide.Spot ⊕ Bytes) → Seen C.L o → Seen C.L o | .inl _, r => r | .inr y, r => Whole.shown C false y r
def wholeOf (A : Player (both C false) α) : Player (both C true) α := seenBy (Rep := Seen C.L) id (mask C) A

def Keeps {I Q Q' α : Type} {R : Q ⊕ Act ρ W → Type} {R' : Q' ⊕ Act ρ W → Type} (A : I → Prog _ R α) (B : I → Prog _ R' α) : Prop :=
  (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft B) ∧ (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft B N) ∧
  ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (B i) q
def Passes : Prop := ∀ (ρ : Row) (W : World ρ.n) (C : Whole.Coding (signer ρ W)) (α : Type) (A : Player (both C false) α),
  Keeps A (wholeOf C A)
end Rime.Mldsa87.MaskedForm.Model.Adaptive
