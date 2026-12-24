import Refine.Feed.Statement
import Common.Channels.Statement.Apart
/-! # The game with named readers, on other machines

The game readGame of Common.Channels, where other machines run the protocol's steps under the same compiler to real messages.
The adversary, the resources, the rules and the goal are those of the protocol. -/
noncomputable section
namespace Refine.Feed
open Common Common.Threshold Common.Channels Classical Function
variable {τ : Types} [LinearOrder τ.Id] {O X α : Type} {RO : O → Type} {RX : X → Type} {ρ : Rounds τ.Id}

/-- The machines with the step `step`, on real messages whose streams are left open. -/
def Code.unkeyed (P : Protocol τ O RO ρ) (Γ : Suite ρ) (State : Type) (first : τ.Id → P.State → State)
    (step : τ.Id → ℕ → Command τ ⊕ P.In → P.Coins → State →
      Prog ((O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) (Two (Two RO P.Ans) (Act.Ans ρ)) ((P.Out × List (Note τ)) × State)) :
    Code (Unkeyed P Γ) :=
  let P' := { P with State := State, setup := (fun r => (r.1, fun i => first i (r.2.1 i), r.2.2)) <$> P.setup, step := step }
  ⟨State × Γ.Local, fun i s => (first i s.1, s.2), (Unkeyed P' Γ).step⟩
variable {P : Protocol τ O RO ρ} {Γ : Suite ρ} (c : Code (Unkeyed P Γ))
/-- Each stream gets the name of the party that moves. -/
def naming (i : Option τ.Id) : (y : O ⊕ Γ.Handle × Γ.Input) → Reading RO RX Γ (Two RO (fun _ => Γ.Stream) y)
  | .inl y => .ask (.inl (.inl y)) .ret | .inr y => .ask (.inr (i, y)) .ret
/-- A move is answered under the rules M. No party is corrupted during the game. -/
def Code.reading (M : Model c.scheme) : (x : Move (Real P Γ) ⊕ X) → Config c.scheme →
    Reading RO RX Γ (Two Move.Reply RX x × Config c.scheme)
  | .inl (.oracle z), g => .ask (.inl (.inl z)) fun r => .ret (r, g)
  | .inl (.step i n x), g => (M.answer (.step i n x) g).via (naming (some i))
  | .inl (.corrupt _), g => pure (none, g)
  | .inl (.ideal d x), g => (M.answer (.ideal d x) g).via (naming none)
  | .inr y, g => .ask (.inl (.inr y)) fun r => .ret (r, g)
/-- The log without the messages of the channels. -/
def Code.plain (w : Log c.scheme) : Log P.onBoard := ⟨w.pub, w.events.map fun
  | .step i n x out notes => .step i n (x.map id (·.1)) out.1 notes | .corrupt i => .corrupt i⟩
/-- The game. The adversary is shown the first states of the corrupt machines in the protocol's form. -/
def Code.readGame (M : Model c.scheme) (C : Finset τ.Id) (win : LogGoal P α) (A : Beside P Γ RX α) : Reading RO RX Γ Prop := do
  let (pub, state, shared) ← P.setup.via fun y => .ask (.inl (.inl y)) .ret
  let (a, g) ← (A (pub, fun i => if i ∈ C then some (state i, .init Γ) else none)).serve (c.reading M)
    ⟨⟨pub, C.toList.map .corrupt⟩, fun i => c.first i (state i, .init Γ), shared, .init Γ, ()⟩
  (win a (c.plain g.log)).via fun y => .ask (.inl (.inl y)) .ret
end Refine.Feed
