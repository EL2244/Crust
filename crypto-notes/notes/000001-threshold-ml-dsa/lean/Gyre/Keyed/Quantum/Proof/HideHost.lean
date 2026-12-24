import Gyre.Keyed.Quantum.Proof.Sound
import Common.OracleGames.Statement.Rules
/-! # Games 0 and 1 as the two worlds of the game Hide

The host draws the uniform link keys at its start and keeps them beside the memory and the list of digests, so that a link
key can stay hidden from a program that names points. A message is a move of game 1, which is also a move of game 0. In world
`false` a read is a read of game 1. In world `true` it is a read of game 0 until a clash, and a read of game 1 after it; no
run wins after a clash, so this changes no chance of a win. A point lies in the hidden set when the two worlds read it
differently. The relay passes each call of the adversary on: a read as a read, and a move as a message. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- The seeds with the uniform link keys `u`. -/
def withU (z : Seeds p.N π) (u : Party p → Party p → Key) : Seeds p.N π := { z with uniform := u }
/-- The uniform link keys, the memory and the list of digests. -/
abbrev HState (p : Setup) (π : Primitives) := (Party p → Party p → Key) × Mem p π × Log p π
variable (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- A read of the adversary in world `b`. -/
def hread (b : Bool) (s : HState p π) : (x : In p π) → Tabs p π x.Out
  | .nonce .. => pure 0
  | x => look (withU z s.1) 0 (b = true ∧ ¬ Clash s.2.2) False s.2.1 x
/-- A move, as in game 1. -/
def hsend (mv : Move p π) (s : HState p π) : Tabs p π (Sent p π × HState p π) :=
  (fun y => (y.1, s.1, y.2)) <$> host 1 (withU z s.1) ω enc mat Γ H E (.inr mv) s.2
/-- The two worlds read the point differently. -/
def hhit (s : HState p π) (x : In p π) : Tabs p π Bool := do
  let a ← hread z true s x
  let b ← hread z false s x
  pure (decide (a ≠ b))
/-- Games 0 and 1 as the two worlds of Hide. -/
def hideHost : Hide.Host (fun _ : Move p π => Sent p π) (In.Out (p := p) (π := π))
    (Two (Late.In.Out (κ := kinds p π)) (Side.Out (p := p) (π := π))) where
  σ := HState p π
  ν := law₂
  start := do let u ← sample (unif (Party p → Party p → Key)); pure (u, .empty, [])
  send := hsend z ω enc mat Γ H E
  read := hread z
  hit := hhit z
/-- The relay that passes each call on. -/
def relay : Relay (Two (In.Out (p := p) (π := π)) fun _ : Move p π => Sent p π)
    (Hide.Call.Reply (fun _ : Move p π => Sent p π) (In.Out (p := p) (π := π))) where
  σ := Unit
  Z := Empty
  V := fun _ => Unit
  ν := fun e => e.elim
  start := ()
  answer
    | .inl x, _ => (fun r => (r, ())) <$>
        call (R := Two (Hide.Call.Reply (fun _ : Move p π => Sent p π) (In.Out (p := p) (π := π))) fun _ : Empty => Unit) (.inl (.ask x))
    | .inr mv, _ => (fun r => (r, ())) <$>
        call (R := Two (Hide.Call.Reply (fun _ : Move p π => Sent p π) (In.Out (p := p) (π := π))) fun _ : Empty => Unit) (.inl (.send mv))
/-- The set of the host is hidden: no program names one of its points with a chance above one in 2 ^ 256. -/
def HidesKeys : Prop := ∀ (p : Setup) (π : Primitives) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) enc mat Γ H E,
  Function.Injective enc → Function.Injective ω.2 → Hide.Hidden (hideHost (p := p) (π := π) z ω enc mat Γ H E) (1 / 2 ^ 256)
end Gyre.Keyed.Typed.Lifted
