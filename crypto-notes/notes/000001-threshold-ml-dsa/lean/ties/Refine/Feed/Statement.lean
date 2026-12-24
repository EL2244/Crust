import Common.Channels.Statement
/-! # Playing a game on translated code

Translated code reads a hash as a fixed function, while a game draws a random oracle as it is asked. So a step on code
first puts its questions to the oracle, and the code then runs on the function that gives these answers. A scheme whose
steps run on code differs from its model in the machines alone, and an adversary against it is relayed move by move. -/
noncomputable section
namespace Refine.Feed
open Common Common.Threshold Common.Channels Classical Function

section Fed
variable {Z α β : Type} {V : Z → Type}
/-- Passes a question on, and notes its answer in the table T. -/
def note (z : Z) (T : (z : Z) → Option (V z)) : Prog Z V (V z × ((z : Z) → Option (V z))) :=
  (fun v => (v, update T z (some v))) <$> call z
/-- The questions and answers of a run of p. -/
def asked (p : Prog Z V α) : Prog Z V ((z : Z) → Option (V z)) := Prod.snd <$> p.serve note fun _ => none
/-- The function that gives the noted answers, and g₀ elsewhere. -/
def tableOf (g₀ : (z : Z) → V z) (T : (z : Z) → Option (V z)) (z : Z) : V z := (T z).getD (g₀ z)
/-- Asks as p does, drops the result of p, and returns f on the function that gives these answers. -/
def fed (g₀ : (z : Z) → V z) (p : Prog Z V α) (f : ((z : Z) → V z) → β) : Prog Z V β :=
  (fun T => f (tableOf g₀ T)) <$> asked p
end Fed

variable {τ : Types} {O α : Type} {RO : O → Type}
/-- Other machines for the scheme S: their states, the first state that stands for a first state of S, and their step. -/
structure Code (S : Scheme τ O RO) where
  State : Type
  first : τ.Id → S.State → State
  step : τ.Id → ℕ → Command τ ⊕ S.In → S.Coins → State → Prog (O ⊕ S.Ask) (Two RO S.Ans) ((S.Out × List (Note τ)) × State)
/-- The machines of a protocol over the ideal board, whose calls go where those of the protocol go. -/
def Code.onBoard [LinearOrder τ.Id] {ρ : Rounds τ.Id} (P : Protocol τ O RO ρ) (State : Type) (first : τ.Id → P.State → State)
    (step : τ.Id → ℕ → Command τ ⊕ P.In → P.Coins → State →
      Prog ((O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) (Two (Two RO P.Ans) (Act.Ans ρ)) ((P.Out × List (Note τ)) × State)) :
    Code P.onBoard := ⟨State, first, fun i n x c s => (step i n x c s).via P.route⟩
/-- The same machines under the compiler to real messages, which runs their step in place of the protocol's. -/
def Code.onWire [LinearOrder τ.Id] {ρ : Rounds τ.Id} (P : Protocol τ O RO ρ) (Γ : Suite ρ) (State : Type)
    (first : τ.Id → P.State → State) (step : τ.Id → ℕ → Command τ ⊕ P.In → P.Coins → State →
      Prog ((O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) (Two (Two RO P.Ans) (Act.Ans ρ)) ((P.Out × List (Note τ)) × State)) :
    Code (Real P Γ) :=
  let P' := { P with State := State, setup := (fun r => (r.1, fun i => first i (r.2.1 i), r.2.2)) <$> P.setup, step := step }
  ⟨State × Γ.Local, fun i s => (first i s.1, s.2), (Real P' Γ).step⟩
namespace Code
variable {S : Scheme τ O RO} (c : Code S)
/-- The scheme S with these machines. -/
@[reducible] def scheme : Scheme τ O RO :=
  { S with State := c.State, setup := (fun r => (r.1, fun i => c.first i (r.2.1 i), r.2.2)) <$> S.setup, step := c.step }
/-- Each move is made once in the game of S, as it stands. -/
def pass : (x : Move c.scheme) → Prog (Move S) Move.Reply x.Reply
  | .oracle x => call (Q := Move S) (R := Move.Reply) (.oracle x)
  | .step i run x => call (Q := Move S) (R := Move.Reply) (.step i run x)
  | .corrupt i => Option.map (c.first i) <$> call (Q := Move S) (R := Move.Reply) (.corrupt i)
  | .ideal i x => call (Q := Move S) (R := Move.Reply) (.ideal i x)
/-- The same adversary against S. It is shown the first states of the corrupt machines in the code's form. -/
def relay (A : Adversary c.scheme α) : Adversary S α := fun v => (A (v.1, fun i => (v.2 i).map (c.first i))).via c.pass
end Code
end Refine.Feed
