import MoulinUnaided.Carries.Statement.EngineWhole
import MoulinUnaided.Statement.EngineApart
/-! # `MoulinUnaided.Statement.EngineApart`, read on the engine with carries

Each definition is the one of that file without the last letter `C`. Its model, ideal parts and limits are stated there, and those
of carries in `MoulinUnaided.Carries.Statement`. A name in a comment means the copy where there is one. Only the claims below are
repeated. `Apart.CompilesC` is a step of the proof and has no top. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α X : Type} {RX : X → Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ)

namespace Named
variable (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)
def groundC : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → Held Γ → Lines F Γ (Asked F Γ x × Held Γ)
  | .inl (.inl x), z => (fun r => (r.1, r.2, z.2)) <$> (ofCoins (partiesC ρ s x z.1)).via fun y => .ask (.inl y) .ret
  | .inl (.inr (.toss x)), z => (fun r => (r.1.1, z.1, (z.2.1.1, r.1.2), r.2)) <$>
      (Tosses.steps _ _ true x z.2.1.2).serve (fun c t => sample (Parts.byParts c t)) z.2.2
  | .inl (.inr x), z => (fun r => (r.1, z.1, r.2, z.2.2)) <$>
      (primitives x z.2.1).via fun y => .ask (.inr (x.reader, .inl y.2)) fun r => .ret r.1
  | .inr y, z => (fun r => (r.1, z.1, z.2.1, r.2)) <$> sample (Parts.byParts (.part y.1 y.2) z.2.2)
def carriedC : (x : (Move F Γ ⊕ Small Γ) ⊕ Read G) → Desk G × Held Γ → Lines F Γ (Two (Asking F Γ) (fun _ => Wide.Ans Γ) x × Desk G × Held Γ)
  | .inl x, z => (fun r => (r.1.1, r.1.2, r.2)) <$> (wiring L s.W x z.1).serve (groundC ρ s) z.2
  | .inr y, z => .ask (.inr y) fun r => .ret (r, z)
def linesC (x : Move F Γ ⊕ Small Γ) (w : Whole Γ) : Lines F Γ (Asking F Γ x × Whole Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (padding Φ x w.1).serve (carriedC ρ L s) w.2
def hostC : (x : (Move F Γ ⊕ Small Γ) ⊕ X) → Whole Γ × K.σ → Open K Γ RX (Two (Asking F Γ) RX x × Whole Γ × K.σ)
  | .inl x, t => (fun r => (r.1.1, r.1.2, r.2)) <$> (linesC Φ ρ L s x t.1).serve (atop K) t.2
  | .inr y, t => .ask (.inr (.inl y)) fun r => .ret (r, t)
def gameC (A : Beside F Γ RX α) : Open K Γ RX Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, t) ← (A (i, s)).serve (hostC Φ ρ L s K) (.init, k)
  (· = true) <$> (K.last a t.2).via fun y => .ask (.inl y) .ret
end Named
/-- **The names change nothing else.** With the reader dropped and the input hashed, a move runs as in `EngineWhole`, and each reader is one of
the two parties of its handle. -/
def ForgetsC : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) x (w : Whole Γ),
  ((Named.linesC (F := F) Φ ρ L s x w).via fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.2.handle, Γ.flat y.2)) .ret) =
    linesC Φ ρ L s x w ∧ (Named.linesC (F := F) Φ ρ L s x w).Calls (Sum.elim (fun _ => false) fun y => let h := y.2.handle
      decide ¬ (h.2.1 < h.2.2 ∧ (y.1 = some h.2.1 ∨ y.1 = some h.2.2))) 0

namespace Apart
variable (ρ : Rules G) (L : Limits) (K : After F α)
/-- A side that is cut reads under its own name. The adversary wins only if each cut comes before the side reads. -/
def gameC (A : Cutter F Γ α) : Prog (K.Z ⊕ Read G) (Two K.V fun _ => Wide.Ans Γ) Prop :=
  (fun r => r.1 ∧ ¬ r.2.late) <$> (Named.gameC Φ ρ L K A).serve marking .init
def chanceC (A : Cutter F Γ α) : ℝ := (Env.random K.ν).Pr (aside (fun _ => unif _) (gameC Φ ρ L K A))

/-- **An adversary that cuts sides gives one in the engine's network**, at one more guess of a tag for each test. -/
def CompilesC : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (Φ : Wider Γ) (L : Limits)
  (A : Cutter K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Asks A n q → let P := K.after ρ.lay
  chanceC Φ ρ L P A ≤ (Engine.Shared.gameC (naming L G) ρ P).chance (compileParts L (guarded Φ A)) + guesses Γ n q +
    256 * n / Fintype.card Γ.Tag
end Apart
end MoulinUnaided.EngineWire
