import Graupel.Keygen.Quantum.Statement.Early
import Graupel.Keygen.Program.Proof.Wire.Top
/-! # The plan for rounds 0 to 22

At fixed private functions g the ideal tosses are a host with a state. The middle game runs the parties over it. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Early
open Classical Common MoulinUnaided.EngineWire
open MoulinUnaided.EngineWire.Tosses
open Moulin.Engine (Setup Face After Rules Crs)
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G}

abbrev Cells (Γ : Suite G) := (c : Lifted.Cell Γ.plan) → c.Ans
variable (g : Cells Γ)
def gadgetsAt : (x : Prim Γ) → Gadgets Γ → PMF (x.Ans × Gadgets Γ)
  | .toss x, z => (fixed g (Lifted.ideal x z.toss)).map fun r => (r.1, { z with toss := r.2 })
  | x, z => gadgets x z
variable (ρ : Rules G) (L : Limits) (K : After F α) (C : F.I × Crs G → MoulinUnaided.EngineWire.Code F Γ α)
def midAt (s : Crs G) : (x : Op F ⊕ Prim Γ) → (Parties G × K.σ) × Gadgets Γ →
    Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × (Parties G × K.σ) × Gadgets Γ)
  | .inl x, z => mid ρ s K (.inl x) z
  | .inr x, z => (fun r => (r.1, z.1, r.2)) <$> sample (gadgetsAt g x z.2)
def midGameAt : Prog K.Z K.V Prop := do
  let s ← constants
  let (i, k) ← K.init
  let (a, z) ← (C (i, s)).serve (midAt g ρ K s) ((⟨[], [], 0⟩, k), .init Γ)
  (· = true) <$> K.last a z.1.2
def compileAt (x : F.I × Crs (naming L G).N) : Net F α :=
  Prod.fst <$> (C (x.1, base₀ x.2)).serve (fun y z => Quantum.fixSide g (compiling L x.2 (.inl y) z)) (fun _ => none, fresh Γ)
/-- At each g the middle game lies below the engine's network. -/
def Middle : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (L : Limits) (g : Cells Γ)
  (A : MoulinUnaided.EngineWire.Attacker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Bounded A n q → let P := K.after ρ.lay
  (Env.random K.ν).Pr (midGameAt g ρ P (Program.Fixed.wired L A)) ≤
    (MoulinUnaided.Engine.Shared.game (naming L G) ρ P).chance (compileAt g L (Program.Fixed.wired L A))
end Graupel.Keygen.Quantum.Early
