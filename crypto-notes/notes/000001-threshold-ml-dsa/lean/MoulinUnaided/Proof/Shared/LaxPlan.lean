import MoulinUnaided.Proof.Shared.Plan
import MoulinUnaided.Whole.Commit.Relaxed
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Lax
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type}

def Setting (ν : Naming G) (H : Bytes → Out) (ρ : Rules G) (U : Upper F) (event : α → U.σ → Prop) : Prop :=
  ν.Ok ∧ G.Ok ∧ ρ.Ok ∧ ∃ clean takes, Maj.Unfair H U clean takes ρ.lay ∧ (∀ f w, event f (clean w) ↔ event f w) ∧
    ∀ r v v' w, Maj.cleaned H clean ((F.box none (.toss r v)).serve U.answer w) =
      Maj.cleaned H clean ((F.box none (.toss r v')).serve U.answer (clean w))
def Always (p : ∀ (G : Setup) (F : Face G) (α : Type) (ν : Naming G) (_ : Bytes → Out) (_ : Rules G) (_ : Adv F ν α)
    (U : Upper F), (α → U.σ → Prop) → Prop) : Prop :=
  ∀ G F α ν H ρ 𝒜 U event, Setting ν H ρ U event → p G F α ν H ρ 𝒜 U event
def Isolates : Prop := Always fun G _ _ ν H ρ 𝒜 U event => ∀ i back (s : Crs ν.N), s.Rings →
  ∃ (σ : Type) (pre : PMF (Option (Scene G × Party G × σ))) (h : Network G σ) (g : Kept G → σ → ℝ≥0∞), (∀ a u, g a u ≤ 1) ∧
    (∀ y, some y ∈ pre.support → y.1.Ok y.2.1 ∧ ∃ π, y.1.s = ν.str (s.withTrapdoor π) y.1.t) ∧
    ∀ own, distM H (solve ν ρ 𝒜 U event i back s own) true =
      mean pre (·.elim 0 fun y => worth true h (y.1.run y.2.1 own) y.2.2 g)
def Plants : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => chance ν H ρ 𝒜 U event ≤
  ∑ n ∈ range (32 * ν.N.n), lwe H 16 Q0 6 6 (toPlant ν ρ 𝒜 U event n) + planted ν H ρ 𝒜 U event fun _ _ => real ρ
def Stops : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => planted ν H ρ 𝒜 U event (fun _ _ => real ρ) ≤
  gameAt ν H ρ 𝒜 U event 0 none false + soundnessError ρ.nb + 128 * #ν.cover / 2 ^ 295
def Draws : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => ∀ i, gameAt ν H ρ 𝒜 U event i none false ≤
  Real.exp (2 ^ (-75.791 : ℝ)) * gameAt ν H ρ 𝒜 U event i (some fun D => D.party) false
def Splits : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => ∀ i,
  gameAt ν H ρ 𝒜 U event i (some fun D => D.party) false - won ν H ρ 𝒜 U event i false (fun D => D.party) ≤
    gameAt ν H ρ 𝒜 U event (i + 1) none false - won ν H ρ 𝒜 U event i true (fun D => D.party) ∧
  won ν H ρ 𝒜 U event i true (fun D => D.party) ≤ gameAt ν H ρ 𝒜 U event (i + 1) none false
def Hops : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => ∀ i back, let w := won ν H ρ 𝒜 U event i back
  let by' {ι : Type} (pre : ι → M (Crs ν.N × Code _)) := solver ν ρ 𝒜 U event i back pre
  |w (coveredReal) - w (coveredFlat)| ≤ lwe H 1 Q 1 3 (fun A b => by' (forCk ν) (A, b)) ∧
  |w (staged 0) - w (staged 1)| ≤ ∑ n ∈ univ \ ν.N.C, lwe H 16 Q0 6 38 (fun A b => by' (forRk ν n) (A, b)) ∧
  |w (staged 1) - w (staged 2)| ≤ lwe H 1 Q 1 1 (fun A b => by' (forUk ν) (A, b)) ∧
  |w (staged 2) - w (staged 3)| ≤ lwe H 1 Q 1 177 (fun A b => by' (forSk ν) (A, b))
def Redraws : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => ∀ i,
  won ν H ρ 𝒜 U event i false (staged 3) = won ν H ρ 𝒜 U event i true (staged 3)
def Ends : Prop := Always fun _ _ _ ν H ρ 𝒜 U event =>
  gameAt ν H ρ 𝒜 U event ρ.nb none false = boxedAt ν H ρ 𝒜 U event
def Whole : Prop := Always fun _ _ _ ν H ρ 𝒜 U event =>
  chance ν H ρ 𝒜 U event ≤ bound ν H ρ 𝒜 U event (boxedAt ν H ρ 𝒜 U event)
end MoulinUnaided.Engine.Shared.Lax
