import Common.Hops.Proof.Tools
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Parts.Place
noncomputable section
namespace MoulinUnaided.Whole.Committees.OneWorld
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.CrsLayer (marks)
open Common (Layer Game Gains Nothing Sends)
open Common.Hop (Tools)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} {k : Kit G}

theorem le_of_near {c r x e : ℝ} (h : Near c r x e) : c ≤ (√(r + e) + x) ^ 2 :=
  (Real.sqrt_le_left ((Real.sqrt_nonneg c).trans h)).1 h
theorem against (T : Tools) {σ₀ Q : Type} {R : Q → Type} {n : ℕ} {Φ : Family G n R α σ₀} {claim : Gains → ℕ → Player k Φ → Prop}
    (h : ∀ A v M, v.Bounds (isOra k Φ) A → Sends (isOra k Φ) A M → claim v M A) : Against k Φ claim :=
  ⟨h, fun A q M hq hs => h A _ M ((T.meets _ _ _ _ _).1 A q hq) hs,
    fun A q d j M hq hs => h _ _ M ((T.meets _ _ _ _ _).2 A q d j hq) hs⟩
end MoulinUnaided.Whole.Committees.OneWorld
