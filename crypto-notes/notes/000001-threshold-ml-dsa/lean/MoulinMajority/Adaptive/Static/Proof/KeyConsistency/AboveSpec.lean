-- Counterpart under static corruption: `MoulinMajority.Proof.KeyConsistency.AboveSpec`.
import MoulinMajority.Adaptive.Static.Proof.KeyConsistency.Plan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
set_option exponentiation.threshold 700
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def State.Agrees (s : State G) (key : KeyInfo) (v : Vals) : Prop := ∃ c : ℕ → Vals, c 0 = v ∧
  ∀ j ∈ G.members key.committee \ G.corrupt, ∀ y, (j, key, y) ∈ s.stored → y = curve (G.f key.committee) c (G.point j)
def State.Split (s : State G) : Prop := ∃ of, ¬ ∃ v, ∀ x ∈ s.stored, x.2.1.keyNo = of → s.Agrees x.2.1 v

def State.BrokenAt (g : Oracles) (s : State G) : Prop :=
  ∃ of, ¬ ∃ k, ∀ x ∈ s.reports, x.2.keyNo = of → s.Consistent (g (.a x.2.rho)) x.2 k

def payOn (g : Oracles) (E : State G → Prop) : Pay (later G g) Unit := fun _ s => if s.2 then 0 else if E s.1 then 1 else 0
def afterEngine (g : Oracles) (A : Adversary G Unit) (E : State G → Prop) : ℝ≥0∞ :=
  worth Task.plan (mode' Task.plan (later G g) true World.ideal G.maxRuns) (payOn g E) (A ()) (GameState.init.2, false)
def KeySplits : Prop := ∀ (G : Setup) g (A : Adversary G Unit), G.Ok →
  upper g inconsistent A ≤ afterEngine g A State.Split + afterEngine g A fun s => s.BrokenAt g ∧ ¬ s.Split
def HandsSplit : Prop := ∀ (G : Setup) g (A : Adversary G Unit), G.Ok → afterEngine g A State.Split ≤ G.maxRuns / 2 ^ 690
def KeyFamily : Prop := ∀ (G : Setup) g (A : Adversary G Unit), G.Ok → (G.maxKeys = 0 ∨ Up.Good g) →
  afterEngine g A (fun s => s.BrokenAt g ∧ ¬ s.Split) ≤ G.maxKeys * (3 / 2 ^ 148)

theorem keyAbove_of (splits : KeySplits) (hands : HandsSplit) (family : KeyFamily) : KeyAbove := fun G g A ok h =>
  (splits G g A ok).trans (add_le_add (hands G g A ok) (family G g A ok h))
end MoulinMajority.Adaptive
