import Rime.Mldsa87.Model.AdaptiveGame
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n}

def Fits (k : Counts) (least : Prop) (weak : Bool) (C : Finset (Fin ρ.n)) (s : State ρ W) (gid : Dig) (msg : Bytes) : Prop :=
  if weak then spent s gid msg ⊆ C ∧ ∃ j ∉ C, (least ∨ j = W.h) ∧ s.1.runs.countP (·.1 = j) ≤ k.qG else s.2.bad = C
def fitted (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (C : Finset (Fin ρ.n)) (f : Output ρ W) (s : State ρ W) : X (signer ρ W) Bool :=
  judge (fun gid msg y => Wins c k least weak s gid msg y ∧ Fits k least weak C s gid msg) f s.1
variable (Φ : Face (signer ρ W))
def event (x : Tests) (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (C : Finset (Fin ρ.n)) :
    Game (Keys ρ W) (Replies Φ) (Output ρ W) :=
  .on Φ.ν (opening.via Φ.text) (host Φ x) fun f s => (fitted c k least weak C f s).via Φ.text
def within (x : Tests) (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (C : Finset (Fin ρ.n)) (A : Player Φ (Output ρ W)) : ℝ :=
  (event Φ x c k least weak C).chance A
def judged (x : Tests) (E : State ρ W → Dig → Bytes → Bytes → Prop) : Game (Keys ρ W) (Replies Φ) (Output ρ W) :=
  .on Φ.ν (opening.via Φ.text) (host Φ x) fun f s => (judge (E s) f s.1).via Φ.text
end Rime.Mldsa87.MaskedForm.Model.Adaptive
