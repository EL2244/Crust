import Rime.Proof.Adaptive.Sum
import Rime.Proof.Game.SimBase
import Rime.Reasons.Model.AdaptiveGame
import Rime.Reasons.Proof.Base
open Common.Hop Rime.Model Rime.Model.Adaptive
noncomputable section
namespace Rime.Reasons.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Model.Adaptive (Act)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (Φ : Face (signer ρ W)) (x : Tests)

def judged (E : State ρ W → Dig → Bytes → Bytes → Prop) : Game (Model.Keys ρ W) (Replies Φ) (Output ρ W) :=
  .on Φ.ν (opening.via Φ.text) (host Φ x) fun f s => (Adaptive.judge (E s) f s.1).via Φ.text
def run (A : Player Φ (Output ρ W)) : Prog Φ.Z Φ.V (Option (Dig × Bytes × Bytes) × State ρ W) :=
  play (opening.via Φ.text) (host Φ x) (fun f s => (·, s) <$> (Union.core f s.1).via Φ.text) A
theorem judged_run (E : State ρ W → Dig → Bytes → Bytes → Prop) (A : Player Φ (Output ρ W)) : (judged Φ x E).chance A =
    (lazy Φ.ν ((fun r => decide (∃ v ∈ r.1, E r.2 v.1 v.2.1 v.2.2)) <$> run Φ x A) (fun _ => none) true).toReal := by
  unfold judged
  rw [chance_on]
  simp only [run, play, Union.map_then, Union.judge_core, Hop.via_map, Functor.map_map]
theorem judged_le_sum {ι : Type} (I : Finset ι) (E : State ρ W → Dig → Bytes → Bytes → Prop)
    (E' : ι → State ρ W → Dig → Bytes → Bytes → Prop) (h : ∀ s gid msg y, E s gid msg y → ∃ i ∈ I, E' i s gid msg y)
    (A : Player Φ (Output ρ W)) : (judged Φ x E).chance A ≤ ∑ i ∈ I, (judged Φ x (E' i)).chance A := by
  simp only [judged_run]
  exact Union.lazy_union _ _ _ (fun r : Option (Dig × Bytes × Bytes) × State ρ W => ∃ v ∈ r.1, E r.2 v.1 v.2.1 v.2.2) _
    (fun i r => ∃ v ∈ r.1, E' i r.2 v.1 v.2.1 v.2.2)
    fun r ⟨v, hv, e⟩ => (h _ _ _ _ e).imp fun i b => ⟨b.1, v, hv, b.2⟩

theorem sure_reason (y : Act ρ W) (s : State ρ W) : Live.Sure (reason y s) := by
  cases y
  exacts [sure_why .., trivial]
def said (g : Control.Table (signer ρ W)) (y : Act ρ W) (s : State ρ W) (r : y.Reply) : Option Why :=
  if refused y r then Live.val g (reason y s) else none
theorem fixed_answer (g : Control.Table (signer ρ W)) (y : Act ρ W) (s : State ρ W) :
    fixed g (answer x y s) = (fixed g (Model.Adaptive.answer x y s)).map fun r => ((r.1, said g y s r.1), r.2) := by
  rw [answer, fixed_bind, PMF.map]
  congr 1; funext r
  rw [fixed_map, comp_apply, said]
  split
  · rw [Live.fixed_of_noDraw g (sure_reason y s), PMF.pure_map]; rfl
  · exact PMF.pure_map ..
variable {Φ} {G : (z : Φ.Z) → Φ.V z} {g : Control.Table (signer ρ W)} (hg : ∀ z, fixed G (Φ.text z) = .pure (g z))
include hg
theorem fixed_host (y : Act ρ W) (s : State ρ W) : fixed G (host Φ x (.inr y) s) =
    (fixed G (Model.Adaptive.host Φ x (.inr y) s)).map fun r => ((r.1, said g y s r.1), r.2) :=
  (Sim.fixed_via hg _).trans ((fixed_answer x g y s).trans (congrArg _ (Sim.fixed_via hg _).symm))
theorem fixed_below (y : Move ρ W) (t : Model.State ρ W) : fixed G (Reasons.host (reasons W) x Φ (.inr y) t) =
    (fixed G (Model.host x Φ (.inr y) t)).map fun r => ((r.1, if refuses y r.1 then Live.val g (why W.C y t) else none), r.2) :=
  (Sim.fixed_via hg _).trans ((fixed_told g _ still_reasons x y t).trans (congrArg _ (Sim.fixed_via hg _).symm))
end Rime.Reasons.Adaptive
