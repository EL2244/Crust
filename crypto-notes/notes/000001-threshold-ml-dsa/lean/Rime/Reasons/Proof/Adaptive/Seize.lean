import Rime.Reasons.Proof.Adaptive.Base
import Rime.Reasons.Statement.AdaptiveClaims
import Rime.Witness.Adaptive.Seize
open Common.Hop Rime.Model Rime.Model.Adaptive
noncomputable section
namespace Rime.Reasons.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Model.Adaptive (Act Side serve_bind map_bind')
open Rime.Witness.Adaptive (seized first_le step_le last_le passed_move passed_ora)
variable {ρ : Row} {W : World ρ.n} (Φ : Face (signer ρ W)) (x : Tests)

theorem serve_takeAll (l : List (Fin ρ.n)) (s : Model.State ρ W) (B : Adaptive.Side ρ) :
    (takeAll l).serve (host Φ x) (s, B) = pure ((), (s, { B with bad := l.toFinset ∪ B.bad })) := by
  induction l generalizing B with
  | nil => simp only [List.toFinset_nil, empty_union]; rfl
  | cons j l ih =>
    refine (ih { B with bad := insert j B.bad }).trans ?_
    simp only [List.toFinset_cons, union_insert, insert_union]
def passed (y : Φ.O ⊕ Move ρ W) (s : State ρ W) : Prog Φ.Z Φ.V (Reasons.Replies Φ (Option Why) y × State ρ W) :=
  (pass y).serve (host Φ x) s
theorem serve_pass {α : Type} (p : Prog (Φ.O ⊕ Move ρ W) (Reasons.Replies Φ (Option Why)) α) (s : State ρ W) :
    (p.via pass).serve (host Φ x) s = p.serve (passed Φ x) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask y k ih => exact (serve_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem seize_on (c k least weak) (B : Reasons.Player Φ (Option Why) (Output ρ W)) : chance Φ x c k least weak (seize B) =
    (Game.on Φ.ν (seized Φ) (passed Φ x) fun f s => (Adaptive.final c k least weak f s).via Φ.text).chance B := by
  unfold chance game
  rw [chance_on, chance_on]
  congr 3
  unfold play seized seize
  rw [map_bind']
  refine congrArg _ (funext fun ⟨vk, s, S⟩ => ?_)
  rw [serve_bind, serve_takeAll, Finset.toList_toFinset]
  exact congrArg (· >>= _) (serve_pass ..)
theorem static_on (k least weak) (B : Reasons.Player Φ (Option Why) (Output ρ W)) : Reasons.chance (reasons W) x Φ k least weak B =
    (Game.on Φ.ν (setup.via Φ.text) (Reasons.host (reasons W) x Φ)
      fun f s => (Model.final k least weak (f, 0) s).via Φ.text).chance B := by
  unfold Reasons.chance Reasons.game
  rw [chance_on, chance_on]
  congr 3
  unfold play
  simp only [Adaptive.serve_map, map_bind']
theorem stronger : Stronger := fun ρ W Φ x c k least weak B st hc => by
  have := st.1
  rw [static_on, seize_on]
  refine on_le Φ.ν (fun _ => Witness.Adaptive.Same) (first_le Φ st.2.2) (fun G y t s F F' h e => ?_) (last_le Φ hc k least weak) B
  rcases y with o | y
  · exact step_le Φ x G (.inl o) t s F F' h e
  · choose g hg using fun z => Sim.Drawless.pure G (st.2.2 z)
    have a : passed Φ x (.inr y) s = host Φ x (.inr (.move y)) s := bind_pure (m := Prog Φ.Z Φ.V) _
    have b : why W.C y t = reason (.move y) s := by
      show _ = why s.2.bad y s.1
      rw [h.bad, h.eq]; cases y <;> rfl
    have l := step_le Φ x G (.inr y) t s (fun r => F ((r.1, said g (.move y) s r.1), r.2))
      (fun r => F' ((r.1, said g (.move y) s r.1), r.2)) h fun _ _ _ u => e _ _ _ u
    rw [passed_move] at l
    rw [a, fixed_below x hg, fixed_host x hg, avg_map, avg_map, b]
    exact l
end Rime.Reasons.Adaptive
