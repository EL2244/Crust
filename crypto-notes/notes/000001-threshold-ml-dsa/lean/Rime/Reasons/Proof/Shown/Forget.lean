import Rime.Proof.Game.Face
import Rime.Proof.Game.SimBase
import Rime.Reasons.Statement.Claims
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Reasons
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {D α : Type} (τ : Tell ρ W D) (x : Tests) {Φ : Face (signer ρ W)}

def firstPart : (y : Φ.O ⊕ Move ρ W) → Replies Φ D y → Model.Replies Φ y | .inl _, r => r | .inr _, r => r.1
theorem forget_eq (A : Model.Player Φ α) (vk) :
    forget D A vk = (A vk).via fun y => .ask y fun r => .ret (firstPart y r) :=
  congrArg (Prog.via · (A vk)) (funext fun | .inl _ => rfl | .inr _ => rfl)
theorem fixed_first (g : (z : Φ.Z) → Φ.V z) (y) (s) :
    fixed g ((fun r => (firstPart y r.1, r.2)) <$> host τ x Φ y s) = fixed g (Model.host x Φ y s) := by
  rcases y with o | y
  · exact congrArg (fixed g) (Small.map_same _)
  · show fixed g (_ <$> (answer τ x y s).via Φ.text) = fixed g ((Model.answer x y s).via Φ.text)
    rw [answer, Hop.via_bind, fixed_map, fixed_bind, PMF.map_bind]
    refine Eq.trans (congrArg _ (funext fun r => ?_)) (PMF.bind_pure _)
    rw [Hop.via_map, fixed_map, PMF.map_comp]
    exact PMF.map_const _ r
theorem forget_on (st : Φ.Steady) (last : α → Model.State ρ W → Prog Φ.Z Φ.V Bool) (A : Model.Player Φ α) :
    (Game.on Φ.ν (setup.via Φ.text) (host τ x Φ) last).chance (forget D A) =
      (Game.on Φ.ν (setup.via Φ.text) (Model.host x Φ) last).chance A := by
  have := st.1
  have same (g : (z : Φ.Z) → Φ.V z) : fixed g (play (setup.via Φ.text) (host τ x Φ) last (forget D A)) true =
      fixed g (play (setup.via Φ.text) (Model.host x Φ) last A) true := by
    have e : play (setup.via Φ.text) (host τ x Φ) last (forget D A) =
        play (setup.via Φ.text) (fun y s => (fun r => (firstPart y r.1, r.2)) <$> host τ x Φ y s) last A := by
      simp only [play, forget_eq]
      exact congrArg _ (funext fun y => congrArg (· >>= _) (Small.serve_renamed id firstPart (host τ x Φ) (A y.1) y.2))
    rw [e, Sim.fixed_play rfl (fixed_first τ x g) fun _ _ => rfl, Sim.fixed_play rfl (fun _ _ => rfl) fun _ _ => rfl]
  rw [chance_on, chance_on, le_antisymm (Sim.lazy_mono Φ.ν fun g => (same g).le) (Sim.lazy_mono Φ.ν fun g => (same g).ge)]
theorem forget_map {β : Type} (f : α → β) (A : Model.Player Φ α) :
    (fun vk => f <$> forget D A vk) = forget D fun vk => f <$> A vk := funext fun _ => (Hop.via_map ..).symm
theorem forget_tallied (A : Model.Player Φ α) : tallied (forget D A) = forget D (Model.tallied A) := funext fun vk => by
  rw [tallied, forget_eq, forget_eq, Model.tallied]
  generalize A vk = p, 0 = n
  induction p generalizing n with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b n)
  | ask y k ih => exact congrArg (Prog.ask y) (funext fun r => ih _ _)
theorem forgets : Forgets := fun ρ W D τ Φ x k least weak A st =>
  ⟨by rw [chance, forget_map]; exact forget_on τ x st _ _, by rw [printed, forget_tallied]; exact forget_on τ x st _ _⟩
theorem forget_calls (c : Φ.O ⊕ Move ρ W → Bool) {A : Model.Player Φ α} {vk n} (h : Law.Calls c (A vk) n) :
    Law.Calls c (forget D A vk) n := by
  rw [forget_eq]
  exact one_mul n ▸ calls_via (k := 1) h fun y => ⟨(one_mul _).ge, fun _ => trivial⟩
end Rime.Reasons
