import Ml87.Glaze.Moulin.Proof.Engine.KerLaw
import Ml87.Glaze.Moulin.Proof.Engine.RunLaw
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.CopyMember
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.CopySeat
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.SumKo
-- A copy of `MoulinUnaided.Proof.EngineWitness.Copy`, cut to what is used here, with no constant changed.
open Common Common.Coin Shared.Circuit.Stock Moulin.Base
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Moulin.Engine.Setup} {ι α β : Type}

theorem lawD_family_pair [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (p : ι → Moulin.Engine.PartyProg G α) :
    Moulin.Engine.lawD false (Moulin.Engine.family fun i => p i >>= fun a => (a, ·) <$> Coin.unif β) =
      (Moulin.Engine.lawD false (Moulin.Engine.family p)).bind fun a => (PMF.uniformOfFintype (ι → β)).map fun b i => (a i, b i) := by
  rw [Moulin.Engine.lawD_eq, Moulin.Engine.lawD_eq, Moulin.Engine.lawOf_family_bind, Moulin.Engine.lawOf_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [Moulin.Engine.lawOf_family_map, Moulin.Engine.Ker.lawOf_family_flat _ id _ (by rw [Moulin.Engine.lawOf_unif, PMF.map_id]), PMF.map_comp]
  rfl
theorem run_pair (p : Moulin.Engine.PartyProg G α) (q : Moulin.Engine.PartyProg G β) {γ : Type} (f : α → β → Moulin.Engine.Steps G γ) :
    (OptionT.lift p >>= fun a => OptionT.lift q >>= f a).run = (p >>= fun a => (a, ·) <$> q) >>= fun x => (f x.1 x.2).run := by
  simp only [Moulin.Engine.run_lift_bind, bind_assoc, bind_map_left]
attribute [local irreducible] Coin.unif taped Moulin.Engine.drawn Moulin.Engine.family
theorem lifts : Lifts := by
  intro G D g
  let q (j : Moulin.Engine.Party G) : Moulin.Engine.PartyProg G (Tape G × (Fin 3 → Moulin.Engine.Coins G)) := taped j >>= fun τ => (τ, ·) <$> Coin.unif (Fin 3 → Moulin.Engine.Coins G)
  have hq (j) : Moulin.Engine.Quiet (q j) := (quiet_taped j).bind fun _ => (Moulin.Engine.Quiet.unif _).map _
  let f (j : Moulin.Engine.Party G) (x : Tape G × (Fin 3 → Moulin.Engine.Coins G)) : Moulin.Engine.PartyProg G (Option (Moulin.Engine.Kept G)) :=
    (if j ∈ D.t.old then x.1.replay D j ∅ x.2 else Moulin.Engine.newcomer j (D.t.to.getD 0)).run
  have h1 (j) : Moulin.Engine.Same false (if j ∈ D.t.old then (do D.party j (← Moulin.Engine.drawn j) : Moulin.Engine.Steps G _)
      else Moulin.Engine.newcomer j (D.t.to.getD 0)).run (q j >>= f j) := by
    by_cases hj : j ∈ D.t.old
    · simp only [f, if_pos hj]
      rw [← run_pair (taped j) (Coin.unif (Fin 3 → Moulin.Engine.Coins G)) fun τ c => τ.replay D j ∅ c]
      exact fun σ h u => (copied G D j false σ h u).symm
    · simp only [f, if_neg hj]
      exact (Moulin.Engine.Same.drop (hq j) _).symm
  refine (lawD_together_same _ _ _ h1).trans ((lawD_together_quiet _ _ 31 q hq f).trans ?_)
  rw [lawD_family_pair, PMF.bind_bind]
  exact congrArg _ (funext fun τ => PMF.bind_map _ _ _)

attribute [local irreducible] Crew.ran Crew.shown Tape.Goes Tape.sent
end MoulinUnaided.Engine.Witness
