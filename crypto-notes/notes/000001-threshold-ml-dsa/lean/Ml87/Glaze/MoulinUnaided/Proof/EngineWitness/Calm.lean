import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.CalmRun
-- A copy of `MoulinUnaided.Proof.EngineWitness.Calm`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset MoulinUnaided.Engine.Witness.Calm
variable {G : Setup} {X : Crew G} {D : Scene G}

theorem Calm.kept_old (out : Results) {j : Party G} (hj : j ∈ D.t.old) : keptOf X D out j =
    ⟨shares X D j, X.given D j, some out, (X.ran D).2.1, X.shown D, (X.ran D).2.2, (X.τ j).x.loose⟩ := if_pos hj
theorem Calm.kept_given (out : Results) (j : Party G) : (keptOf X D out j).given = X.given D j := by
  unfold keptOf
  split_ifs <;> rfl
theorem Calm.Even.sum_kept (h : Even X D) (out : Results) {v : Var} (hv : InRun D.L v)
    (hs : ∀ p c, v = .inr (p, c) → ¬ D.L.Shown D.t p c) : ∑ j ∈ D.t.old, (keptOf X D out j).σ v = X.val D v := by
  rw [← h.sum_shares hv hs]
  exact sum_congr rfl fun j hj => by rw [kept_old out hj]
theorem Calm.Even.settled (h : Even X D) (out : Results) :
    Settled D fun j => if j ∈ D.t.old ∪ D.t.new then some (keptOf X D out j) else none := by
  refine ⟨keptOf X D out, X.fresh D, fun j hj => if_pos hj, fun v hv hs => h.sum_kept out hv hs, fun j hj => ?_,
    fun ρ hρ => ⟨fun p => ?_, fun l => ?_⟩⟩
  · rw [kept_old out hj]
    exact ⟨fun p c hs => if_pos hs, truly_true _ _ _ _ _, fun i hi => by rw [kept_old out hi]⟩
  · obtain ⟨F, h1, h2, h3⟩ := given_poly X h.start hρ p
    exact ⟨F, h1, h2, fun i _ => by rw [h3, kept_given]⟩
  · obtain ⟨F, h1, h2, h3⟩ := given_polyq X h.start hρ l
    exact ⟨F, h1, h2.trans (congrArg _ (sum_congr rfl fun j hj => by rw [kept_old out hj])), fun i _ => by rw [h3, kept_given]⟩
theorem Calm.pass_of_goes {j : Party G} (h : (X.τ j).Goes (X.late D) j (challenge (X.coins D).2.2)) : Pass X D ∅ j :=
  ⟨.inr (pr_congr (X.τ j) (D := X.late D) (D' := early X D) rfl rfl rfl rfl ▸ h.1),
    .inr ((T15_congr _ (after_alike X (laned X D) 0 6 le_rfl)).2 h.2.1), .inr h.2.2.1, .inr h.2.2.2⟩
theorem calm_holds (hO : OwnR) (hS : Sums) : Calm := by
  intro G D X hD hX
  have h : Calm.Fair X D := ⟨hO, hS, hD, hX⟩
  refine fun out ho hg => ⟨keptOf X D out, ?_, h.even.settled out, fun v hv hs => h.even.sum_kept out hv hs,
    fun j _ => kept_given out j, fun j hj => by rw [kept_old out hj]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  rw [h.calm_eq (by simp) (by simp), outcome, show (X.ran D).1 = some out from ho]
  exact congrArg _ (if_pos fun j hj => pass_of_goes (hg j hj))
end MoulinUnaided.Engine.Witness
