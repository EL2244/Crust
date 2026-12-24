import Block.Engine.Proof.Witness.CalmRun
open MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine.Witness
open Classical Finset MoulinBlock.Engine.Witness.Calm
variable {G : Setup} {X : Crew G} {D : Scene G}

theorem Calm.kept_old (out : Results) {j : Party G} (hj : j ∈ D.t.old) : keptOf X D out j =
    ⟨shares X D j, X.given D j, some out, (X.ran D).2.1, X.shown D, (X.ran D).2.2, (X.τ j).x.loose, (X.coins D).1.2⟩ :=
  if_pos hj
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
theorem Calm.Even.outcome_cases (h : Even X D) (skip : Set Test) :
    outcome X D skip = (fun _ => none) ∨ Settled D (outcome X D skip) := by
  unfold outcome
  cases (X.ran D).1 with
  | none => exact .inl rfl
  | some out =>
    simp only [Option.elim]
    split_ifs
    exacts [.inr (h.settled out), .inl rfl]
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
theorem passes (hO : OwnR) (hS : Sums) (hR : RangedOf) : Passes := by
  intro G D g τ c hD hτ
  let X : Crew G := ⟨τ, c, g⟩
  have h : Calm.Fair X D := ⟨hO, hS, hD, fun j hj => hR G j _ _ (hτ j hj)⟩
  have e0 := h.calm_eq (skip := ∅) (by simp) (by simp)
  have e1 := h.calm_eq (skip := {.e1, .e2, .binds, .claims, .ko, .e6, .e7}) (by simp) (by simp)
  have e2 := h.calm_eq (skip := .univ) (by simp) (by simp)
  refine ⟨e0.trans (.trans ?_ e1.symm), fun k hk => ?_, fun k hk hs => ?_⟩
  · simp [outcome, Pass]
  · obtain rfl : k = outcome X D .univ := (PMF.mem_support_pure_iff _ _).1 (e2 ▸ hk)
    cases ho : (X.ran D).1 with
    | none => exact .inl (by unfold Crew.ran at ho; rw [← Crew.tossed_eq] at ho; exact ho)
    | some out =>
      refine .inr ?_
      rw [outcome, ho, Option.elim, if_pos fun j _ => by simp [Pass]]
      exact h.even.settled out
  · obtain rfl : k = outcome X D ∅ := (PMF.mem_support_pure_iff _ _).1 (e0 ▸ hk)
    refine (h.even.outcome_cases ∅).resolve_left fun e => ?_
    obtain ⟨j, hj⟩ := h.even.old
    simpa [e] using hs j hj
end MoulinBlock.Engine.Witness
