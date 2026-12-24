import Refine.MoulinMajorityFull.Proof.LevelPaceJob
open Refine.MoulinMajorityFull.Coordinator MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup} {α β S : Type} {I : S → Prop}

theorem Rate.then {p : StateT S Prg α} {F : ℕ} (h : Rate I F p) {f : α → StateT S Prg β} {P : β × S → ℕ → ℕ → Prop}
    (hP : Up P) {y : ℕ} (u : ∀ a s t, I s → PS t (t * F + y) ((f a).run s) P) (t : ℕ) (s : S) (hs : I s) :
    PS t (t * F + F + y) ((p >>= f).run s) P := by
  rw [StateT.run_bind]
  exact ps_bind ((h t s y hs).imp fun r t' n' e => (u r.1 r.2 t' e.1).up hP e.2)

theorem calm_signingHere (t : MoulinMajority.Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) :
    Tame (signingHere t i p ts m) := by
  unfold signingHere Tame
  refine fine_bind (fine_ask _ (by simp [Ask.cost]) fun mu => ?_)
  refine fine_bind (fine_flight _ fun r l => ?_)
  refine fine_bind (fine_spread _ _ _ _ _ _ fun w => ?_)
  refine fine_bind (fine_ask _ (by simp [Ask.cost]) fun pick => ?_)
  dsimp only
  split
  · trivial
  · refine fine_bind (fine_opened _ _ _ _ fun v => ?_)
    refine fine_bind (fine_opened _ _ _ _ fun acc => ?_)
    split
    · trivial
    · exact fun _ _ => trivial
theorem lateCost_ge : 2 ^ 16 + 4 ≤ lateCost := by rw [lateCost_def]; exact le_trans roundCost_ge (Nat.le_add_right _ _)
theorem after_le (t : MoulinMajority.Task G) : t.afterCommit.partyList.length ≤ t.partyList.length ∧ t.afterCommit.attempts ≤ t.attempts := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> refine ⟨?_, le_rfl⟩ <;> try exact le_rfl
  simp only [Task.partyList, length_sort]
  exact (List.toFinset_card_le _).trans ((List.length_take_le' _ _).trans (length_sort _).le)
theorem batch_rate : ∀ t (D : RunState G) x, Small D →
    PS t (t * lateCost + lateCost + (lateCost + 1024 + x)) ((batchRun (G := G)).run D) fun r t' n' => Small r.2 ∧ t' * lateCost + x ≤ n' := by
  intro t D x hD
  unfold batchRun
  refine (sc_get (c := 0) (I := Small)).then0 (fun D₁ D₂ _ h₂ => ?_) (up_rate lateCost x) D hD
  refine (early_rate lateCost lateCost_ge _).then (up_rate lateCost x) (y := lateCost + 1024 + x) (fun a D₃ t' h₃ => ?_) t D₂ h₂
  cases a with
  | last m => exact trivial
  | done κ =>
    dsimp only
    refine SC.then0 (sc_modify ?_) (fun _ D₄ _ h₄ => ?_) (up_rate lateCost x) D₃ h₃
    · exact fun D' h => h
    refine (sc_get (c := 0) (I := Small)).then0 (fun D₅ D₆ _ h₆ => ?_) (up_rate lateCost x) D₄ h₄
    refine SC.then0 (sc_modify fun D' h => ?_) (fun _ D₇ _ h₇ => ?_) (up_rate lateCost x) D₆ h₆
    · split_ifs
      exacts [h, ⟨(after_le _).1.trans h.1, (after_le _).2.trans h.2⟩]
    exact (late_rate _ 1024 (calm_loading _ _ _ _ _) t' D₇ x h₇).up (up_rate lateCost x) (by omega)
theorem online_rate (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : ∀ t (D : RunState G) x, Small D →
    PS t (t * lateCost + lateCost + 1024 + x) ((Coordinator.onlineRun p ts m).run D) fun r t' n' => Small r.2 ∧ t' * lateCost + x ≤ n' := by
  intro t D x hD
  unfold Coordinator.onlineRun
  refine (sc_get (c := 0) (I := Small)).then0 (fun D₁ D₂ _ h₂ => ?_) (up_rate lateCost x) D hD
  exact late_rate _ 1024 (calm_signingHere _ _ _ _ _) t D₂ x h₂
theorem cost_verify (pk : PK) (m : Bytes) (s : Sig) : Cost (verify (fun y => query (.ora (.h y))) pk m s) 4 := by
  unfold verify recompute digest
  exact (cost_ora _).next (c' := 3) (fun _ => (cost_ora _).next (c' := 2) (fun _ => (cost_ora _).next (c' := 1)
    (fun _ => (cost_ora _).next (c' := 0) (fun _ => cost_pure trivial) le_rfl) le_rfl) le_rfl) le_rfl
theorem cost_signatures (D : RunState G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) (z : Vals) :
    Cost (D.signatures p ts m z) (ts.length * 4) := by
  unfold RunState.signatures
  refine cost_filterMapM (fun y => ?_) _ ?_
  · rcases y with ⟨τ, n⟩
    rcases hp : D.picks τ with _ | y
    · simp only [hp]; exact cost_pure trivial
    rcases hw : D.wt τ with _ | wt
    · simp only [hp, hw]; exact cost_pure trivial
    simp only [hp, hw]
    exact (cost_verify _ _ _).next (c' := 0) (fun _ => cost_pure trivial) le_rfl
  · rw [List.length_zipIdx]
    exact (List.length_filter_le _ _).trans (List.length_filter_le _ _)
def JobFit : Job G → Prop
  | .batch D => Small D
  | .session D _ ts _ => Small D ∧ ts.length ≤ 32
theorem job_cost (j : Job G) (hj : JobFit j) (t : ℕ) :
    PS t (t * lateCost + lateCost + (lateCost + 1024 + 128)) j.run fun r _ _ => ∀ D p, r = .ready D p → Small D := by
  cases j with
  | batch D =>
    simp only [Job.run]
    refine ps_bind ((batch_rate t D 128 hj).imp fun r t' n' e => ?_)
    rcases r with ⟨_ | p, D'⟩
    · exact fun D₁ p₁ h => by simp only [Ended.ready.injEq] at h; exact h.1 ▸ e.1
    · exact trivial
  | session D p ts m =>
    simp only [Job.run]
    refine ps_bind (((online_rate p ts m t D (lateCost + 128) hj.1).up (up_rate lateCost (lateCost + 128)) (by omega)).imp
      fun r t' n' e => ?_)
    have h2 := hj.2
    rcases r with ⟨_ | z, D'⟩
    · intro D₁ p₁ h; cases h
    · refine ((cost_signatures D' p ts m _).map_all (Q := fun r => ∀ D p, r = Ended.ready D p → Small D) _
        (fun _ => by intro D₁ p₁ h; cases h) t' (n' - ts.length * 4)).imp (fun _ _ _ e => e.2.2) |>.up
        (fun _ _ _ _ _ h _ _ => h) (by omega)
end Refine.MoulinMajorityFull.Level
