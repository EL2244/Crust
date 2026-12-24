import MoulinHelped.Adaptive.Proof.SolveAround
import MoulinHelped.Adaptive.Proof.SolveBatch
import MoulinHelped.Adaptive.Proof.SolveCheck
import MoulinHelped.Adaptive.Proof.SolveMake
/-! # The linear system of a key generation or plain batch has a solution -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {D : Finset (Party G)} {j : Party G} {X : Scene G} {total : OutputShares}

theorem Due.told (h : Due D j X) (hk : X.d.task.slots = 0) : X.κ.revealed = (X.P.course X.d).out.revealed ∧
    (∀ τ, (X.κ.revealed τ).isSome → τ < X.d.task.attempts) ∧
    (#(X.d.reply 3).audited = X.d.task.audits ∧ (X.d.reply 3).audited ⊆ range X.d.task.candidates) ∧
    ∀ last, (X.P.program (signsOf (X.d.reply 3).sum) (candidateOf X.d.task (X.d.reply 3))).Lays X.P.firstKeptMask last →
      ∃ n, last n (X.P.course X.d).out := by
  letI := Bad.of D
  have E := h.plain hk
  obtain ⟨y₀, R⟩ := shapes G X h.okD E h.plan.2
  obtain ⟨⟨γ, tr⟩, -⟩ := Scene.course_spec h.okD E h.plan.2
  obtain ⟨γ₀, tr₀⟩ := R.trace
  obtain ⟨eo, -⟩ : y₀.out = (X.P.course X.d).out ∧ y₀.seen = (X.P.course X.d).seen ∧ γ₀ = γ := by simpa using tr₀.symm.trans tr
  refine ⟨eo ▸ R.told, fun τ hτ => (R.nx τ (R.told ▸ hτ)).1, Scene.audited_plain E R, fun last hl => ?_⟩
  simp only [Plan.trace] at tr
  split_ifs at tr
  exact lays_walk tr hl
theorem Reach.fst (h : Reach X total) {x : Output} {k : ℕ} (hk : (size X x).1 ≤ k) : (total x k).1 = 0 := by
  rw [h x]; exact if_neg (not_lt.2 hk)
theorem Reach.snd (h : Reach X total) {x : Output} {k : ℕ} (hk : (size X x).2 ≤ k) : (total x k).2 = 0 := by
  rw [h x]; exact if_neg (not_lt.2 hk)

attribute [local irreducible] keygenProgram in
theorem solver_make (h : Due D j X) (kind : X.d.task matches .keygen _) (reach : Reach X total) :
    Solves D j X.crew X.d X.κ total (solver X.d total) := by
  letI := Bad.of D
  obtain ⟨ρ, ht⟩ : ∃ ρ, X.d.task = .keygen ρ := by
    revert kind; cases X.d.task <;> simp
  have K : X.d.task.attempts = 0 := by rw [ht]; rfl
  have hk : X.d.task.slots = 0 := by rw [ht]; rfl
  have hP : X.P.firstKeptMask = 5665 ∧ X.P.kept = 13171 ∧ ∀ e c, X.P.program e c = keygenProgram X.d.task.row (cell true) e := by
    rw [h.plan.1, ht]; simp only [Task.plan, true_and, implies_true]
  obtain ⟨-, lt, aud, lays⟩ := h.told hk
  rw [solver, solution, ← h.plan.1, if_pos K]
  refine solves_around checksKept h hk _ _ (fun c hc => ?_) (fun U hU => ?_) fun x k => ?_
  · have := mem_range.1 (aud.2 hc)
    rw [Task.cands_plain hk] at this; omega
  · obtain ⟨n, hn⟩ := lays _ (by rw [hP.1, hP.2.2]; exact laidMake _ _)
    refine hn total U (fun x k le => reach.fst ?_) (hP.2.1 ▸ hU)
    unfold size; rw [if_pos K]; cases x <;> exact le
  · cases x with
    | tieMask =>
      dsimp only
      split_ifs with a
      · exact (if_pos a.2).symm
      · exact reach.snd (by unfold size; rw [if_pos K]; dsimp only; omega)
    | nonce τ =>
      dsimp only
      rw [if_neg fun a => by have := lt τ a.1; omega]
      exact reach.snd (by unfold size; rw [if_pos K]; exact Nat.zero_le _)
    | macKeys =>
      dsimp only
      rw [if_pos K]
      dsimp only
      split_ifs with a
      · simp only [keptMake]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
      · exact reach.snd (by unfold size; rw [if_pos K]; dsimp only; omega)
    | tagTest =>
      dsimp only
      split_ifs with a
      · simp only [keptMake]; rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
      · exact reach.snd (by unfold size; rw [if_pos K]; dsimp only; omega)
    | _ => exact reach.snd (by unfold size; rw [if_pos K]; exact Nat.zero_le _)

theorem solver_batch (h : Due D j X) (K : X.d.task.attempts ≠ 0) (hk : X.d.task.slots = 0) (reach : Reach X total) :
    Solves D j X.crew X.d X.κ total (solver X.d total) := by
  letI := Bad.of D
  obtain ⟨S, key, ⟨n, k, w, b⟩, ht⟩ : ∃ S key z, X.d.task = .batch S key z := by
    revert K; cases X.d.task <;> simp [Task.attempts]
  have hn : X.d.task.attempts = n := by rw [ht]; rfl
  have ok := h.task hk
  have n4 : 4 ≤ n ∧ n ≤ 32 := by rw [ht] at ok; exact ⟨ok.2.2.2.1, ok.2.2.2.2.1⟩
  have hP : X.P.firstKeptMask = 5632 * n + 2816 ∧ X.P.kept = 6130 * n + 2816 + X.d.task.macCount.1 ∧
      ∀ e c, X.P.program e c = batchProgram X.d.task.row (cell true) e n c := by
    rw [h.plan.1, ht]; simp only [Task.plan, true_and, implies_true]
  obtain ⟨told, lt, aud, lays⟩ := h.told hk
  have len := lives_length aud
  have nd := lives_nodup X.d.task (X.d.reply 3)
  have low (c) (hc : c ∈ lives X.d.task (X.d.reply 3)) : c < 2 * n := by
    have := (mem_lives.1 hc).1; rwa [Task.cands_plain hk, hn] at this
  rw [solver, solution, ← h.plan.1, if_neg K, hn]
  have first {m : ℕ} (hm : m < 5632 * n) : cat (6130 * n + 2816, 5632 * n) (keptBatch n (lives X.d.task (X.d.reply 3)) total) (total .macKeys) m =
      keptBatch n (lives X.d.task (X.d.reply 3)) total m := Prod.ext (if_pos (by dsimp only; omega)) (if_pos hm)
  refine solves_around checksKept h hk _ _ (fun c hc g hg => ?_) (fun U hU => ?_) fun x k => ?_
  · have := mem_range.1 (aud.2 hc)
    rw [Task.cands_plain hk, hn] at this
    rw [first (by omega), keptBatch, if_pos (by omega), show (2816 * c + g) / 2816 = c by omega, if_neg fun m => (mem_lives.1 m).2 hc]
  · obtain ⟨m, hm⟩ := lays _ (by rw [hP.1, hP.2.2, funext (live_eq _ _)]; exact laidBatch _ _ n X.d.task.macCount.1 _ (by rw [Task.macCount, hn]) n4.1 n4.2 nd (len.trans hn) low)
    refine hm total U (fun x k le => reach.fst ?_) (fun m lt => (hU m (by omega)).trans (if_pos lt)) fun m lt => (hU _ (by omega)).trans ?_
    · unfold size; rw [if_neg K, told]
      cases x <;> simp only [sizeBatch] at le ⊢ <;> first | exact le | (split_ifs at le ⊢ <;> exact le)
    · simp only [cat, if_neg (Nat.not_lt.2 (Nat.le_add_right _ m)), Nat.add_sub_cancel_left]
  · cases x with
    | tieMask =>
      dsimp only
      rw [if_neg fun a => K a.1]
      exact reach.snd (by unfold size; rw [if_neg K]; exact Nat.zero_le _)
    | nonce τ =>
      dsimp only
      split_ifs with a
      · have lt' : τ < (lives X.d.task (X.d.reply 3)).length := len ▸ lt τ a.1
        have m := List.getElem_mem lt'
        have := low _ m
        rw [live_eq, List.getD_eq_getElem _ _ lt', first (by omega), keptBatch, if_pos (by omega), show ∀ c, (2816 * c + k) / 2816 = c by omega, if_pos m,
          nd.idxOf_getElem, show ∀ c, (2816 * c + k) % 2816 = k by omega]
      · refine reach.snd ?_
        unfold size; rw [if_neg K]; dsimp only
        split_ifs with b
        · exact not_lt.1 fun l => a ⟨b, l⟩
        · exact Nat.zero_le _
    | macKeys =>
      dsimp only
      rw [if_neg K]
      dsimp only
      split_ifs with a
      · simp only [hn, cat, if_neg (Nat.not_lt.2 (Nat.le_add_right _ k)), Nat.add_sub_cancel_left]
      · exact reach.snd (by unfold size; rw [if_neg K]; exact not_lt.1 a)
    | tagTest =>
      dsimp only
      rw [if_neg fun a => K a.1]
      exact reach.snd (by unfold size; rw [if_neg K]; exact Nat.zero_le _)
    | _ => exact reach.snd (by unfold size; rw [if_neg K]; dsimp only; first | exact Nat.zero_le _ | (split_ifs <;> exact Nat.zero_le _))

theorem solvableMake : SolvableMake := fun _ _ _ X _ h kind reach => by
  rw [delta, if_pos (show X.d.task.slots = 0 by revert kind; cases X.d.task <;> simp [Task.slots])]; exact solver_make h kind reach
theorem solvableBatch : SolvableBatch := fun _ _ _ _ _ h kind reach => by
  rw [delta, if_pos kind.2]; exact solver_batch h kind.1 kind.2 reach
end MoulinHelped.Adaptive.Patch
