import MoulinMajority.Proof.FlowBase
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.PostPlan
import MoulinMajority.Witness.Controls.GameSpec
import MoulinMajority.Witness.Runs.Early
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Ablation.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Ablation.Game (Member answerC stepC)
variable {G : Setup} {U : Above G}

theorem reply_eqC (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G (Laws U)) (T : Table G) (v : ℕ → Pair)
    (w : World G) (s : U.σ) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (hc : w.runs[c]? = some a)
    {k : PreCommit G (PrepResult G)} (hk : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr k))
    (hn : a.transcript.past.length = 0 → r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)
    (hT : ∀ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I → (w.tables.lookup I).isSome = false → μ.table w = pure T)
    (hD : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 →
      μ.dither (w.noted ⟨a.transcript.task, r :: a.transcript.past⟩ T) { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none } = pure v) :
    stepC mem lock ρ μ (.reply c r p) (w, s) = PMF.map (fun r => (r.1.1, r.1.2, r.2))
      (((w.noted ⟨a.transcript.task, r :: a.transcript.past⟩ T).settle μ c (heard a r p
        (if a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then v else a.own.2)) k).run s) := by
  simp only [stepC, answerC, hc, hk]
  have hq : ¬ (a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)) :=
    fun h => h.2 (hn h.1)
  rw [if_neg hq]
  dsimp only
  unfold World.noted at hD ⊢
  by_cases hv : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0
  · have hD' := hD hv
    rcases hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · simp only [hd] at hD'
      simp only [hv, ne_eq, not_false_eq_true, true_and, and_true, and_self, if_true, pure_bind, hD', heard]
      try rfl
    · simp only [hd] at hD'
      by_cases hl : (w.tables.lookup I).isSome = true
      · simp only [hl, if_true] at hD'
        simp only [hl, if_true, hv, ne_eq, not_false_eq_true, true_and, and_true, and_self, pure_bind, hD', heard]
        try rfl
      · simp only [hl, if_false, Bool.false_eq_true] at hD'
        simp only [hl, if_false, Bool.false_eq_true, hT I hd (Bool.eq_false_iff.2 hl), map_pure, pure_bind, hv, ne_eq, not_false_eq_true, true_and, and_true, and_self,
          if_true, hD', heard]
        try rfl
  · rcases hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · simp only [hv, if_false, pure_bind, heard]
      try rfl
    · by_cases hl : (w.tables.lookup I).isSome = true
      · simp only [hl, if_true, hv, if_false, pure_bind, heard]
        try rfl
      · simp only [hl, if_false, Bool.false_eq_true, hT I hd (Bool.eq_false_iff.2 hl), map_pure, pure_bind, hv, heard]
        try rfl
end MoulinMajority.Packed.Ablation.Walk
