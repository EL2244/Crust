import MoulinHelped.Witness.Controls.RunShowWalkSplit
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

variable {U : Above G3}

theorem seat3_cases (j : Party G3) : j = s0 ∨ j = s1' ∨ j = s2 := by
  rcases j with ⟨k, hk⟩
  have hk' : k < 3 := hk
  interval_cases k
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem fixed_table (μ : Mode G3 (Laws U)) (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3)
    (h : w.tables.length = 0) : (fixedMode μ T δ).table w = pure T := by
  have h' : w.tables = [] := List.eq_nil_of_length_eq_zero h
  simp [fixedMode, fixDith, Mode.fixT, h']

theorem fixed_dith (μ : Mode G3 (Laws U)) (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (a : PrepRun G3)
    (h : ¬ DrewSeat a.party w) : (fixedMode μ T δ).dither w a = pure (δ a.party) := by
  have h01 : s0 ≠ s1' := by decide
  have h02 : s0 ≠ s2 := by decide
  have h12 : s1' ≠ s2 := by decide
  rcases seat3_cases a.party with hs | hs | hs <;> rw [hs] at h <;>
    simp [fixedMode, fixDith, hs, h, h01, h02, h12, h01.symm, h02.symm, h12.symm]

def walkDith (δ : Party G3 → ℕ → Pair) (a : PrepRun G3) : ℕ → Pair :=
  if a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then δ a.party else a.own.2

theorem walk_start_eq (mem : Member) (lock : Bool) (ρ : Task G3 → Plan) (μ : Mode G3 (Laws U)) (T : Table G3)
    (δ : Party G3 → ℕ → Pair) (w : World G3) (s : U.σ) (j : Party G3) (t : Task G3) (ht : t.Ok)
    (hj : j ∈ (t.parties ∪ t.receivers) \ G3.corrupt) (hn : w.runs.length < G3.maxRuns) (hs : μ.takes t j s = PMF.pure (true, s))
    (hc : t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    {k : Broadcast G3 → (Party G3 → MoulinMajority.Vals) → PreCommit G3 (PrepResult G3)} (hk : mem (ρ t) t j = .send {} k) :
    stepC mem lock ρ (fixedMode μ T δ) (.start j t) (w, s) =
      PMF.pure (.sent {}, { w with runs := w.runs ++ [fresh t j k] }, s) := by
  simp only [stepC, answerC, StateT.run_bind]
  rw [show StateT.run ((fixedMode μ T δ).takes t j) s = PMF.pure (true, s) from hs]
  rw [show (PMF.pure (true, s) : PMF (Bool × U.σ)) = pure (true, s) from rfl, pure_bind]
  dsimp only
  rw [if_pos ⟨ht, hj, hn, rfl, hc⟩, hk]
  simp only [World.settle, Run.send, StateT.run_pure]
  refine (PMF.pure_map _ _).trans ?_
  congr
  simp [fresh, List.set_append_right]

theorem walk_reply_eq (mem : Member) (lock : Bool) (ρ : Task G3 → Plan) (μ : Mode G3 (Laws U)) (T : Table G3)
    (δ : Party G3 → ℕ → Pair) (w : World G3) (s : U.σ) (c : ℕ) (r : Broadcast G3) (p : Private G3) (a : PrepRun G3)
    (hc : w.runs[c]? = some a) {k : PreCommit G3 (PrepResult G3)}
    (hk : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr k))
    (hn : a.transcript.past.length = 0 → r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)
    (hT : ∀ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G3).sid = some I → (w.tables.lookup I).isSome = false →
      w.tables.length = 0)
    (hD : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 → ¬ DrewSeat a.party w) :
    stepC mem lock ρ (fixedMode μ T δ) (.reply c r p) (w, s) = PMF.map (fun r => (r.1.1, r.1.2, r.2))
      (((w.noted ⟨a.transcript.task, r :: a.transcript.past⟩ T).settle (fixedMode μ T δ) c (Witness.heard a r p (walkDith δ a)) k).run s) := by
  simp only [stepC, answerC, hc, hk]
  have hq : ¬ (a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)) :=
    fun h => h.2 (hn h.1)
  rw [if_neg hq]
  dsimp only
  unfold World.noted
  have hdi : ∀ (w' : World G3) (b : PrepRun G3), w'.runs = w.runs → b.party = a.party →
      a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 →
      (fixedMode μ T δ).dither w' b = pure (δ a.party) := fun w' b hw' hb hc => by
    rw [fixed_dith μ T δ w' b (by
      rw [hb]; intro h'; apply hD hc; obtain ⟨e, he, h1, h2⟩ := h'; exact ⟨e, hw' ▸ he, h1, h2⟩), hb]
  rcases hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G3).sid with _ | I
  · dsimp only
    by_cases hc : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0
    · simp only [if_pos hc, walkDith, Witness.heard, pure_bind]
      simp (disch := first | rfl | exact hc) only [hdi, pure_bind]; rfl
    · simp only [if_neg hc, walkDith, Witness.heard, pure_bind]; rfl
  · dsimp only
    split
    · by_cases hc : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0
      · simp only [pure_bind, if_pos hc, walkDith, Witness.heard]
        simp (disch := first | rfl | exact hc) only [hdi, pure_bind]; rfl
      · simp only [pure_bind, if_neg hc, walkDith, Witness.heard]; rfl
    · rename_i hl
      have hl' : (w.tables.lookup I).isSome = false := by rw [Bool.not_eq_true] at hl; exact hl
      rw [fixed_table μ T δ w (hT I hd hl')]
      by_cases hc : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0
      · simp only [map_pure, pure_bind, if_pos hc, walkDith, Witness.heard]
        simp (disch := first | rfl | exact hc) only [hdi, pure_bind]; rfl
      · simp only [map_pure, pure_bind, if_neg hc, walkDith, Witness.heard]; rfl
end MoulinHelped.Ablation.Game
