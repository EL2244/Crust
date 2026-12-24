import Freshet.Proof.Core.BoundBind
/-! # Splitting the win by reuse of a binding

A win with consent at binding reuses no binding. A win with consent at the answer either reuses no binding, or reuses the
binding of a slot that was not answered; slots lie below `cap`. So the chance of a win is at most the chance of a win with
no reused binding, plus, for each slot, the chance of a win that reuses its unanswered binding. -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- Slots lie below `cap`. -/
def SlotsBelow (st : State S) : Prop := ∀ k, (st.slots k).isSome → k < S.cap

theorem step_below (a : Rho × Mat) (x : Move S.X S.Off) (st : State S) (h : SlotsBelow st) :
    Leaves (fun r => SlotsBelow r.2) (step S a x st) := by
  cases x with
  | hash y => exact leaves_map _ fun _ => h
  | key r o => show Leaves _ (pure _); cases st.t <;> exact h
  | «show» k g =>
    simp only [step]
    rcases ht : st.t with _ | t
    · exact h
    rcases hs : st.slots k with _ | e
    · dsimp only
      by_cases hk : k < S.cap
      · rw [if_pos hk]
        exact leaves_seq' _ fun y => fun j hj => by
          by_cases c : j = k
          · subst c; exact hk
          · simp only [update_of_ne c] at hj; exact h j hj
      · rw [if_neg hk]; exact h
    · exact h
  | bind k msg w1 =>
    simp only [step]
    rcases ht : st.t with _ | t
    · exact h
    rcases hs : st.slots k with _ | e
    · exact h
    dsimp only
    rcases hb : e.bound with _ | bb
    · refine leaves_seq' _ fun salt => leaves_seq' _ fun mu => leaves_seq' _ fun c => fun j hj => ?_
      by_cases cj : j = k
      · subst cj; exact h j (by simp [hs])
      · simp only [update_of_ne cj] at hj; exact h j hj
    · exact h
  | answer k =>
    show Leaves _ (pure _)
    rcases hs : st.slots k with _ | e
    · exact h
    · dsimp only
      rcases hb : e.bound with _ | b
      · exact h
      · dsimp only; split
        · intro j hj
          by_cases cj : j = k
          · subst cj; exact h j (by simp [hs])
          · simp only [update_of_ne cj] at hj; exact h j hj
        · exact h

theorem serve_inv {σ α : Type} {h : (x : Move S.X S.Off) → σ → Prg (x.Reply × σ)} {Inv : σ → Prop}
    (step : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (p : Prog (Move S.X S.Off) Move.Reply α) (s : σ)
    (i : Inv s) : Leaves (fun r => Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact i
  | draw q k ih => exact fun b => ih b s i
  | ask x k ih => exact leaves_seq (step x s i) fun r hr => ih r.1 r.2 hr

/-- **The end splits.** -/
theorem winsE_split (E E1 : (ℕ → Option Slot) → Bytes × Salt × Sig → Prop) (E2 : ℕ → (ℕ → Option Slot) → Bytes × Salt × Sig → Prop)
    (hE : ∀ (st : State S) out, SlotsBelow st → E st.slots out → E1 st.slots out ∨ ∃ n ∈ range S.cap, E2 n st.slots out)
    (a : Rho × Mat) (out : Bytes × Salt × Sig) (st : State S) (hst : SlotsBelow st) (T : Tb) :
    oddsAt (winsE E a out st) T ≤ oddsAt (winsE E1 a out st) T + ∑ n ∈ range S.cap, oddsAt (winsE (E2 n) a out st) T := by
  unfold winsE
  rcases ht : st.t with _ | t
  · simp [oddsAt]
  · dsimp only
    have op : ∀ (P : Prop) (T : Tb), oddsAt (pure P) T = ind P := fun P T => by simp [oddsAt, lawWith_pure, mean_pure]
    rw [oddsAt_seq, oddsAt_seq]
    simp only [oddsAt_seq, op]
    rw [← mean_sum, ← mean_add]
    refine mean_mono _ fun r _ => ?_
    by_cases hr : r.1 ∧ E st.slots out
    · rw [ind_pos hr]
      rcases hE st out hst hr.2 with h1 | ⟨n, hn, h2⟩
      · exact le_add_right (le_of_eq (ind_pos ⟨hr.1, h1⟩).symm)
      · refine le_add_left ?_
        exact (le_of_eq (ind_pos ⟨hr.1, h2⟩).symm).trans (Finset.single_le_sum (f := fun n => ind (r.1 ∧ E2 n st.slots out))
          (fun _ _ => bot_le) hn)
    · rw [ind_neg hr]; exact bot_le
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem odds_gameE_eq (E : (ℕ → Option Slot) → Bytes × Salt × Sig → Prop) (𝒜 : Adversary S) :
    oddsAt (gameE S E 𝒜) (fun _ => none) = mean (unif (Rho × Mat)) fun a => mean S.share fun s =>
      mean (lawWith roH ((𝒜 a).serve (step S a) ⟨s, none, 0, fun _ => none⟩) fun _ => none)
        fun r => oddsAt (winsE E a r.1.1 r.1.2) r.2 := by
  unfold gameE; rw [oddsAt_sample]; refine congrArg _ (funext fun a => ?_); rw [oddsAt_sample]
  refine congrArg _ (funext fun s => ?_); rw [oddsAt_seq]

theorem below_end (a : Rho × Mat) (𝒜 : Adversary S) (s : Pair) :
    ∀ r ∈ (lawWith roH ((𝒜 a).serve (step S a) ⟨s, none, 0, fun _ => none⟩) fun _ => none).support,
      SlotsBelow r.1.2 :=
  lawWith_leaves (serve_inv (fun x st h => step_below a x st h) (𝒜 a) _ (fun k h => by simp at h)) _

/-- **The chance splits.** -/
theorem pr_split (E E1 : (ℕ → Option Slot) → Bytes × Salt × Sig → Prop) (E2 : ℕ → (ℕ → Option Slot) → Bytes × Salt × Sig → Prop)
    (hE : ∀ (st : State S) out, SlotsBelow st → E st.slots out → E1 st.slots out ∨ ∃ n ∈ range S.cap, E2 n st.slots out)
    (𝒜 : Adversary S) :
    Pr (gameE S E 𝒜) ≤ Pr (gameE S E1 𝒜) + ∑ n ∈ range S.cap, Pr (gameE S (E2 n) 𝒜) := by
  simp only [pr_eq]
  rw [← ENNReal.toReal_sum (fun n _ => oddsAt_ne_top _ _), ← ENNReal.toReal_add (oddsAt_ne_top _ _)
    (ENNReal.sum_ne_top.2 fun n _ => oddsAt_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨oddsAt_ne_top _ _, ENNReal.sum_ne_top.2 fun n _ => oddsAt_ne_top _ _⟩) ?_
  simp only [odds_gameE_eq]
  rw [← mean_sum, ← mean_add]
  refine mean_mono _ fun a _ => ?_
  rw [← mean_sum, ← mean_add]
  refine mean_mono _ fun s _ => ?_
  rw [← mean_sum, ← mean_add]
  exact mean_mono _ fun r hr => winsE_split E E1 E2 hE a r.1.1 r.1.2 (below_end a 𝒜 s r hr) r.2

/-- The chance grows with the end predicate. -/
theorem pr_mono (E E1 : (ℕ → Option Slot) → Bytes × Salt × Sig → Prop)
    (hE : ∀ (st : State S) out, E st.slots out → E1 st.slots out) (𝒜 : Adversary S) :
    Pr (gameE S E 𝒜) ≤ Pr (gameE S E1 𝒜) := by
  simp only [pr_eq]
  refine ENNReal.toReal_mono (oddsAt_ne_top _ _) ?_
  simp only [odds_gameE_eq]
  refine mean_mono _ fun a _ => mean_mono _ fun s _ => mean_mono _ fun r _ => ?_
  unfold winsE
  rcases r.1.2.t with _ | t
  · exact le_rfl
  · dsimp only; rw [oddsAt_seq, oddsAt_seq]
    refine mean_mono _ fun r' _ => ?_
    simp only [oddsAt, lawWith_pure, mean_pure]
    exact ind_mono fun h => ⟨h.1, hE _ _ h.2⟩

/-- **Consent at binding reuses no binding.** -/
theorem chance_consentBind_le (𝒜 : Adversary S) : chance S consentBind 𝒜 ≤ Pr (gameE S noReuse 𝒜) := by
  unfold chance; rw [game_eq_gameE]
  exact pr_mono _ _ (fun st out h k e he b hb hm => h k e he b hb hm.1) 𝒜

/-- **Consent at the answer reuses no binding, or an unanswered one.** -/
theorem chance_consentAnswer_le (𝒜 : Adversary S) :
    chance S consentAnswer 𝒜 ≤ Pr (gameE S noReuse 𝒜) + ∑ n ∈ range S.cap, Pr (gameE S (reuseAt n) 𝒜) := by
  unfold chance; rw [game_eq_gameE]
  refine pr_split _ _ _ (fun st out hb h => ?_) 𝒜
  by_cases hn : noReuse st.slots out
  · exact .inl hn
  · refine .inr ?_
    unfold noReuse at hn; push Not at hn
    obtain ⟨k, e, he, b, hbe, hm, hs⟩ := hn
    refine ⟨k, Finset.mem_range.2 (hb k (by rw [Option.mem_def] at he; simp [he])), e, he, ?_, b, hbe, hm, hs⟩
    by_contra ha
    exact h k e he (by simpa using ha) b hbe hm
end Freshet.Core.Games
