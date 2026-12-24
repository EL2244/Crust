import LowerBounds.Cheaters.Statement.Links
/-! # Proofs on silence over links -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common Finset
open scoped ENNReal

variable {ι St Msg Out : Type}

/-- The run in which all follow `P` and the messages on the links of `K` are lost. -/
def deadStates (P : ι → Code ι St Msg Out) (K : ι → ι → Prop) (s₀ : ι → St) : ℕ → ι → St
  | 0 => s₀
  | t + 1 => fun i => (P i).recv (deadStates P K s₀ t i) fun j =>
      if K j i then none else (P j).send (deadStates P K s₀ t j) i

theorem states_cut (P : ι → Code ι St Msg Out) (K : ι → ι → Prop) (C : ι → Prop) (hC : Covers C K) (s₀ : ι → St) :
    ∀ t, states (cut P K C) s₀ t = deadStates P K s₀ t
  | 0 => rfl
  | t + 1 => by
    funext i
    have ih := states_cut P K C hC s₀ t
    simp only [states, deadStates, ih]
    have hm : (fun j => (cut P K C j).send (deadStates P K s₀ t j) i) =
        fun j => if C i ∧ K j i then (cut P K C j).send (deadStates P K s₀ t j) i else
          (if K j i then none else (P j).send (deadStates P K s₀ t j) i) := by
      funext j
      by_cases hk : K j i
      · rcases hC j i hk with hj | hi
        · simp [cut, Code.omit, hj, hk]
        · simp [cut, Code.omit, hk, hi]
      · by_cases hj : C j <;> simp [cut, Code.omit, hj, hk]
    by_cases hi : C i
    · simp only [cut, hi, if_true, Code.omit]
      congr 1; funext j
      by_cases hk : K j i
      · simp [hk]
      · have := congrFun hm j; simp only [hi, hk, and_false, if_false] at this
        simp only [hk, if_false]; exact this
    · simp only [cut, hi, if_false]
      congr 1; funext j
      have := congrFun hm j; simp only [hi, false_and, if_false] at this
      simpa [cut, hi] using this

theorem cutSame_holds : CutSame := by
  intro ι St Msg Out P K C C' hC hC' s₀ t
  have h1 := states_cut P K C hC s₀ t
  have h2 := states_cut P K C' hC' s₀ t
  refine ⟨h1.trans h2.symm, ?_⟩
  funext i
  simp only [handed, h1, h2]
  by_cases hi : C i <;> by_cases hi' : C' i <;> simp [cut, Code.omit, hi, hi']

/-- A judge names a given honest party with no more than its framing chance. -/
theorem names_le_frames (J : (ι → Out) → PMF (Option ι)) (init : PMF (ι → St)) (n : ℕ)
    (w : ι → Code ι St Msg Out) (C : ι → Prop) (i : ι) (hi : ¬ C i) : names J init n w i ≤ frames J init n w C := by
  unfold names frames
  refine mean_mono _ fun s₀ _ => ?_
  unfold mean
  calc J (handed w s₀ n) (some i) = J (handed w s₀ n) (some i) * ind (∃ k, some i = some k ∧ ¬ C k) := by
        rw [ind_pos ⟨i, rfl, hi⟩, mul_one]
    _ ≤ ∑' v, J (handed w s₀ n) v * ind (∃ k, v = some k ∧ ¬ C k) :=
        ENNReal.le_tsum (f := fun v => J (handed w s₀ n) v * ind (∃ k, v = some k ∧ ¬ C k)) (some i)

theorem silenceOnALink_holds : SilenceOnALink := by
  intro ι St Msg Out P init n c i hci asked Answer h0 hrecv hsend K
  refine ⟨by simp [cut, hci], ?_, ?_⟩
  · intro s₀ hs₀ t j a ha
    have hnot : ∀ t, ¬ asked (states (cut P K (· = i)) s₀ t i) := by
      intro t
      induction t with
      | zero => exact h0 s₀ hs₀
      | succ t ih =>
        simp only [states, cut, Code.omit]
        exact hrecv _ _ ih (by simp [K])
    simp only [sent, cut, Code.omit, K] at ha
    have hic : ¬ (i = c) := fun h => hci h.symm
    simp only [hic, false_and, if_false] at ha
    exact hsend _ _ _ (by simpa [cut] using hnot t) ha
  · intro J
    have hK : Covers (· = i) K := fun a b h => Or.inr h.2
    have hK' : Covers (· = c) K := fun a b h => Or.inl h.1
    have heq : ∀ s₀, handed (cut P K (· = i)) s₀ n = handed (cut P K (· = c)) s₀ n :=
      fun s₀ => (cutSame_holds ι St Msg Out P K _ _ hK hK' s₀ n).2
    simp only [names, heq]

theorem witnessesNeeded_holds : WitnessesNeeded := by
  intro ι St Msg Out P init n c d C₁ C₂ hd hc _ hcov K
  refine ⟨by simp [cut, hc], ?_, ?_⟩
  · intro s₀ t j hj
    simp [sent, cut, hd, Code.omit, K, hj]
  · intro J
    have hK : Covers C₁ K := fun a b h => by
      by_cases ha : C₁ a
      · exact Or.inl ha
      · exact Or.inr (by simpa [K, ha] using h)
    have hK' : Covers C₂ K := fun a b h => by
      by_cases ha : C₁ a
      · exact Or.inr (hcov b (by simpa [K, ha] using h))
      · exact Or.inl (hcov a ha)
    have heq : ∀ s₀, handed (cut P K C₁) s₀ n = handed (cut P K C₂) s₀ n :=
      fun s₀ => (cutSame_holds ι St Msg Out P K _ _ hK hK' s₀ n).2
    simp only [names, frames, heq, and_self]

end LowerBounds.Cheaters
