import Sylvanite.Spec.Fault
import Sylvanite.Proof.Math.Nizk.Prob
/-! Proofs of `OneNumber` (the latch shows one number), `Replayed` and `Price`. -/
namespace Sylvanite.Fault
variable {Q R : Type} {fault : R}

private theorem step_closed (f g : Q → R) {s : Latch Q} (c : s.closed = true) (m) :
    step fault f s m = step fault g s m ∧ (step fault f s m).1.closed = true := by
  cases m with
  | start q => simp [step, c]
  | finish j => simp only [step]; split <;> simp [c]

private theorem play_congr {f g : ℕ → Q → R} (A) : ∀ n, (∀ i < n, f i = g i) → play fault f A n = play fault g A n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [play, play_congr A n fun i hi => h i (by omega), h n (by omega)]

/-- Either the run so far is the faultless one, or it has stopped and is the run cut at some move. -/
private theorem inv {h inner : ℕ → Q → R} (H : RightOrFault fault h inner) (A) : ∀ n,
    play fault inner A n = play fault h A n ∨ ∃ k < n, (play fault inner A n).1.closed = true ∧
      play fault inner A n = play fault (cut fault h k) A n
  | 0 => .inl rfl
  | n + 1 => by
    rcases inv H A n with e | ⟨k, hk, c, e⟩
    · by_cases same : step fault (inner n) (play fault h A n).1 (A (play fault h A n).2) =
          step fault (h n) (play fault h A n).1 (A (play fault h A n).2)
      · left; simp only [play, e, same]
      · have e' : play fault (cut fault h n) A n = play fault h A n :=
          play_congr A n fun i hi => funext fun q => if_pos hi
        refine .inr ⟨n, by omega, ?_⟩
        simp only [play, e, e']
        generalize (play fault h A n).1 = s at same ⊢
        generalize A (play fault h A n).2 = m at same ⊢
        cases m with
        | start q => exact absurd rfl same
        | finish j =>
          simp only [step] at same ⊢
          split
          · rename_i hq; simp [hq] at same
          · rename_i q hq
            rcases H n q with x | x
            · exact absurd (by simp only [hq]; rw [x]) same
            · simp [x, cut]
    · refine .inr ⟨k, by omega, (step_closed (inner n) (inner n) c _).2, ?_⟩
      simp only [play, ← e, (step_closed (inner n) (cut fault h k n) c _).1]

theorem oneNumber : OneNumber := fun fault h inner H A n => by
  rcases inv H A n with e | ⟨k, hk, -, e⟩
  · exact ⟨n, le_rfl, congrArg Prod.snd (e.trans (play_congr A n fun i hi => funext fun q => (if_pos hi).symm))⟩
  · exact ⟨k, hk.le, congrArg Prod.snd e⟩

private theorem step_state {f g : Q → R} {s : Latch Q} {m} (e : (step fault f s m).2 = (step fault g s m).2) :
    step fault f s m = step fault g s m := by
  cases m with
  | start q => rfl
  | finish j =>
    simp only [step] at e ⊢
    split
    · rfl
    · rename_i q hq
      simp only [hq] at e
      by_cases a : s.closed = true ∨ f q = fault <;> by_cases b : s.closed = true ∨ g q = fault <;>
        simp only [a, b, if_true, if_false, Option.some.injEq] at e ⊢
      · exact absurd (.inr e.symm) b
      · exact absurd (.inr e) a
      · rw [e]

private theorem play_of_view {f g : ℕ → Q → R} (A) : ∀ n, view fault f A n = view fault g A n →
    play fault f A n = play fault g A n
  | 0, _ => rfl
  | n + 1, e => by
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    have p := play_of_view A n e1
    simp only [play, p] at e2 ⊢
    rw [step_state (List.singleton_inj.1 e2)]

theorem replayed : Replayed := fun fault h h' A k e n hn => by
  refine congrArg Prod.snd ?_
  induction n, hn using Nat.le_induction with
  | base =>
    exact (play_congr A k fun i hi => funext fun q => if_pos hi).trans ((play_of_view A k e).trans
      (play_congr A k fun i hi => funext fun q => if_pos hi).symm)
  | succ n hn ih =>
    have : cut fault h k n = cut fault h' k n := funext fun q => by simp [cut, hn.not_gt]
    simp only [play, ih, this]

theorem price : Price := fun fault μ h inner A W n H => by
  refine le_trans (MeasureTheory.measure_mono fun ω w => ?_) (MeasureTheory.measure_biUnion_finset_le _ _)
  obtain ⟨k, hk, e⟩ := oneNumber fault _ _ (H ω) (A ω) n
  exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hk))) (show W ω _ from e ▸ w.out)

end Sylvanite.Fault
