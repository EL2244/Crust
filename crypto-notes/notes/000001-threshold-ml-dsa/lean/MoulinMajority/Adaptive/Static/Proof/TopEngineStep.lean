-- Counterpart under static corruption: `MoulinMajority.Proof.TopEngineStep`.
import MoulinMajority.Adaptive.Static.Proof.TopEngine
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {m : Type → Type} [Monad m] [LawfulMonad m]

theorem settle_good (μ : Mode G Id) {w : World G} {c : ℕ} {a : PrepRun G} {p : PreCommit G (PrepResult G)} (hc : c < w.runs.length)
    (hs : ∀ κ, p = .done κ → (World.settle w μ c a p).2.Sane Task.plan) : PassOk w c a p := by
  intro κ hκ
  have h := hs κ hκ
  subst hκ
  obtain ⟨X, hX⟩ := pass_in_id μ { w with runs := w.runs.set c { a with result := κ } } { a with result := κ } κ
  simp only [World.settle] at h
  rw [hX] at h
  exact good_of (c := c) h (by simp [hc]) rfl

abbrev KeepsSane (G : Setup) : Prop := ∀ (x : Move G) w y, w.Sane Task.plan → Moves Task.plan w x y → y.2.Sane Task.plan

theorem id_bind {α β : Type} (x : α) (f : α → Id β) : (x >>= f : Id β) = f x := rfl

theorem id_map {α β : Type} (f : α → β) (x : α) : (f <$> x : Id β) = f x := rfl

theorem lt_of_some {β : Type} {l : List β} {c : ℕ} {a : β} (h : l[c]? = some a) : c < l.length :=
  (List.getElem?_eq_some_iff.1 h).1

theorem leaf (keeps : KeepsSane G) (μ : Mode G m) (f : World G → PrepRun G → PrepResult G → m (Party G → OutputShares))
    (hf : ∀ w a κ, PassGood w a κ → f w a κ = μ.firstCommit w a κ) {w : World G} (hw : w.Sane Task.plan) {c : ℕ} {r : Broadcast G}
    {p : Private G} {k : PreCommit G (PrepResult G)} (w1 : World G) (hl : c < w1.runs.length) (b : PrepRun G) (T : Table G)
    (v : ℕ → Pair) (hrun : answer Task.plan (passIdMode T v true) (.reply c r p) w = w1.settle (passIdMode T v true) c b k) :
    w1.settle { μ with firstCommit := f } c b k = w1.settle μ c b k := by
  refine settle_eq μ f hf (settle_good (passIdMode T v true) hl fun κ _ => ?_)
  have h2 := keeps (.reply c r p) w _ hw ⟨passIdMode T v true, rfl⟩
  rw [hrun] at h2
  exact h2

theorem answer_eq (keeps : KeepsSane G) (μ : Mode G m) (f : World G → PrepRun G → PrepResult G → m (Party G → OutputShares))
    (hf : ∀ w a κ, PassGood w a κ → f w a κ = μ.firstCommit w a κ) {w : World G} (hw : w.Sane Task.plan) (x : Move G) :
    answer Task.plan { μ with firstCommit := f } x w = answer Task.plan μ x w := by
  cases x with
  | start j t =>
    simp only [answer]
    refine congrArg (bind (μ.takes t j)) (funext fun b => ?_)
    split_ifs with hc
    · refine settle_eq μ f hf (settle_good (passIdMode 0 0 b) (by simp) fun κ _ => ?_)
      have h2 := keeps (.start j t) w _ hw ⟨passIdMode 0 0 b, rfl⟩
      simp only [answer] at h2
      convert h2 using 2
      exact (if_pos hc).symm
    · rfl
  | reply c r p =>
    simp only [answer]
    split
    · rename_i a ha
      have hc := lt_of_some ha
      split
      · rename_i y hy
        split
        · rename_i k hk
          split
          · rename_i I hI
            by_cases hl : (List.lookup I w.tables).isSome = true
            · simp only [if_pos hl, pure_bind]
              by_cases hd : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0
              · simp only [if_pos hd]
                refine congrArg (bind _) (funext fun v => ?_)
                exact leaf (r := r) (p := p) keeps μ f hf hw w hc _ 0 v (by
                  simp only [answer, ha, hy, hk, hI, if_pos hl, if_pos hd, pure_bind, passIdMode, id_bind, id_map] <;> rfl)
              · simp only [if_neg hd, pure_bind]
                exact leaf (r := r) (p := p) keeps μ f hf hw w hc _ 0 0 (by
                  simp only [answer, ha, hy, hk, hI, if_pos hl, if_neg hd, pure_bind, passIdMode, id_bind, id_map] <;> rfl)
            · simp only [if_neg hl, bind_map_left]
              refine congrArg (bind _) (funext fun T => ?_)
              by_cases hd : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0
              · simp only [if_pos hd]
                refine congrArg (bind _) (funext fun v => ?_)
                exact leaf (r := r) (p := p) keeps μ f hf hw { w with tables := (I, T) :: w.tables } hc _ T v (by
                  simp only [answer, ha, hy, hk, hI, if_neg hl, if_pos hd, bind_map_left, pure_bind, passIdMode, id_bind, id_map] <;> rfl)
              · simp only [if_neg hd, pure_bind]
                exact leaf (r := r) (p := p) keeps μ f hf hw { w with tables := (I, T) :: w.tables } hc _ T 0 (by
                  simp only [answer, ha, hy, hk, hI, if_neg hl, if_neg hd, bind_map_left, pure_bind, passIdMode, id_bind, id_map] <;> rfl)
          · rename_i hI
            simp only [pure_bind]
            by_cases hd : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0
            · simp only [if_pos hd]
              refine congrArg (bind _) (funext fun v => ?_)
              exact leaf (r := r) (p := p) keeps μ f hf hw w hc _ 0 v (by
                simp only [answer, ha, hy, hk, hI, if_pos hd, pure_bind, passIdMode, id_bind, id_map] <;> rfl)
            · simp only [if_neg hd, pure_bind]
              exact leaf (r := r) (p := p) keeps μ f hf hw w hc _ 0 0 (by
                simp only [answer, ha, hy, hk, hI, if_neg hd, pure_bind, passIdMode, id_bind, id_map] <;> rfl)
        · rfl
      · rfl
    · rfl
  | _ => rfl
end MoulinMajority.Adaptive
