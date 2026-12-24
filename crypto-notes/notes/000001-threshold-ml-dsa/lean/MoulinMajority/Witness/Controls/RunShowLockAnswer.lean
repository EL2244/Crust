import MoulinMajority.Witness.Controls.RunShowLockSettle
import MoulinMajority.Witness.Controls.RunShowLockSkipW
import MoulinMajority.Witness.Controls.RunShowLockStep
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem hears_skip (w : World G3) (c : ℕ) (r : Broadcast G3) (p : Private G3) :
    (skipW w).hears c r p = (w.hears c r p).map (Sum.map id skipLock) := by
  rcases hc : w.runs[c]? with _ | a
  · simp [World.hears, skipW_get, hc]
  · have hap : (fun j => (skipRun a).transcript.past.length = 2 ∧ (skipW w).KeysDiffer (skipRun a) j) =
        (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) := funext fun j => propext (and_congr_right' (skipW_apart w a j))
    have hlen : (skipW w).runs.length = w.runs.length := List.length_map ..
    simp only [World.hears, skipW_get, hc, Option.map_some, bind, Option.bind, pure]
    rw [show (skipW w).tags = w.tags from rfl, hap, take_skip, hlen]
    rcases a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
    · rfl
    · simp only [Option.map_some, show (skipRun a).transcript = a.transcript from rfl,
        show (skipRun a).party = a.party from rfl]
      show some _ = some _
      congr 1
      split_ifs <;> rfl

theorem drawn_skip (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (d : Transcript G3) :
    (skipW w).drawn (copyMode T δ) d = skipW <$> w.drawn (copyMode T δ) d := by
  unfold World.drawn
  rcases d.sid with _ | I
  · simp only [map_pure]
  · by_cases hl : (w.tables.lookup I).isSome = true
    · have hl' : ((skipW w).tables.lookup I).isSome = true := hl
      simp only [if_pos hl, if_pos hl', map_pure]
    · have hl' : ¬ ((skipW w).tables.lookup I).isSome = true := hl
      simp only [if_neg hl, if_neg hl', copy_table, Functor.map_map]
      rfl

theorem answer_skip (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3) (c : ℕ)
    (r : Broadcast G3) (p : Private G3) (a : PrepRun G3) (hc : w.runs[c]? = some a)
    (hfl : ∀ f, w.hears c r p = some (.inr f) → FirstNoLock f) :
    answerC mem lock Task.plan (copyMode T δ) (.reply c r p) (skipW w) =
      (fun y => (y.1, skipW y.2)) <$> answerC mem lock Task.plan (copyMode T δ) (.reply c r p) w := by
  have hc' : (skipW w).runs[c]? = some (skipRun a) := by rw [skipW_get, hc]; rfl
  rw [answerC_reply, answerC_reply]
  rcases hh : w.hears c r p with _ | (x | f)
  · have hh' : (skipW w).hears c r p = none := by rw [hears_skip, hh]; rfl
    rw [answer_reply_none _ _ _ hh', answer_reply_none _ _ _ hh, map_pure]
  · have hh' : (skipW w).hears c r p = some (.inl x) := by rw [hears_skip, hh]; rfl
    rw [answer_reply_word _ _ _ hc' hh', answer_reply_word _ _ _ hc hh, map_pure]
    simp only [skipW, skipW_set, skipRun_none]
    rfl
  · have hh' : (skipW w).hears c r p = some (.inr (skipLock f)) := by rw [hears_skip, hh]; rfl
    have hf := hfl f hh
    rw [answer_reply _ _ _ hc' hh', answer_reply _ _ _ hc hh]
    have key : ∀ (X : Laws (U1 G3) (World G3)) (G : World G3 → Laws (U1 G3) (Response G3 × World G3)),
        (skipW <$> X) >>= G = X >>= fun w₁ => G (skipW w₁) := fun X G => by
      rw [map_eq_pure_bind, LawfulMonad.bind_assoc]; simp only [LawfulMonad.pure_bind]
    rw [show (⟨(skipRun a).transcript.task, r :: (skipRun a).transcript.past⟩ : Transcript G3) = ⟨a.transcript.task, r :: a.transcript.past⟩ from rfl, drawn_skip,
      key, _root_.map_bind]
    congr 1; funext w₁
    simp only [copy_dith]
    rw [_root_.map_bind]
    congr 1; funext v
    exact settle_skip (copyMode T δ) (copy_first T δ) w₁ c _ rfl _ hf
end MoulinMajority.Ablation.Game
