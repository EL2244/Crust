import MoulinMajority.Witness.Controls.RunShowWalkSwap
open Moulin
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

abbrev swapOut {α : Type} (n : ℕ) (p : List (SessionId G3 × (Party G3 → OutputShares))) (y : (α × World G3) × (U1 G3).σ) :
    (α × World G3) × (U1 G3).σ := ((y.1.1, swapPassed n p y.1.2), y.2)

theorem swapPassed_of (n : ℕ) (p : List (SessionId G3 × (Party G3 → OutputShares))) (w : World G3) (h : w.committed.length = n) :
    swapPassed n p w = { w with committed := p } := by
  simp [swapPassed, ← h]

theorem answer_swap_look (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3)
    (p : List (SessionId G3 × (Party G3 → OutputShares))) (v : Fp) (b : Bool) :
    (answerC mem lock Task.plan (redrawnMode T δ) .look { w with committed := p }) ((some v, b) : (U1 G3).σ) =
      ((answerC mem lock Task.plan (redrawnMode T δ) .look w) ((some v, b) : (U1 G3).σ)).map (swapOut w.committed.length p) := by
  simp only [answerC]
  show PMF.pure _ = PMF.map _ (PMF.pure _)
  rw [PMF.pure_map]
  congr 1
  show _ = ((_, swapPassed _ p _), _)
  rw [swapPassed_of _ _ _ rfl]

theorem answer_swap_after (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3)
    (p : List (SessionId G3 × (Party G3 → OutputShares))) (x : OnlineMove G3) (v : Fp) (b : Bool) :
    (answerC mem lock Task.plan (redrawnMode T δ) (.online x) { w with committed := p }) ((some v, b) : (U1 G3).σ) =
      ((answerC mem lock Task.plan (redrawnMode T δ) (.online x) w) ((some v, b) : (U1 G3).σ)).map
        (swapOut w.committed.length p) := by
  simp only [answerC, Functor.map, StateT.map, bind]
  rw [PMF.map_bind]
  congr 1
  funext y
  show PMF.pure _ = PMF.map _ (PMF.pure _)
  rw [PMF.pure_map]
  congr 1
  show _ = ((_, swapPassed _ p _), _)
  rw [swapPassed_of _ _ _ rfl]

theorem answer_swap_stop (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (w : World G3)
    (p : List (SessionId G3 × (Party G3 → OutputShares))) (c : ℕ) (v : Fp) (b : Bool) :
    (answerC mem lock Task.plan (redrawnMode T δ) (.abort c) { w with committed := p }) ((some v, b) : (U1 G3).σ) =
      ((answerC mem lock Task.plan (redrawnMode T δ) (.abort c) w) ((some v, b) : (U1 G3).σ)).map
        (swapOut w.committed.length p) := by
  simp only [answerC]
  cases w.runs[c]? with
  | none =>
    show PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
    congr 1
    show _ = ((_, swapPassed _ p _), _)
    rw [swapPassed_of _ _ _ rfl]
  | some a =>
    show PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
    congr 1
    show _ = ((_, swapPassed _ p _), _)
    rw [swapPassed_of w.committed.length p { w with runs := w.runs.set c { a with wait := none } } rfl]
    rfl
end MoulinMajority.Ablation.Game
