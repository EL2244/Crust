import Moulin.Game
import Oracle.GenBaseA
namespace Threshold.Moulin
/-- A session with no good party needs a quorum whose honest parties each have two processes on equal coins. -/
theorem hits {σ : Type} (W : Num → Com) (w : World σ) (hW : ∀ d, (W d).Fit) (hc : ∀ P ∈ w.procs, P.said <+: P.calls)
    (h : w.NoGood W) :
    ∃ d L, Quorum W d L ∧ ∀ i ∈ L, Honest W (d, i) → ∃ P ∈ w.procs, ∃ P' ∈ w.procs,
      P.who = (d, i) ∧ P'.who = (d, i) ∧ P.task.coins = P'.task.coins ∧ P.calls ≠ P'.calls := by
  obtain ⟨⟨b, d, d', inp⟩, ns, hq, -, hs⟩ := h
  have key : ∀ p ∈ bearers W (b, d, d', inp), Honest W p → ∃ P ∈ w.procs, ∃ P' ∈ w.procs,
      P.who = p ∧ P'.who = p ∧ P.task.coins = P'.task.coins ∧ P.calls ≠ P'.calls := fun p hp hh => by
    obtain ⟨P, hP, P', hP', a, a', c, n1, -⟩ := hs p hp hh
    exact ⟨P, hP, P', hP', a.1, a'.1, c, fun e => n1 (e ▸ hc P hP)⟩
  cases b with
  | true => exact ⟨d, signers inp, hq rfl, fun i hi hh => key _ (by simp only [bearers, if_true]; exact List.mem_map.2 ⟨i, hi, rfl⟩) hh⟩
  | false =>
    refine ⟨d', List.range (W d').N, ⟨by simpa using (hW d').2.2.1, List.nodup_range, fun i hi => List.mem_range.1 hi⟩, fun i hi hh => key _ ?_ hh⟩
    have m : (d', i) ∈ parties W d' := List.mem_map.2 ⟨i, hi, rfl⟩
    simp only [bearers, places, Bool.false_eq_true, if_false]
    split
    · next e => cases e; exact m
    · exact List.mem_append_right _ m
/-- Each command keeps this premise. -/
theorem said_kept {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) (hp : ∀ P ∈ w.procs, P.said <+: P.calls) (c : Cmd Q) :
    LazyTools.Rets (fun r => ∀ P ∈ r.2.procs, P.said <+: P.calls) (step m W w c) := by
  cases c with
  | xof p => exact fun _ => hp
  | make p => simp only [step]; split; exact fun ys _ => LazyTools.rets_map _ fun _ => hp; exact hp
  | claim p ek => simp only [step, LazyTools.Rets]; split <;> exact hp
  | copy h kg =>
    exact fun P m => (List.mem_append.1 m).elim (hp P) fun m => hp P (List.mem_of_getElem? (Option.mem_toList.1 (List.mem_filter.1 m).1))
  | start p e other a b inp coins =>
    simp only [step]
    split
    · split
      · exact LazyTools.rets_map _ fun _ P m => (List.mem_append.1 m).elim (hp P) fun m => List.mem_singleton.1 m ▸ List.prefix_refl _
      · exact hp
    · exact hp
  | call h e inp msg =>
    simp only [step]
    split
    · next P a =>
      split
      · refine LazyTools.rets_map _ fun _ P' m => (List.mem_or_eq_of_mem_set m).elim (hp P') fun z => ?_
        subst z
        dsimp only
        split
        · exact List.prefix_refl _
        · exact (hp P (List.mem_of_getElem? a)).trans (List.prefix_append ..)
      · exact hp
    · exact hp
end Threshold.Moulin
