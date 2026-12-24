import MoulinHelped.Witness.Specs.CtlSpec
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Ablation
open Classical Finset
variable {G : Setup}

theorem easy_opening_next (a : OnlineRun G) (r : Broadcast G) (b) :
    opening ({ a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, log := b :: a.log } : OnlineRun G) = opening a := by
  simp [opening]
theorem easy_moves (a : OnlineRun G) (r : Broadcast G) (b) :
    ({ a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, log := b :: a.log } : OnlineRun G).transcript ≠ a.transcript := by
  intro h
  have := congrArg (fun d : Transcript G => d.past.length) h
  simp at this
theorem onePad : OnePad := by
  refine ⟨fun G a f x s => rfl, fun G a f x s v hv hf => ?_, fun G a r b => ⟨easy_opening_next a r b, easy_moves a r b⟩⟩
  simp only [paddedF, Bool.false_eq_true, if_false, if_pos hf, hv, Option.elim_some]
  rfl

theorem easy_t34_all (live : List ℕ) (n idx : ℕ) (y : Vals) :
    t34 .all live n idx y = fun v => ∀ k, k < 8 * n * live.length ∧ k % n = idx → (y k).2 + (v k).2 = 0 := by
  funext v; apply propext
  exact ⟨fun h k hk => h k hk trivial, fun h k hk _ => h k hk⟩
theorem easy_head_ne_last {live : List ℕ} (hl : 2 ≤ live.length) (hn : live.Nodup) : live.getLast? ≠ some (live.getD 0 0) := by
  intro h
  have h0 : 0 < live.length := by omega
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem _ _ h0, List.getElem?_eq_getElem (by omega)] at h
  have := (hn.getElem_inj_iff).1 (Option.some.inj h)
  omega
theorem noT34 : NoT34 := by
  refine ⟨fun G t i p ts m => ?_, fun w hw live n idx hl hn hi => ?_⟩
  · simp only [shortF, fastSigning, easy_t34_all]
  · refine ⟨0, ofQ fun k => if k = idx then 1 else 0, fun k hk ht => ?_, fun h => ?_⟩
    · have hk0 : k ≠ idx := by
        intro hki
        rw [hki] at ht
        have hq : idx / (8 * n) = 0 := Nat.div_eq_of_lt (by omega)
        cases w with
        | all => exact hw rfl
        | none => exact ht
        | last => rw [hq] at ht; exact easy_head_ne_last hl hn ht
      simp [ofQ, hk0]
    · have := h idx ⟨by nlinarith, Nat.mod_eq_of_lt hi⟩ trivial
      simp [ofQ] at this

theorem sharedGuards : SharedGuards := by
  refine ⟨fun G t τ o => by simp [guardOfF], fun G t c c' gv gv' τ τ' o => ?_⟩
  simp only [sent, guardOfF, if_true]
  abel
end MoulinHelped.Fast.Ablation
