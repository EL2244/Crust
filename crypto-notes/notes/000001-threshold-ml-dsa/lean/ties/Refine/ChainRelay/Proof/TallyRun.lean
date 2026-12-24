import Refine.ChainRelay.Proof.TallyServe
/-! Each run keeps the counts. -/
namespace Refine.ChainRelay.Spec.Tally
variable {C : Conf}

/-- The events that bring from p a well-formed message of the kind f. -/
def brought (C : Conf) (f : Message → Bool) (E : List Event) (p : ℕ) : ℕ := E.countP fun e => (e.brings C p).any f

theorem good_start : Good C [] (fun _ => 0) (fun _ => 0) [] [] (start C) := by
  have : ∀ p, (start C).peer p = {} := fun p => by
    simp only [start, State.peer, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  refine ⟨by simp [start, spare], by simp [start, Tally.asks, pot], by simp [start, Tally.replies], by simp [start, cards],
    by simp [start], by simp [start], by simp [start], by simp [start], by simp, by simp, fun share len _ _ => ⟨fun p => ?_, by simp [start]⟩⟩
  rw [this]; simp [paid]

theorem good_run (f : C.Fits) (E : List Event) (h : ∀ e ∈ E, e.Small) :
    Good C E (brought C (·.isAnnounce) E) (brought C (·.isAsk) E) (run C E).2 (bills C E) (run C E).1 := by
  induction E using List.reverseRecOn with
  | nil => exact good_start
  | append_singleton E e ih =>
    have hE : ∀ x ∈ E, x.Small := fun x hx => h x (List.mem_append_left _ hx)
    have inv := inv_run f hE
    have more : ∀ g p, brought C g (E ++ [e]) p = brought C g E p + if (e.brings C p).any g then 1 else 0 := fun g p => by
      simp only [brought, List.countP_append, List.countP_singleton]
    have g₀ := (ih hE).mono (List.subset_append_left E [e]) (fun _ => le_rfl) fun _ => le_rfl
    have g := g₀.mono (fun _ h => h) (fun p => (Nat.le_add_right ..).trans (more _ p).ge)
      fun p => (Nat.le_add_right ..).trans (more _ p).ge
    have he : e ∈ E ++ [e] := by simp
    rw [run_snoc, bills_snoc]
    refine Good.take (s := step C (run C E).1 e) ?_
    generalize (run C E).1 = s at *
    cases e with
    | tick now => exact (g.quiet (quiet_search s)).serve _ (inv.1.search f)
    | broadcast now m => rw [billsOf, List.append_nil]; exacts [g.broadcast he, nofun]
    | vote now p m => rw [billsOf, List.append_nil]; exacts [g.quiet (quiet_vote s p m), nofun]
    | receive now p m => rw [billsOf, List.append_nil]; exacts [g₀.receive inv.2.kept.2.2 he (fun q => (more _ q).ge) fun q => (more _ q).ge, nofun]
    | block now p b => rw [billsOf, List.append_nil]; exacts [g.quiet (quiet_block s p b), nofun]
    | unplayed now p m => rw [billsOf, List.append_nil]; exacts [g.quiet (quiet_unplayed s p m), nofun]
    | counts => rw [billsOf, List.append_nil]; exacts [g.quiet (.count s fun _ => {}), nofun]

end Refine.ChainRelay.Spec.Tally
