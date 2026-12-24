import RobustTables.Witness.Controls.Office

/-! # Control on progress: late parties are asked no more -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Rows
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p}

variable (X) in
/-- The rule that has all holders prepare a new batch at each step, with `size` audited attempts. -/
def everyone (size : ℕ) (B : Books p) : Turn p := .batch (fresh X { batches := B.batches }) size
theorem everyone_mem (h : Met p d X) (B : Books p) : let b := fresh X { batches := B.batches }; b ∉ B.batches.map (·.1) ∧ X.crew b = univ := by
  have := fresh_mem (B := { batches := B.batches }) h.laid (enough_active h.ok (C := ∅) (Nat.zero_le _) (by simp))
  exact ⟨this.1, this.2.trans (by simp [Books.active])⟩

/-- With the test kept, the rule is refused once a holder is named or late. -/
theorem everyone_rests (h : Met p d X) {r : Tests} (hr : r.active) {B : Books p} {j} (l : j ∉ B.active) (k Q size m) :
    sessionBy (X := X) r k Q (everyone X size) m B = pure B := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sessionBy, if_neg fun a => l (a.2.1 hr (by rw [(everyone_mem h B).2]; exact mem_univ j)), pure_bind]; exact ih

attribute [local irreducible] Holds in
/-- **Played with the test on preparers dropped.** Take a setting that meets `Met`, a key that passes its test, a silent cheater, and the rule that has all holders prepare each batch, for
`n ≥ 1` steps under a cap of `36 n`. Without the test each step ends with an event, so the events pass `f` from `f + 1` steps on. The true coordinator has one event. -/
theorem late_again (h : Met p d X) {C : Finset p.Party} (hC : C.Nonempty) (C' : Finset p.Party) {Q n : ℕ} (hn : 1 ≤ n) (hQ : 36 * n ≤ Q) (H : Bytes → Out)
    (ν : Shares → PMF Pair) {key : Key} (hk : KeyTest key.2) :
    (∀ r ∈ (endsBy { active := False } C (mute X) C' Q H ν key (everyone X 1) n).support, r.1.1.events = n) ∧
      ∀ r ∈ (ends C (mute X) C' Q H ν key (everyone X 1) n).support, r.1.1.events = 1 := by
  obtain ⟨j, hj⟩ := hC
  have net := network_mute hj (mute_quiet (X := X) j)
  have len (b) : (X.attempts b).length = 36 := by simp [h.laid.attempts]
  have all (B : Books p) : j ∈ X.crew (fresh X { batches := B.batches }) := by rw [(everyone_mem h B).2]; exact mem_univ j
  refine ⟨endsBy_holds (P := (·.events = n)) _ net (fun k => ?_) C' H ν hk, ?_⟩
  · have same : prepareBy (X := X) { active := False } = prepare := prepareBy_all
    have run (m t : ℕ) (B : Books p) (e : B.events = t) (c : B.tries + 36 * m ≤ Q) :
        Holds (Mute X j) (·.events = t + m) (sessionBy { active := False } k Q (everyone X 1) m B) := by
      induction m generalizing t B with
      | zero => exact Holds.pure e
      | succ m ih =>
        rw [sessionBy_batch _ rfl (everyone_mem h B).1 False.elim (by rw [len]; omega) (by rw [len]; omega), same]
        refine (Holds.map (P' := fun B' : Books p => B'.events = t + 1 ∧ B'.tries = B.tries + 36) ((prepare_ends (all B) _ _).mono ?_)).bind fun B' hB =>
          (ih (t + 1) B' hB.1 (by omega)).mono fun _ e => by omega
        rintro _ ⟨y, rfl, -, -⟩
        exact ⟨congrArg (· + 1) e, congrArg (B.tries + ·) (len _)⟩
    exact (run n 0 {} rfl (by simpa using hQ)).mono fun _ e => by omega
  · rw [← endsBy_all]
    refine endsBy_holds (P := (·.events = 1)) _ net (fun k => ?_) C' H ν hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [sessionBy_batch _ rfl List.not_mem_nil (fun _ => by simp [Books.active]) (by rw [len]; omega) (by rw [len]; show 0 + 36 ≤ Q; omega), prepareBy_all]
    refine (Holds.map (P' := fun B : Books p => B.events = 1 ∧ j ∉ B.active) ((prepare_ends (all {}) _ _).mono ?_)).bind fun B hB => by
      rw [everyone_rests h trivial hB.2]; exact Holds.pure hB.1
    rintro _ ⟨y, rfl, m, z⟩
    exact ⟨rfl, by simp [Books.active, Books.afterBatch, Books.suffer, m, z]⟩

end RobustTables.Witness.Controls
