import Graupel.Adaptive.Keygen.Witness.RelayState
/-! # The coordinator under falls: one round, and the store -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_pure)
open Graupel.Keygen.Whole (Held View Reply Message Point honest)
open Graupel.Keygen.Whole.Relay (sure_each mem_honest)
open Graupel.Release (Entry)
open Plan
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {tests : Tests} {M : Model (scheme F T N)}
  {d : Keygen.Whole.Drawn} {u : Party → Held} {g : (z : Ask) → z.Ans} {p : Plan} {ω : Party → D.Ω} {c : Config (scheme F T N)}
  {l : List Entry} {bound κ : ℕ} {y : Board D E} {own : Board D E → Finset Party} {r : Board D E → Party → Reply}
variable (T N D M p ω bound) in
/-- The committee, the coins, and a limit that serves all falls of the schedule. -/
structure Fits : Prop where
  (room : T ≤ N) (coins : D.read ∘ ω = p.ρ.f) (few : #(p.down N 32) ≤ bound)
  can : ∀ (w : Log (scheme F T N)) j, #{i | w.Corrupt i} + 1 ≤ bound → M.corruptible w j
theorem down_mono {a b : ℕ} (h : a ≤ b) : p.down N a ⊆ p.down N b := fun j m => by rw [mem_down] at m ⊢; omega
theorem fallen_congr {c' : Config (scheme F T N)} (h : c'.log.events = c.log.events) : fallen T N F c' = fallen T N F c := by
  ext j; rw [mem_fallen, mem_fallen, Log.Corrupt, Log.Corrupt, h]
/-- The falls of a round after the engine's end. -/
theorem sure_due (fit : Fits T N D M p ω bound) (low : 21 ≤ κ) (high : κ ≤ 31) {s : Run} (held : s.held = p.H)
    (hc : fallen T N F c = p.down N κ) (knows : p.Knows T (p.down N κ) s.given y) :
    Sure g ((fall T N D F p.when (κ + 1) y).serve (answers T N D F tests M d u) (true, ω, s, c, l)) fun z => ∃ c', z.2 = (true, ω, s, c', l) ∧
      Fell (due N (κ + 1) p.when) c c' ∧ fallen T N F c' = p.down N (κ + 1) ∧ p.Knows T (p.down N (κ + 1)) s.given z.1 ∧
      z.1 = { y with seen := fun j => shownBy T N F ω s c (κ + 1) p.when j <|> y.seen j } := by
  refine (sure_fall fit.can y (fun j e m => ?_) ?_).mono ?_
  · rw [hc, mem_down] at m; omega
  · rw [hc, down_succ (by omega)]; exact (card_le_card (down_mono (by omega))).trans fit.few
  rintro _ ⟨c', e, f, e'⟩
  refine ⟨c', e, f, by rw [f.fallen, hc, down_succ (by omega)], ?_, e'⟩
  rw [e', ← down_succ (by omega)]
  exact knows.fall fit.coins fun j _ => congrFun held j
theorem sure_view {P} {v v' ι x} (h : Keygen.Whole.Relay.Moves (still g) v ι x v') (s : Bool × Stand T N D F) (k : View → Board D E)
    (hP : P (k v', s)) : Sure g ((asks T N D F ((v.take ι x).getD (pure v)) >>= fun z => pure (k z)).serve (answers T N D F tests M d u) s) P := by
  obtain ⟨q, e, hq⟩ := h
  rw [e]
  exact sure_serve_bind.2 ((sure_asks hq s).mono fun z e => by rw [e.1, e.2]; exact hP)
/-- A round up to the reply to round 30. -/
theorem sure_turn (fit : Fits T N D M p ω bound) (low : 21 ≤ κ) (high : κ ≤ 29) (hc : fallen T N F c = p.down N κ)
    (view : y.view = p.view T N (κ + 1)) (knows : p.Knows T (p.down N κ) (p.run T N false (p.level N (κ + 1))).given y)
    (good : ∀ y' : Board D E, y'.view = y.view → y'.said = y.said →
      p.Knows T (p.down N (κ + 1)) (p.run T N false (p.level N (κ + 1))).given y' →
      (∀ j, Keygen.Whole.Relay.Moves (still g) (p.view T N (κ + 1)) (κ + 1) (r y' j) (p.view T N (κ + 1 + 1))) ∧
      ∀ j ∈ honest N (p.down N (κ + 1)), p.Notes T N (κ + 1) j (r y' j) (own y') ∧ tests (p.down N (κ + 1))
        (p.run T N false (p.mid N (κ + 1) j)) j (own y') (p.view T N (κ + 1)) (p.view T N (κ + 1 + 1)) (κ + 1)) :
    Sure g ((turn T N D F p.when own (κ + 1) y r).serve (answers T N D F tests M d u) (true, ω, p.run T N false (p.level N (κ + 1)), c, l))
      fun z => ∃ c', z.2 = (true, ω, p.run T N false (p.level N (κ + 1 + 1)), c', l) ∧ Fell (due N (κ + 1) p.when) c c' ∧
        fallen T N F c' = p.down N (κ + 1) ∧ z.1.view = p.view T N (κ + 1 + 1) ∧ (∀ j, p.Said T N (κ + 1 + 1) j (z.1.said j)) ∧
        p.Knows T (p.down N (κ + 1)) (p.run T N false (p.level N (κ + 1))).given z.1 := by
  refine sure_serve_bind.2 ((sure_due fit low (by omega) rfl hc knows).mono ?_)
  rintro ⟨y', _⟩ ⟨c', rfl, f, hc', knows', e⟩
  dsimp only at knows' e ⊢
  have view' : y'.view = y.view := by rw [e]
  obtain ⟨moves, all⟩ := good y' view' (by rw [e]) knows'
  have lo : 22 ≤ κ + 1 := by omega
  have up : κ + 1 ≤ 30 := by omega
  generalize κ + 1 = ι at *
  refine sure_serve_bind.2 ((sure_each (I := fun k s => s = (true, ω, p.run T N false (p.mid N ι k), c', l))
    (P := fun i (m : Option Message) _ => if i ∈ honest N (p.down N ι) then ∃ m', m = some m' ∧ p.Said T N (ι + 1) i m' else m = none) ?_
    (by rw [mid_zero])).mono ?_)
  · rintro i _ rfl
    refine sure_ask ?_
    by_cases hi : i ∈ honest N (p.down N ι)
    swap
    · refine sure_other (hc' ▸ hi) ⟨?_, (if_neg hi).mpr rfl, fun _ _ _ => id⟩
      rw [mid_next, level_still (by omega) (by omega) hi, ← mid_self, update_eq_self]
    have now := level_up (by omega) (by omega) hi
    have here : p.mid N ι i i = ι := mid_self.trans now.1
    refine sure_step (hc' ▸ hi) here (run_view here (by omega) (by omega)) (moves i) (hc' ▸ (all i hi).2) (fun _ => ?_) (by omega)
    rw [hc']
    refine ⟨by dsimp only; rw [stepped (all i hi).1 here (by omega) (by omega), mid_next, now.2], (if_pos hi).mpr ⟨_, rfl, ?_⟩, fun _ _ _ => id⟩
    rw [(all i hi).1 _ rfl fun a => if_neg (by omega)]
    refine said_send (mem_honest.1 hi).1 rfl rfl (fun a => ?_) fun a lt _ => ?_
    · obtain rfl : ι = 28 := by omega
      refine points_eq (b := false) (fun j lt => ?_) (by omega)
      unfold mid
      split_ifs <;> exact level_dealt (by omega) (lt.trans_le fit.room)
    · obtain rfl : ι = 23 := by omega
      exact ⟨rfl, (update_self ..).trans (dealt_eq lt)⟩
  rintro ⟨m, _⟩ ⟨rfl, said⟩
  dsimp only at said ⊢
  rw [view', view]
  refine sure_view (moves 0) _ _ ⟨c', by rw [mid_all], f, hc', rfl, fun j => ?_, knows'.some, knows'.facts⟩
  dsimp only
  rcases a : y'.seen j with _ | x
  · have out : j ∉ p.down N ι := fun m => by simpa [a] using (knows'.some j).2 m
    by_cases lt : j.val < N
    · obtain ⟨m', e, s⟩ := (if_pos (mem_honest.2 ⟨lt, out⟩)).mp (said j)
      rw [e]; exact s
    · rw [(if_neg fun h => lt (mem_honest.1 h).1).mp (said j)]
      exact said_none fit.room lt
  · have m : j ∈ p.down N ι := (knows'.some j).1 (by rw [a]; rfl)
    obtain ⟨a₁, a₂, -⟩ := knows'.facts j x a
    refine said_send (mem_down.1 m).1 a₁ a₂ (fun h => ?_) fun h _ out => ?_
    · obtain rfl : ι = 28 := by omega
      refine (congrArg (· + _) (sum_eq_zero fun _ _ => rfl)).trans ((zero_add _).trans (knows'.gathered (fun i lt out => ?_) a))
      rw [(level_up (by omega) (by omega) (mem_honest.2 ⟨lt.trans_le fit.room, out⟩)).1]; omega
    · obtain rfl : ι = 23 := by omega
      exact (out m).elim
attribute [local irreducible] Plan.view Plan.dealt Plan.added Plan.point
theorem run_last {b n} {i : Party} (h : n i = 31) :
    p.run T N b (update n i 32) = { p.run T N b n with round := update (p.run T N b n).round i 32 } := by
  unfold run
  dsimp only
  congr 1 <;> funext j <;> by_cases e : j = i
  all_goals first | rw [update_of_ne e] | (subst e; rw [update_self, h])
  exacts [rfl, funext fun m => if_congr (by omega) rfl rfl, rfl, rfl, rfl]
variable (T N p) in
/-- What party j stores. -/
def Plan.secrets (j : Party) : Secrets := (p.run T N true (p.level N 32)).secrets T N j (p.view T N 31)
theorem secrets_eq (room : T ≤ N) {n : Party → ℕ} {j : Party} (h : ∀ k, n k = p.level N 31 k ∨ n k = p.level N 32 k)
    (up : p.level N 31 j = 31 ∧ p.level N 32 j = 32) : (p.run T N true n).secrets T N j (p.view T N 31) = p.secrets T N j := by
  have all (n : Party → ℕ) (h : ∀ k, n k = p.level N 31 k ∨ n k = p.level N 32 k) : (p.run T N true n).points T j = p.point T N j :=
    points_eq (fun k lt => by rcases h k with e | e <;> rw [e] <;> exact level_dealt (by omega) (lt.trans_le room))
      (by rcases h j with e | e <;> omega)
  exact congrArg (fun x : Point => (⟨j, T, N, (p.view T N 31).table, 0, coefficientElement fun k => (p.view T N 31).opened (.ok k) + x.1 k,
    fun i => (p.run T N true n).keys (min j i, max j i)⟩ : Secrets)) ((all n h).trans (all _ fun _ => .inr rfl).symm)
theorem events_pub (t : Table) (s) : (⟨⟨t, c.log.events⟩, s, ()⟩ : Config (scheme F T N)).log.events = c.log.events := rfl
/-- The last round. -/
theorem sure_store (fit : Fits T N D M p ω bound) (some : (honest N (p.down N 31)).Nonempty) (hc : fallen T N F c = p.down N 30)
    (view : y.view = p.view T N 31) (knows : p.Knows T (p.down N 30) (p.run T N false (p.level N 31)).given y)
    (same : ∀ y j, r y j = .store 0 0) (good : ∀ b, ∀ j ∈ honest N (p.down N 31), ∀ O,
      tests (p.down N 31) (p.run T N b (p.mid N 31 j)) j O (p.view T N 31) (p.view T N 31) 31) :
    Sure g ((turn T N D F p.when own 31 y r).serve (answers T N D F tests M d u) (true, ω, p.run T N false (p.level N 31), c, l))
      fun z => ∃ c', z.2 = (true, ω, p.run T N true (p.level N 32), c', l) ∧ fallen T N F c' = p.down N 31 ∧ (Quiet c.log → Quiet c'.log) ∧
        c'.log.pub = (p.view T N 31).table ∧ (∀ j ∈ honest N (p.down N 31), c'.state j = holding (p.secrets T N j)) ∧
        z.1.view = p.view T N 31 ∧ p.Knows T (p.down N 31) (p.run T N false (p.level N 31)).given z.1 := by
  obtain rfl : r = fun _ _ => .store 0 0 := funext₂ same
  refine sure_serve_bind.2 ((sure_due (κ := 30) fit (by omega) (by omega) rfl hc knows).mono ?_)
  rintro ⟨y', _⟩ ⟨c', rfl, f, hc', knows', e⟩
  dsimp only at knows' e ⊢
  have view' : y'.view = p.view T N 31 := by rw [e]; exact view
  have moves : Keygen.Whole.Relay.Moves (still g) (p.view T N 31) 31 (.store 0 0) (p.view T N 31) := ⟨_, rfl, rfl⟩
  refine sure_serve_bind.2 ((sure_each (I := fun k s => ∃ b c₁, s = (true, ω, p.run T N b (p.mid N 31 k), c₁, l) ∧
      c₁.log.events = c'.log.events ∧ ∀ j ∈ honest N (p.down N 31), j.val < k →
        b = true ∧ c₁.log.pub = (p.view T N 31).table ∧ c₁.state j = holding (p.secrets T N j))
    (P := fun _ _ _ => True) ?_ ⟨false, c', by rw [mid_zero], rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩).mono ?_)
  · rintro i _ ⟨b, c₁, rfl, events, now⟩
    have hc₁ : fallen T N F c₁ = p.down N 31 := (fallen_congr events).trans hc'
    refine sure_ask ?_
    by_cases hi : i ∈ honest N (p.down N 31)
    swap
    · refine sure_other (hc₁ ▸ hi) ⟨⟨b, c₁, ?_, events, fun j m lt => now j m ?_⟩, trivial, fun _ _ _ => id⟩
      · rw [mid_next, level_still (by omega) (by omega) hi, ← mid_self, update_eq_self]
      · have : j.val ≠ i.val := fun e => hi (Fin.ext e ▸ m)
        omega
    have up := level_up (by omega) le_rfl hi
    have here : p.mid N 31 i i = 31 := mid_self.trans up.1
    refine sure_step (hc₁ ▸ hi) here (run_view here (by omega) le_rfl) moves (hc₁ ▸ good b i hi _) (fun h => absurd rfl h) fun _ => ?_
    have noted : (p.run T N b (p.mid N 31 i)).note T N (fallen T N F c₁) i (own y') (.store 0 0) = p.run T N true (p.mid N 31 i) := by
      rw [hc₁]; cases b <;> rfl
    dsimp only
    rw [noted]
    rw [secrets_eq fit.room (fun k => by unfold mid; split_ifs <;> simp) up]
    have last : ({ p.run T N true (p.mid N 31 i) with round := update (p.run T N true (p.mid N 31 i)).round i 32 } : Run) =
        p.run T N true (p.mid N 31 (i + 1)) := by rw [mid_next, up.2]; exact (run_last here).symm
    refine ⟨?_, trivial, fun _ _ _ => id⟩
    refine ⟨true, ⟨⟨(p.secrets T N i).table, c₁.log.events⟩, update c₁.state i (holding (p.secrets T N i)), ()⟩, ?_⟩
    refine ⟨by rw [← last], (events_pub _ _).trans events, fun j m lt => ⟨rfl, rfl, ?_⟩⟩
    by_cases e : j = i
    · subst e; exact update_self j _ c₁.state
    · have := Fin.val_ne_of_ne e
      exact (update_of_ne e _ c₁.state).trans (now j m (by omega)).2.2
  rintro ⟨m, _⟩ ⟨⟨b, c₁, rfl, events, now⟩, -⟩
  obtain ⟨j, hj⟩ := some
  obtain ⟨rfl, pub, -⟩ := now j hj j.2
  dsimp only
  rw [view']
  refine sure_view moves _ _ ⟨c₁, by rw [mid_all], ?_, fun q => ?_, pub, fun j m => (now j m j.2).2.2, rfl, knows'.some, knows'.facts⟩
  · exact (fallen_congr events).trans hc'
  · unfold Quiet; rw [events]; exact f.quiet q
end Graupel.Adaptive.Keygen.Control
