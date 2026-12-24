import Graupel.Adaptive.Keygen.Witness.PadHost
/-! # The coordinator with pads: one round, and the store -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Padding
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_pure sure_all)
open Graupel.Keygen.Whole (Names View Reply Message Padded honest)
open Graupel.Keygen.Whole.Relay (sure_each sure_pos sure_neg mem_honest)
open Plan
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {d : Keygen.Whole.Drawn} {u : Party → Keygen.Whole.Held}
  {g : (z : Ask) → z.Ans} {U : Pads.Edge → Padded} {p : Plan} {ω : Party → D.Ω} {c : Config (scheme F T N)} {l : List Release.Entry}
  {κ ι : ℕ} {y : Board D E} {r : Board D E → (Party → Padded) → Party → Reply} {k : Pads.Cover} {n : Party → ℕ} {b : Bool} {i : Party}
variable (T N U p) in
/-- The pads of party j in round ι. -/
def pads (ι : ℕ) (j : Party) : Padded := side N (-1) (fun e => U (e, ι, p.view T N ι)) j
variable (T N U p) in
/-- The state of the plan, with the pads on the committed values. -/
def state (b : Bool) (n : Party → ℕ) : Run := { p.run T N b n with
  vow := fun j => if 30 ≤ n j then (p.view T N 30).check (p.H j) + (pads T N U p 30 j).2.2.2 else 0 }
variable (T N p) in
/-- The layer knows the fallen parties, and the round and view of each party. -/
structure Tracks (k : Pads.Cover) (n : Party → ℕ) (C : Finset Party) : Prop where
  (fallen : k.fallen = C) (moved : k.moved = 0) (adds : k.adds = 0)
  now : ∀ j, n j ≤ 31 → k.round j = n j ∧ k.view j = p.view T N (n j)
variable (T N p) in
/-- The messages are those of the plan, and a has what is added to the padded fields. -/
def Dressed (ι : ℕ) (y : Board D E) (a : Party → Padded) : Prop := ∃ m : Party → Message, ∀ j, p.Said T N ι j (m j) ∧
  ∃ x, y.said j = { m j with padded := (m j).padded + x } ∧ (ι ≠ 24 → ι ≠ 30 → ι ≠ 31 → x = a j)
theorem state_held : (state T N U p b n).held = p.H := by simp only [state, Plan.run]
theorem state_given : (state T N U p b n).given = (p.run T N b n).given := by simp only [state]
theorem state_round : (state T N U p b n).round = n := by simp only [state, Plan.run]
theorem state_view : (state T N U p b n).view i = (p.run T N b n).view i := by simp only [state, Run.view]
theorem sure_step' {s : Run} {β x O a v v' P} (hi : i ∈ honest N (fallen T N F c)) (hr : s.round i = ι) (hv : s.view i = v)
    (hx : Keygen.Whole.Relay.Moves (still g) v ι x v') (ht : own T N (fallen T N F c) s i O v v' ι)
    (sends : ι ≠ 31 → let y := (s.note T N (fallen T N F c) i O x).send T N (fallen T N F c) a i (ι + 1) v'; P (some y.1, β, ω, y.2, c, l))
    (stores : ι = 31 → let s' := s.note T N (fallen T N F c) i O x; let q := s'.secrets T N i v'
      P (none, β, ω, { s' with round := update s'.round i 32 }, ⟨{ c.log with pub := q.table }, update c.state i (holding q), ()⟩, l)) :
    Sure g (game T N D F d u (.inl (.reply i x O a)) (β, ω, s, c, l)) P := by
  obtain ⟨q, e, hp⟩ := hx
  refine sure_map.2 (sure_neg (not_not.2 hi) (sure_map.2 ?_))
  unfold step
  simp only [hr, hv, e, Option.elim_some]
  refine sure_map.2 ((sure_views hp).mono ?_)
  rintro _ rfl
  rw [if_neg (not_not.2 ht)]
  by_cases h : ι = 31
  · rw [if_pos h]; exact stores h
  · rw [if_neg h]; exact sends h
theorem note_vow (s : Run) (w C O x) : ({ s with vow := w } : Run).note T N C i O x = { s.note T N C i O x with vow := w } := by
  cases x <;> first | rfl | (simp only [Run.note]; split_ifs <;> rfl)
theorem send_vow (s : Run) (w C a v) : (({ s with vow := w } : Run).send T N C a i ι v).1 = (s.send T N C 0 i ι v).1 := by
  simp only [Run.send, Run.points]
theorem dressed_of {a} (h : ∀ j, ∃ m : Message, p.Said T N ι j m ∧
    ∃ x, y.said j = { m with padded := m.padded + x } ∧ (ι ≠ 24 → ι ≠ 30 → ι ≠ 31 → x = a j)) : Dressed T N p ι y a := by
  choose m hm using h; exact ⟨m, hm⟩
theorem stepped' {x O} (h : p.Notes T N ι i x O) (e : n i = ι) (low : 22 ≤ ι) (high : ι ≤ 30) :
    (((state T N U p b n).note T N (p.down N ι) i O x).send T N (p.down N ι) (pads T N U p (ι + 1) i).2.2.2 i (ι + 1) (p.view T N (ι + 1))).2 =
      state T N U p b (update n i (ι + 1)) := by
  have a := stepped (b := b) h e low high
  have held : ((p.run T N b n).note T N (p.down N ι) i O x).held = p.H := by rw [h _ rfl fun c => if_neg (by omega)]; rfl
  rw [state, note_vow, state, ← a]
  simp only [Run.send, held]
  congr 1
  funext j
  by_cases m : j = i
  · subst m
    rw [update_self]
    split_ifs with a c c
    · rw [update_self, a]
    · omega
    · exact if_pos (by omega)
    · exact if_neg (by omega)
  · rw [update_of_ne m]
    split_ifs <;> first | rw [update_of_ne m] | skip
    all_goals simp [*]
theorem sure_pads (hk : k.moved = 0) {s} (seen : ∀ j, (y.seen j).isSome ↔ j ∈ k.fallen) (v) :
    Sure g ((each 128 fun j => if (y.seen j).isSome then shown T N D F j ι v else pure 0).serve (served T N D F d u U) (k, s))
      (· = (fun j => if j ∈ k.fallen then side N (-1) (fun e => U (e, ι, v)) j else 0, k, s)) := by
  refine (sure_each (I := fun _ x => x = (k, s)) (P := fun j a _ => a = if j ∈ k.fallen then side N (-1) (fun e => U (e, ι, v)) j else 0) ?_ rfl).mono ?_
  · rintro j _ rfl
    by_cases m : j ∈ k.fallen
    · rw [if_pos ((seen j).2 m)]
      exact (sure_shown m hk ι v).mono fun _ e => e ▸ ⟨rfl, (if_pos m).symm, fun _ _ _ => id⟩
    · rw [if_neg (mt (seen j).1 m)]
      exact ⟨rfl, (if_neg m).symm, fun _ _ _ => id⟩
  · rintro ⟨a, _⟩ ⟨rfl, e⟩
    exact congrArg (·, k, s) (funext e)
theorem fall_quiet (when ι) (y : Board D E) : Law.Calls isReply (fall T N D F when ι y) 0 :=
  (Small.fall_calls (a := 0) (fun _ => le_rfl) ι y).law
theorem asks_quiet {α : Type} (q : Keygen.Whole.Code α) : Law.Calls isReply (asks T N D F q) 0 := by
  induction q with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask z k ih => rcases z with z | z <;> exact ⟨le_rfl, ih⟩
theorem sure_absent {x O P} {s : Run} (hi : i ∉ honest N (fallen T N F c)) (h : P (none, k, true, ω, s, c, l)) :
    Sure g ((up T N D F (ask T N D F (.reply i x O 0))).serve (served T N D F d u U) (k, true, ω, s, c, l)) P :=
  sure_reply (fun _ => True) (fun _ _ => sure_all _ fun _ => trivial) (fun _ => h) fun _ _ => Small.sure_ended rfl hi h
theorem sure_present {x O v' P} {s : Run} (hr : k.round i = ι) (hx : Keygen.Whole.Relay.Moves (still g) (k.view i) ι x v') (zero : k.moved = 0)
    (h : let y := side N (-1) (fun e => U (e, ι + 1, v')) i
      Sure g (game T N D F d u (.inl (.reply i x O y.2.2.2)) (true, ω, s, c, l)) fun r => P (r.1.map (Pads.covered k i (ι + 1) y),
        r.1.elim k fun _ => { k with round := update k.round i (ι + 1), view := update k.view i v'
                                     check := if ι + 1 = 30 then update k.check i y.2.2.2 else k.check }, r.2)) :
    Sure g ((up T N D F (ask T N D F (.reply i x O 0))).serve (served T N D F d u U) (k, true, ω, s, c, l)) P := by
  obtain ⟨q, e, hq⟩ := hx
  refine sure_reply (· = v') (fun q' e' => ?_) (fun e' => ?_) ?_
  · rw [hr, e] at e'; cases e'; exact hq
  · rw [hr, e] at e'; cases e'
  · rintro v' rfl
    subst hr
    have z : (fun e => U (e, k.round i + 1, v') + if k.round i + 1 = 23 then k.moved e else 0) = fun e => U (e, k.round i + 1, v') :=
      funext fun e => by rw [zero, Pi.zero_apply, ite_self, add_zero]
    dsimp only
    rw [z]; exact h
theorem sure_view' {P} {v v' x} (h : Keygen.Whole.Relay.Moves (still g) v ι x v') {s : Bool × Stand T N D F} (sync : k.fallen = fallen T N F s.2.2.2.1)
    (f : View → Board D E) (hP : P (f v', k, s)) : Sure g ((up T N D F (asks T N D F ((v.take ι x).getD (pure v))) >>= fun z => pure (f z)).serve
      (served T N D F d u U) (k, s)) P := by
  obtain ⟨q, e, hq⟩ := h
  rw [e]
  refine sure_serve_bind.2 ((sure_up (asks_quiet _) sync (sure_asks hq s)).mono ?_)
  rintro ⟨_, k', s'⟩ ⟨⟨e₁, e₂⟩, e₃⟩
  dsimp only at e₁ e₂ e₃
  subst e₁ e₂
  rw [e₃, ← sync]
  exact hP
/-- The falls and the pads at the start of a round. -/
theorem sure_opening {P} (fit : Fits T N D (model F T N) p ω (T - 1)) (low : 21 ≤ κ) (high : κ ≤ 30) {s : Run} (held : s.held = p.H)
    (hc : fallen T N F c = p.down N κ) (view : y.view = p.view T N (κ + 1)) (knows : p.Knows T (p.down N κ) s.given y)
    (tr : Tracks T N p k n (p.down N κ)) (said : 22 ≤ κ → Dressed T N p (κ + 1) y fun j =>
      if j ∈ honest N (p.down N κ) then pads T N U p (κ + 1) j else 0)
    {f : Board D E → (Party → Padded) → Actor T N D F (Board D E)}
    (h : ∀ y' c' k', y'.view = y.view → Fell (due N (κ + 1) p.when) c c' → fallen T N F c' = p.down N (κ + 1) →
      p.Knows T (p.down N (κ + 1)) s.given y' → Tracks T N p k' n (p.down N (κ + 1)) →
      (22 ≤ κ → Dressed T N p (κ + 1) y' fun j => if j.val < N then pads T N U p (κ + 1) j else 0) →
      Sure g ((f y' fun j => if j ∈ p.down N (κ + 1) then pads T N U p (κ + 1) j else 0).serve (served T N D F d u U) (k', true, ω, s, c', l)) P) :
    Sure g ((do
      let z ← up T N D F (fall T N D F p.when (κ + 1) y)
      let a ← each 128 fun j => if (z.seen j).isSome then shown T N D F j (κ + 1) y.view else pure 0
      f { z with said := fun j => { z.said j with padded := (z.said j).padded + if (y.seen j).isSome then a j else 0 } } a).serve
      (served T N D F d u U) (k, true, ω, s, c, l)) P := by
  refine sure_serve_bind.2 ((sure_up (fall_quiet ..) (tr.fallen.trans hc.symm) (sure_due fit low (by omega) held hc knows)).mono ?_)
  rintro ⟨z, k', _⟩ ⟨⟨c', rfl, fell, hc', knows', e⟩, ek⟩
  dsimp only at knows' e ek ⊢
  rw [hc'] at ek
  have tr' : Tracks T N p k' n (p.down N (κ + 1)) := ek ▸ ⟨rfl, tr.moved, tr.adds, tr.now⟩
  refine sure_serve_bind.2 ((sure_pads tr'.moved (tr'.fallen ▸ knows'.some) _).mono ?_)
  rintro _ rfl
  rw [tr'.fallen, view]
  refine h _ c' k' (by rw [e]) fell hc' ⟨knows'.some, knows'.facts⟩ tr' fun a => ?_
  obtain ⟨m, hm⟩ := said a
  refine ⟨m, fun j => ?_⟩
  obtain ⟨s₁, x, s₂, s₃⟩ := hm j
  refine ⟨s₁, x + _, by rw [e]; dsimp only; rw [s₂, add_assoc], fun a₁ a₂ a₃ => ?_⟩
  rw [s₃ a₁ a₂ a₃]
  dsimp only
  by_cases m : j ∈ p.down N κ
  · rw [if_neg fun h => (mem_honest.1 h).2 m, if_pos ((knows.some j).2 m), if_pos (down_mono (by omega) m), if_pos (mem_down.1 m).1, zero_add]; rfl
  · rw [if_neg (mt (knows.some j).1 m), add_zero]
    exact if_congr (mem_honest.trans (and_iff_left m)) rfl rfl
variable (T N D F) in
/-- The replies of a round and the next board. -/
def closing (ι : ℕ) (r : Board D E → (Party → Padded) → Party → Reply) (y : Board D E) (a : Party → Padded) : Actor T N D F (Board D E) := do
  let m ← each 128 fun i => up T N D F (ask T N D F (.reply i (r y a i) (y.standing N) 0))
  let v ← up T N D F (asks T N D F ((y.view.take ι (r y a 0)).getD (pure y.view)))
  pure ⟨v, fun i => (y.seen i).elim ((m i).getD ⟨0, 0, 0, 0, 0⟩) fun x => played T N x.1 (y.gathered T N i x.1) i (ι + 1) v, y.seen⟩
theorem turn_eq (when) : turn T N D F when ι y r = (do
    let z ← up T N D F (fall T N D F when ι y)
    let a ← each 128 fun j => if (z.seen j).isSome then shown T N D F j ι y.view else pure 0
    closing T N D F ι r { z with said := fun j => { z.said j with padded := (z.said j).padded + if (y.seen j).isSome then a j else 0 } } a) := by
  unfold turn closing; rfl
attribute [local irreducible] each in
/-- A round up to the reply to round 30. -/
theorem sure_turn (fit : Fits T N D (model F T N) p ω (T - 1)) (low : 21 ≤ κ) (high : κ ≤ 29) (hc : fallen T N F c = p.down N κ)
    (view : y.view = p.view T N (κ + 1)) (knows : p.Knows T (p.down N κ) (p.run T N false (p.level N (κ + 1))).given y)
    (tr : Tracks T N p k (p.level N (κ + 1)) (p.down N κ)) (said : 22 ≤ κ → Dressed T N p (κ + 1) y fun j =>
      if j ∈ honest N (p.down N κ) then pads T N U p (κ + 1) j else 0)
    (good : ∀ y' : Board D E, y'.view = y.view → p.Knows T (p.down N (κ + 1)) (p.run T N false (p.level N (κ + 1))).given y' →
      (22 ≤ κ → Dressed T N p (κ + 1) y' fun j => if j.val < N then pads T N U p (κ + 1) j else 0) →
      let a (j) := if j ∈ p.down N (κ + 1) then pads T N U p (κ + 1) j else 0
      (∀ j, Keygen.Whole.Relay.Moves (still g) (p.view T N (κ + 1)) (κ + 1) (r y' a j) (p.view T N (κ + 1 + 1))) ∧
      ∀ j ∈ honest N (p.down N (κ + 1)), p.Notes T N (κ + 1) j (r y' a j) (y'.standing N) ∧ own T N (p.down N (κ + 1))
        (state T N U p false (p.mid N (κ + 1) j)) j (y'.standing N) (p.view T N (κ + 1)) (p.view T N (κ + 1 + 1)) (κ + 1)) :
    Sure g ((turn T N D F p.when (κ + 1) y r).serve (served T N D F d u U) (k, true, ω, state T N U p false (p.level N (κ + 1)), c, l))
      fun z => ∃ c' k', z.2 = (k', true, ω, state T N U p false (p.level N (κ + 1 + 1)), c', l) ∧ Fell (due N (κ + 1) p.when) c c' ∧
        fallen T N F c' = p.down N (κ + 1) ∧ z.1.view = p.view T N (κ + 1 + 1) ∧
        (Dressed T N p (κ + 1 + 1) z.1 fun j => if j ∈ honest N (p.down N (κ + 1)) then pads T N U p (κ + 1 + 1) j else 0) ∧
        p.Knows T (p.down N (κ + 1)) (p.run T N false (p.level N (κ + 1))).given z.1 ∧
        Tracks T N p k' (p.level N (κ + 1 + 1)) (p.down N (κ + 1)) := by
  rw [turn_eq]
  refine sure_opening (f := closing T N D F (κ + 1) r) (s := state T N U p false (p.level N (κ + 1))) fit low (by omega) state_held hc view
    (by rw [state_given]; exact knows) tr said fun y' c' k' view' f hc' knows' tr' said' => ?_
  rw [state_given] at knows'
  obtain ⟨moves, all⟩ := good y' view' knows' said'
  have lo : 22 ≤ κ + 1 := by omega
  have up : κ + 1 ≤ 30 := by omega
  clear good said said' tr
  unfold closing
  generalize κ + 1 = ι at *
  refine sure_serve_bind.2 ((sure_each (I := fun m s => ∃ k₁, s = (k₁, true, ω, state T N U p false (p.mid N ι m), c', l) ∧
      Tracks T N p k₁ (p.mid N ι m) (p.down N ι))
    (P := fun i (m : Option Message) _ => if i ∈ honest N (p.down N ι) then ∃ m' x, m = some { m' with padded := m'.padded + x } ∧
      p.Said T N (ι + 1) i m' ∧ (ι + 1 ≠ 24 → ι + 1 ≠ 30 → ι + 1 ≠ 31 → x = pads T N U p (ι + 1) i) else m = none) ?_
    ⟨k', by rw [mid_zero], by rw [mid_zero]; exact tr'⟩).mono ?_)
  · rintro i _ ⟨k₁, rfl, t⟩
    by_cases hi : i ∈ honest N (p.down N ι)
    swap
    · have same : p.mid N ι (i + 1) = p.mid N ι i := by rw [mid_next, level_still (by omega) (by omega) hi, ← mid_self, update_eq_self]
      exact sure_absent (hc' ▸ hi) ⟨⟨k₁, by rw [same], same ▸ t⟩, (if_neg hi).mpr rfl, fun _ _ _ => id⟩
    have now := level_up (by omega) (by omega) hi
    have here : p.mid N ι i i = ι := mid_self.trans now.1
    have at' := t.now i (by omega)
    rw [here] at at'
    refine sure_present at'.1 (at'.2 ▸ moves i) t.moved (sure_step' (hc' ▸ hi) ((congrFun state_round i).trans here)
      (state_view.trans (run_view here (by omega) (by omega))) (moves i)
      (hc' ▸ (all i hi).2) (fun _ => ?_) (by omega))
    rw [hc']
    refine ⟨⟨_, congrArg (fun s => (_, true, ω, s, c', l)) ((stepped' (all i hi).1 here lo up).trans (by rw [mid_next, now.2])),
      t.fallen, t.moved, t.adds, fun j _ => ?_⟩, (if_pos hi).mpr ⟨_, _, rfl, ?_, fun a₁ a₂ a₃ => ?_⟩, fun _ _ _ => id⟩
    · rw [mid_next, now.2] at *
      by_cases e : j = i
      · subst e; simp only [Option.elim_some, update_self, and_self]
      · simp only [Option.elim_some, update_of_ne e] at *; exact t.now j ‹_›
    · rw [state, note_vow, send_vow, (all i hi).1 _ rfl fun a => if_neg (by omega)]
      refine said_send (mem_honest.1 hi).1 rfl rfl (fun a => ?_) fun a lt _ => ?_
      · obtain rfl : ι = 28 := by omega
        refine points_eq (b := false) (fun j lt => ?_) (by omega)
        unfold mid
        split_ifs <;> exact level_dealt (by omega) (lt.trans_le fit.room)
      · obtain rfl : ι = 23 := by omega
        exact ⟨rfl, (update_self ..).trans (dealt_eq lt)⟩
    · rw [if_neg (by omega), if_neg a₃, t.adds]; simp [pads]
  rintro ⟨m, _⟩ ⟨⟨k₁, rfl, t⟩, said⟩
  dsimp only at said ⊢
  rw [view', view]
  rw [mid_all] at t ⊢
  refine sure_view' (moves 0) (t.fallen.trans hc'.symm) _ ⟨c', k₁, rfl, f, hc', rfl, ?_, ⟨knows'.some, knows'.facts⟩, t⟩
  refine dressed_of fun j => ?_
  dsimp only
  rcases a : y'.seen j with _ | x
  · have out : j ∉ p.down N ι := fun m => by simpa [a] using (knows'.some j).2 m
    by_cases lt : j.val < N
    · obtain ⟨m', x, e, s, hx⟩ := (if_pos (mem_honest.2 ⟨lt, out⟩)).mp (said j)
      exact ⟨m', s, x, by rw [e]; rfl, fun a₁ a₂ a₃ => (hx a₁ a₂ a₃).trans (if_pos (mem_honest.2 ⟨lt, out⟩)).symm⟩
    · rw [(if_neg fun h => lt (mem_honest.1 h).1).mp (said j)]
      exact ⟨_, said_none fit.room lt, 0, by simp, fun _ _ _ => (if_neg fun h => lt (mem_honest.1 h).1).symm⟩
  · have m : j ∈ p.down N ι := (knows'.some j).1 (by rw [a]; rfl)
    obtain ⟨a₁, a₂, -⟩ := knows'.facts j x a
    refine ⟨_, said_send (mem_down.1 m).1 a₁ a₂ (fun h => ?_) fun h _ out => ?_, 0, by rw [add_zero]; rfl,
      fun _ _ _ => (if_neg fun h => (mem_honest.1 h).2 m).symm⟩
    · obtain rfl : ι = 28 := by omega
      refine (congrArg (· + _) (sum_eq_zero fun _ _ => rfl)).trans ((zero_add _).trans (knows'.gathered (fun i lt out => ?_) a))
      rw [(level_up (by omega) (by omega) (mem_honest.2 ⟨lt.trans_le fit.room, out⟩)).1]; omega
    · obtain rfl : ι = 23 := by omega
      exact (out m).elim
end Graupel.Adaptive.Keygen.Control.Padding
