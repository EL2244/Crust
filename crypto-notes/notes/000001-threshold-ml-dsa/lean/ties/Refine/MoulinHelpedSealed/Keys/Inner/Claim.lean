import Refine.MoulinHelpedSealed.Keys.Inner.Whole
import Refine.MoulinHelpedSealed.Keys.Inner.Start
open Common MoulinMajority MoulinHelped
/-! # The inner key generation meets its claims -/
noncomputable section
namespace Refine.Helped.ShutKey
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Key
open Refine.Helped.Shut hiding bare Place InnerAt Shown Goes' InnerClaim Inner Turned EarlyGoes
variable {G : Setup} {X : Tables} {kem : Dig} {ρ : ℕ} {y : Bytes} {s : Whole} {H : Here G} {pl : Place G}

theorem InnerAt.base (h : InnerAt X kem ρ y s H pl) : Key.Waiting' X .live (bare s.inner) H ∧ (∃ e, ChannelIs .live e 0 (bareCh s.inner.ch) H) ∧
    H.l.task = .keygen ρ ∧ H.l.attempts = 0 ∧ (H.l.n = 0 → TaskIs (unflag s.inner.task) H.l.task H.l.parts) := by
  cases pl with
  | early k => obtain ⟨-, w, c, C, a, -, q⟩ := h; exact ⟨w, ⟨_, c⟩, q.task, q.attempts, fun _ => q.taskIs⟩
  | late sid keep k =>
    obtain ⟨w, -, p⟩ := h
    have f := p.facts
    refine ⟨w, ⟨_, f.1⟩, f.2.1, ?_, fun n => by omega⟩
    obtain ⟨-, q⟩ | ⟨_, _, _, _, _, _, -, -, -, -, I, -⟩ := p
    exacts [q.attempts, I.attempts]
  | stored => obtain ⟨-, w, c, n, t, a⟩ := h; exact ⟨w, ⟨_, c⟩, t, a, fun _ => by omega⟩
theorem shown (h : InnerAt X kem ρ y s H pl) : Shown X ρ s H pl := by
  obtain ⟨w, c, t, a, -⟩ := h.base
  refine ⟨t, c, w.flies, w.back rfl, w.start, a, fun e => w.waits.2 ?_, ?_⟩
  · have := w.waits.1.fields.length_eq
    rw [show (bare s.inner).ch.fields.val = [] from e] at this
    exact List.length_eq_zero_iff.1 this.symm
  cases pl with
  | early k =>
    obtain ⟨-, -, -, C, a, -, q⟩ := h
    exact ⟨q.le, q.past, q.spread, fun n => ⟨q.named n nofun, q.toEarly.keyed' n rfl, q.rid n⟩⟩
  | late sid keep k =>
    obtain ⟨-, sd, p⟩ := h
    have f := p.facts
    refine ⟨f.2.2.1, f.2.2.2, sd, ?_⟩
    obtain ⟨-, q⟩ | ⟨_, _, _, _, _, _, -, j, n, -, I, -, sp, -⟩ := p
    · refine ⟨?_, fun j hj hi e => ?_⟩
      · rcases q.stage with u | u | u | u <;> rw [u.2.1, u.1] <;> rfl
      · have := (q.keys rfl).2 j hj hi; rw [e] at this; cases this
    · exact ⟨by rw [sp, decide_eq_false (by omega)], I.keyed rfl⟩
  | stored => exact h.2.2.2.1
theorem round_err {s : keygen.KeyGen} (inc : Slice U8) (seed) {P : Abort → Prop}
    (h : keygen.KeyGen.land (X := X.ext) s inc ⦃ z => ∃ a, z.1 = .Err a ∧ P a ⦄) :
    keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r => ∃ a, r.1 = .Err a ∧ P a ⦄ := by
  unfold keygen.KeyGen.round
  refine spec_bind h ?_
  rintro ⟨_, s1⟩ ⟨a, rfl, p⟩
  simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]
  exact (spec_ok _).2 ⟨a, rfl, p⟩
theorem confirms (h : InnerAt X kem ρ y s H pl) (ht : s.inner.ch.tail.val ≠ []) (inc : Slice U8) : moulin_helped.keygen.KeyGen.confirm (X := X.ext) s inc ⦃ r =>
    r = .Ok () ↔ pl = .stored ∧ ∃ x, H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .ok x ⦄ := by
  obtain ⟨w, ⟨e, hc⟩, t, a, h0⟩ := h.base
  have sh := (shown h).count
  have rd : s.inner.ch.round.val + _ = _ := hc.round
  have cv := commit_val
  rw [w.start] at rd
  unfold moulin_helped.keygen.KeyGen.confirm
  step as ⟨i, ei⟩
  rw [require_eq, bind_tc_ok]
  by_cases r : s.inner.ch.round = i
  swap
  · rw [if_neg (by simpa using r), try_err]; simp only [bind_tc_ok, try_back]
    refine (spec_ok _).2 ⟨nofun, fun u => absurd (UScalar.eq_of_val_eq ?_) r⟩
    obtain rfl := u.1
    have : H.l.n = 31 := sh
    omega
  have n : H.l.n = 31 := by rw [r] at rd; omega
  obtain rfl : pl = .stored := by
    cases pl with
    | stored => rfl
    | early => have := sh.1; omega
    | late => have := sh.2.1; omega
  rw [if_pos (decide_eq_true r), try_ok, bind_tc_ok]
  refine spec_bind (take_shut hc w.flies w.waits (by omega) ht inc) ?_
  rintro ⟨r1, c1⟩ ⟨-, -, T⟩
  simp only [Takes] at T
  split at T
  · obtain ⟨d, rfl, -⟩ := T
    simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨fun _ => ⟨by trivial, _, ‹_›⟩, fun _ => rfl⟩
  · obtain ⟨b, rfl, -⟩ := T
    rename_i u
    simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]
    exact (spec_ok _).2 ⟨nofun, fun ⟨_, x, v⟩ => nomatch u.symm.trans v⟩
/-- A round from the test on, in which the channel refuses the reply or no step is left. -/
theorem late_err {e} (hc : ChannelIs .live e 0 (bareCh s.inner.ch) H) (w : Waiting' X .live (bare s.inner) H) (hn : 27 ≤ H.l.n) (ht : s.inner.ch.tail.val ≠ [])
    (inc : Slice U8) (seed) {P : Abort → Prop}
    (q : ∀ good r, Takes X .live H (unframe (bytes inc.val)) good r → (∃ a, r = .Err a ∧ P a) ∨ s.testing = none ∧ P .OutOfTurn ∧ ∃ d, r = .Ok d) :
    moulin_helped.keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r => r.2.testing = none ∧ ∃ a, r.1 = .Err a ∧ P a ⦄ := by
  have rd : s.inner.ch.round.val + _ = _ := hc.round
  have := w.start; have cv := commit_val
  obtain ⟨⟨r, c⟩, e, -, -, T⟩ := spec_imp_exists (take_shut hc w.flies w.waits (by omega) ht inc)
  obtain ⟨s, ts⟩ := s
  unfold moulin_helped.keygen.KeyGen.round
  rcases ts with _ | ⟨x, tt⟩ <;> simp only [core.option.Option.take, Std.uncurry_apply_pair]
  · rw [if_neg (by scalar_tac), e]
    obtain ⟨a, rfl, p⟩ | ⟨-, p, d, rfl⟩ := q _ _ T <;> simp only [Std.uncurry_apply_pair, try_ok, try_err, try_back, bind_tc_ok] <;>
      exact (spec_ok _).2 ⟨rfl, _, rfl, p⟩
  · rw [e]
    obtain ⟨a, rfl, p⟩ | ⟨⟨⟩, -⟩ := q _ _ T
    simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, _, rfl, p⟩
theorem refuses (h : InnerAt X kem ρ y s H pl) (ht : s.inner.ch.tail.val ≠ []) (inc : Slice U8) (seed) {b u}
    (p : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .error (b, u)) : moulin_helped.keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r =>
      r.2.testing = none ∧ ∃ a, r.1 = .Err a ∧ ∀ l : Line, Names a b (u.elim l fun v => { l with left := some (some v) }) ⦄ := by
  obtain ⟨w, ⟨e, hc⟩, t, a, h0⟩ := h.base
  have rd : s.inner.ch.round.val + _ = _ := hc.round
  have := w.start
  have late (n : 27 ≤ H.l.n) := late_err (P := fun a => ∀ l : Line, Names a b (u.elim l fun v => { l with left := some (some v) })) hc w n ht inc seed
    fun _ _ T => by simp only [Takes, p] at T; exact .inl T
  have before (t0 : s.testing = none) (n : H.l.n ≤ 26) (sp : s.inner.ch.round.val = 23 → Spare s.inner) : moulin_helped.keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r =>
      r.2.testing = none ∧ ∃ a, r.1 = .Err a ∧ ∀ l : Line, Names a b (u.elim l fun v => { l with left := some (some v) }) ⦄ := by
    refine before_spec hc.group.sound.wide t0 (by omega) sp inc seed fun q _ => spec_mono (round_err (s := { s.inner with more := q }) inc seed
      (P := fun a => ∀ l : Line, Names a b (u.elim l fun v => { l with left := some (some v) }))
      (spec_mono (land_shut (s := { s.inner with more := q }) hc (w.more q) (fun z => ⟨a, h0 z⟩) ht inc) fun z ⟨c, _, _, _, T⟩ => by simpa only [Takes, p] using T)) ?_
    rintro ⟨_, kg⟩ ⟨a, rfl, p⟩ m
    exact ⟨rfl, a, rfl, p⟩
  cases pl with
  | early k => exact before h.1 ((shown h).count.1.trans (by omega)) h.2.spare
  | late sid keep k =>
    obtain ⟨t0, q⟩ | ⟨_, _, _, _, _, _, -, j, n, -⟩ := h.2.2
    · have : 23 ≤ H.l.n ∧ H.l.n ≤ 26 := by rcases q.stage with q | q | q | q <;> have := q.1 <;> omega
      exact before t0 this.2 fun _ => by omega
    · exact late (by omega)
  | stored => exact late (by have := h.2.2.2.1; omega)
theorem goes (h : InnerAt X kem ρ y s H pl) (ht : s.inner.ch.tail.val ≠ []) (inc : Slice U8) (seed : Array U8 64#usize) {x}
    (p : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .ok x) : moulin_helped.keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r =>
      Goes' X kem ρ y H (_root_.Rust.fixed 64 seed.val) x (unframe (bytes inc.val)).1 (bytes s.inner.ch.tail.val) r pl ⦄ := by
  cases pl with
  | early k => exact whole_early' h ht inc seed p
  | late sid keep k =>
    obtain ⟨w, sd, ⟨t0, q⟩ | q⟩ := h
    exacts [whole_late' (s := s) t0 ⟨w, q⟩ ht inc seed p _, whole_test' q w sd ht inc seed p _]
  | stored =>
    obtain ⟨t0, w, hc, n, -⟩ := h
    exact spec_mono (late_err (P := (· = .OutOfTurn)) hc w (by omega) ht inc seed fun _ _ T => by
      simp only [Takes, p] at T; exact .inr ⟨t0, rfl, T.imp fun _ q => q.1⟩) fun r ⟨q, a, a1, a2⟩ => ⟨a2 ▸ a1, q⟩
theorem inner_holds : Inner := fun G X L hK hw =>
  { start := start_claim L hK hw
    shown := fun _ _ _ _ _ _ h => shown h
    listed := fun _ _ _ _ _ pl _ h => by cases pl <;> exact h
    round := fun kem ρ y s H pl inc seed h ht => by
      rcases p : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 with ⟨b, u⟩ | x
      · exact spec_mono (refuses h ht inc seed p) fun r q => by simp only [p]; exact q
      · exact spec_mono (goes h ht inc seed p) fun r q => by simp only [p]; exact q
    confirm := fun _ _ _ _ _ _ inc h ht => confirms h ht inc }
end Refine.Helped.ShutKey
