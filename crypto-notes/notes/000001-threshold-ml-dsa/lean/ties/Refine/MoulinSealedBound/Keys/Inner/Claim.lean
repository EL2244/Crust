import Refine.MoulinSealedBound.Keys.Inner.Late
import Refine.MoulinSealedBound.Keys.Inner.Start
open Common MoulinMajority
/-! # The inner key generation meets its claims -/
noncomputable section
namespace Refine.Moulin.ShutKey
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Key Refine.Moulin.Circ Refine.Moulin.Pts
open Refine.Moulin.Shut hiding bare Place InnerAt Shown Goes' InnerClaim Inner Turned EarlyGoes
variable {G : Setup} {X : Tables} {kem : Dig} {ρ : ℕ} {y : Bytes} {s : keygen.KeyGen} {H : Here G} {pl : Place G}

theorem InnerAt.base (h : InnerAt X kem ρ y s H pl) : Key.Waiting' X .live (bare s) H ∧ (∃ e, ChannelIs .live e 0 (bareCh s.ch) H) ∧
    H.l.task = .keygen ρ ∧ H.l.attempts = 0 ∧ (H.l.n = 0 → TaskIs (unflag s.task) H.l.task H.l.parts) := by
  cases pl with
  | early k => obtain ⟨w, c, C, a, -, q⟩ := h; exact ⟨w, ⟨_, c⟩, q.task, q.attempts, fun _ => q.taskIs⟩
  | late sid keep k => exact ⟨h.1, ⟨_, h.2.ch⟩, h.2.task, h.2.attempts, fun n => absurd n h.2.past⟩
  | stored => exact ⟨h.1, ⟨_, h.2.1⟩, h.2.2.2.1, h.2.2.2.2, fun n => by have := h.2.2.1; omega⟩
theorem shown (h : InnerAt X kem ρ y s H pl) : Shown X ρ s H pl := by
  obtain ⟨w, c, t, a, -⟩ := h.base
  refine ⟨t, c, w.flies, w.back rfl, w.start, a, fun e => w.waits.2 ?_, ?_⟩
  · have := w.waits.1.fields.length_eq
    rw [show (bare s).ch.fields.val = [] from e] at this
    exact List.length_eq_zero_iff.1 this.symm
  cases pl with
  | early k =>
    obtain ⟨-, -, C, a, -, q⟩ := h
    exact ⟨q.le, q.past, q.spread, fun n => ⟨q.named n nofun, q.toEarly.keyed' n rfl, q.rid n⟩⟩
  | late sid keep k =>
    have q := h.2
    refine ⟨?_, ?_, q.named, ?_, fun j hj hi e => ?_⟩
    · rcases q.stage with u | u | u | u <;> have := u.1 <;> omega
    · rcases q.stage with u | u | u | u <;> have := u.1 <;> omega
    · rcases q.stage with u | u | u | u <;> rw [u.2.1, u.1] <;> rfl
    · have := (q.keys rfl).2 j hj hi; rw [e] at this; cases this
  | stored => exact h.2.2.1
theorem round_err (inc : Slice U8) (seed) {P : Abort → Prop}
    (h : keygen.KeyGen.land (X := X.ext) s inc ⦃ z => (∃ a, z.1 = .Err a ∧ P a) ∧ Ended z.2 ⦄) :
    keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r => Ended r.2 ∧ ∃ a, r.1 = .Err a ∧ P a ⦄ :=
  spec_mono (round_refused inc seed h) fun _ q => q.symm
theorem confirms (h : InnerAt X kem ρ y s H pl) (ht : s.ch.tail.val ≠ []) (inc : Slice U8) :
    keygen.KeyGen.confirm (X := X.ext) s inc ⦃ r => r = .Ok () ↔ pl = .stored ∧ ∃ x, H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .ok x ⦄ := by
  obtain ⟨w, ⟨e, hc⟩, t, a, h0⟩ := h.base
  have sh := (shown h).count
  have rd : s.ch.round.val + _ = _ := hc.round
  rw [w.start] at rd
  unfold keygen.KeyGen.confirm
  rw [require_eq, bind_tc_ok]
  by_cases r : s.ch.round = 28#usize
  swap
  · rw [if_neg (by simpa using r), try_err]; simp only [bind_tc_ok, try_back]
    refine (spec_ok _).2 ⟨nofun, fun u => absurd (UScalar.eq_of_val_eq ?_) r⟩
    obtain rfl := u.1
    have : H.l.n = 27 := sh
    show _ = 28; omega
  have n : H.l.n = 27 := by rw [r] at rd; simp at rd; omega
  obtain rfl : pl = .stored := by
    cases pl with
    | stored => rfl
    | early => have := sh.1; omega
    | late => have := sh.2.1; omega
  have L := land_shut hc w (fun z => ⟨a, h0 z⟩) ht inc
  unfold keygen.KeyGen.land at L
  rw [if_neg (by rw [r]; decide)] at L
  obtain ⟨z, ez, c, -, -, -, T⟩ := spec_imp_exists L
  obtain ⟨⟨r1, c1⟩, e1, e2⟩ := MoulinSealed.of_bind ez
  obtain rfl : z = _ := (Result.ok_injective e2).symm
  rw [if_pos (decide_eq_true r), try_ok, bind_tc_ok, e1, bind_tc_ok]
  simp only [Takes] at T
  split at T
  · obtain ⟨d, rfl, -⟩ := T
    simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨fun _ => ⟨by trivial, _, ‹_›⟩, fun _ => rfl⟩
  · obtain ⟨b, rfl, -⟩ := T
    rename_i u
    simp only [Std.uncurry_apply_pair, try_err, try_back, bind_tc_ok]
    exact (spec_ok _).2 ⟨nofun, fun ⟨_, x, v⟩ => nomatch u.symm.trans v⟩
theorem refuses (h : InnerAt X kem ρ y s H pl) (ht : s.ch.tail.val ≠ []) (inc : Slice U8) (seed) {b u}
    (p : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .error (b, u)) : keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r =>
      Ended r.2 ∧ ∃ a, r.1 = .Err a ∧ ∀ l : Line, Names a b (u.elim l fun v => { l with left := some (some v) }) ⦄ := by
  obtain ⟨w, ⟨e, hc⟩, t, a, h0⟩ := h.base
  have L := land_shut hc w (fun z => ⟨a, h0 z⟩) ht inc
  simp only [Takes, p] at L
  refine round_err (P := fun a => ∀ l : Line, Names a b (u.elim l fun v => { l with left := some (some v) })) inc seed (spec_mono L ?_)
  rintro ⟨r, _⟩ ⟨c, rfl, cl, -, T⟩
  exact ⟨T, cl⟩
theorem goes (h : InnerAt X kem ρ y s H pl) (ht : s.ch.tail.val ≠ []) (inc : Slice U8) (seed : Array U8 64#usize) {x}
    (p : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 = .ok x) : keygen.KeyGen.round (X := X.ext) s inc seed ⦃ r =>
      Goes' X kem ρ y H (_root_.Rust.fixed 64 seed.val) x (unframe (bytes inc.val)).1 (bytes s.ch.tail.val) r pl ⦄ := by
  cases pl with
  | early k => exact early_round h ht inc seed p
  | late sid keep k => exact late_round h ht inc seed p _
  | stored => exact stored_round h ht inc seed p
theorem inner_holds : Inner := fun G X L hK hw =>
  { start := start_claim L hK hw
    shown := fun _ _ _ _ _ _ h => shown h
    listed := fun _ _ _ _ _ pl _ h => by cases pl <;> exact h
    round := fun kem ρ y s H pl inc seed h ht => by
      rcases p : H.testAt X (unframe (bytes inc.val)).1 (unframe (bytes inc.val)).2 with ⟨b, u⟩ | x
      · exact spec_mono (refuses h ht inc seed p) fun r q => by simp only [p]; exact q
      · exact spec_mono (goes h ht inc seed p) fun r q => by simp only [p]; exact q
    confirm := fun _ _ _ _ _ _ inc h ht => confirms h ht inc }
end Refine.Moulin.ShutKey
