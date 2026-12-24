import Refine.Frazil.Proof.Coordinator.Ends
/-! # What stays of the message in work, and the signature -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
open Fips204 (ml65 real verifyMu)
open Refine.Mldsa (used)
variable {g : Group} {b : Board} {S : ℕ} {μ : Bytes}

theorem ends_stays (g : Group) (b : Board) (f : Live) (k : ℕ) : (b.ends g f k).task = b.task ∧ (b.ends g f k).run = b.run := by
  have fold : ∀ (l : List ((Ident × Ident) × ℕ)) (step : Board → (Ident × Ident) × ℕ → Board),
      (∀ b x, (step b x).task = b.task ∧ (step b x).run = b.run) → ∀ b, (l.foldl step b).task = b.task ∧ (l.foldl step b).run = b.run := by
    intro l step hs
    induction l with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons a l ih => exact fun b => ⟨(ih _).1.trans (hs b a).1, (ih _).2.trans (hs b a).2⟩
  unfold Board.ends
  dsimp only
  rw [(spend_keeps ..).1, (spend_keeps ..).2.1]
  refine fold _ _ (fun b x => ?_) _
  split_ifs <;> simp only [(spend_keeps ..).1, (spend_keeps ..).2.1, and_self]
theorem resume_stays (g : Group) (b : Board) : (b.resume g).2.task = b.task ∧ ∀ sig, (b.resume g).1 ≠ .ok (.signed sig) := by
  unfold Board.resume
  split
  · dsimp only
    split
    · simp
    · split <;> simp [Board.taken, Board.send]
  · simp
theorem close_stays (g : Group) (b : Board) (f : Live) : (b.close g f).task = b.task ∧ (b.close g f).run = b.run := by
  unfold Board.close; split <;> exact ends_stays ..
theorem abandon_stays (g : Group) (b : Board) : (b.abandon g).task = b.task := by
  unfold Board.abandon
  cases b.run
  · rfl
  · exact (close_stays ..).1
/-- The message in work stays, and the signature of a pass verifies. -/
def Sound {α : Type} (g : Group) (μ : Bytes) (b : Board) (pass : α → Option Pass) (x : Move (α × Live)) : Prop :=
  x.2.task = b.task ∧ ∀ y f keys sig, x.1 = .ok (y, f) → pass y = some (keys, some sig) → verifyMu ml65 real used (bytes g.pk.val) μ sig = some true
theorem opens_sound {f bodies x} (h : b.opens g S μ f bodies = some x) : Sound g μ b id x := by
  unfold Board.opens at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, nofun⟩
  · obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 h
    split
    · exact ⟨rfl, nofun⟩
    · split
      · exact ⟨rfl, by rintro _ _ _ _ ⟨⟩ ⟨⟩⟩
      · refine ⟨rfl, ?_⟩
        rintro _ _ keys sig ⟨⟩ e
        obtain ⟨y, -, hy⟩ := Option.bind_eq_some_iff.1 (Prod.mk.inj (Option.some.inj e)).2
        simpa using (Option.filter_eq_some_iff.1 hy).2
theorem opensAll_sound {answers n i f x} (h : Board.opensAll g S μ answers n i f b = some x) : Sound g μ b id x := by
  induction n generalizing i f b with
  | zero => cases h; exact ⟨rfl, by rintro _ _ _ _ ⟨⟩ ⟨⟩⟩
  | succ n ih =>
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    have := opens_sound hz
    split at h
    · exact ⟨(ih h).1.trans this.1, (ih h).2⟩
    · cases h; exact this
theorem reads_sound {f answers x} (h : b.reads g S μ f answers = some x) : Sound g μ b Sum.getRight? x := by
  unfold Board.reads at h
  dsimp only at h
  split_ifs at h
  · cases h; exact ⟨rfl, by rintro _ _ _ _ ⟨⟩ ⟨⟩⟩
  · split at h
    · cases h; exact ⟨rfl, nofun⟩
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      have := opensAll_sound hz
      split
      · exact ⟨this.1, nofun⟩
      · exact ⟨this.1, by rintro _ _ keys sig ⟨⟩ e; exact this.2 _ _ keys sig rfl e⟩
      · refine ⟨this.1, fun y f keys sig e e' => ?_⟩
        cases m : maskedSums answers _ _ <;> rw [m] at e <;> cases e
        cases e'
  · cases h; exact ⟨rfl, nofun⟩
theorem steps_stays {f reply x} (h : b.steps g S μ f reply = some x) : x.2.task = b.task ∧ ∀ sig, x.1 ≠ .ok (.signed sig) := by
  obtain ⟨found, -, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split_ifs at h <;> cases h <;> first | exact ⟨(resume_stays ..).1.trans (close_stays ..).1, (resume_stays ..).2⟩ | exact ⟨rfl, nofun⟩
theorem opensHead_stays {f heads x} (h : b.opensHead g S f heads = some x) : x.2.task = b.task := by
  unfold Board.opensHead at h
  dsimp only at h
  split at h
  · cases h; rfl
  · obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 h
    split
    · rfl
    · split <;> rfl
theorem opensHeads_stays {answers n i f x} (h : Board.opensHeads g S answers n i f b = some x) : x.2.task = b.task := by
  induction n generalizing i f b with
  | zero => cases h; rfl
  | succ n ih =>
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    have := opensHead_stays hz
    split at h
    · exact (ih h).trans this
    · cases h; exact this
theorem readsHeads_stays {f answers x} (h : b.readsHeads g S f answers = some x) : x.2.task = b.task := by
  unfold Board.readsHeads at h
  dsimp only at h
  split at h
  · cases h; rfl
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    have := opensHeads_stays hz
    split <;> exact this
theorem readsRests_sound {f rests sig} (h : b.readsRests g S μ f rests = .ok (some sig)) : verifyMu ml65 real used (bytes g.pk.val) μ sig = some true := by
  unfold Board.readsRests at h
  dsimp only at h
  cases e : b.kept f.positions[f.opened - 1]!.1 <;> rw [e] at h
  · cases h
  obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.1 (Except.ok.inj h)
  obtain ⟨y, -, hy⟩ := Option.bind_eq_some_iff.1 h
  simpa using (Option.filter_eq_some_iff.1 hy).2
theorem roundCut_sound {f answers x} (h : b.roundCut g S μ f answers = some x) : (x.2.task = b.task ∧ ∀ sig, x.1 ≠ .ok (.signed sig)) ∨
    ∃ sig, x.1 = .ok (.signed sig) ∧ x.2.task = none ∧ verifyMu ml65 real used (bytes g.pk.val) μ sig = some true := by
  unfold Board.roundCut at h
  split_ifs at h
  · obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    have s := readsHeads_stays hz
    split at h
    · cases h; exact .inl ⟨(close_stays ..).1.trans s, nofun⟩
    · exact .inl ⟨(steps_stays h).1.trans s, (steps_stays h).2⟩
    · cases h; exact .inl ⟨s, nofun⟩
  · split at h <;> cases h
    · exact .inl ⟨(close_stays ..).1, nofun⟩
    · exact .inr ⟨_, rfl, rfl, readsRests_sound ‹_›⟩
    · exact .inl ⟨(resume_stays ..).1.trans (ends_stays ..).1, (resume_stays ..).2⟩
  · cases h; exact .inl ⟨(close_stays ..).1, nofun⟩

theorem verifies_holds : Verifies := fun g b hg => by
  have key : ∀ answers x, b.round g answers = some x → (x.2.task = b.task ∧ ∀ sig, x.1 ≠ .ok (.signed sig)) ∨
      ∃ sig S μ, x.1 = .ok (.signed sig) ∧ x.2.task = none ∧ b.task = some (S, μ) ∧ verifyMu ml65 real used (bytes g.pk.val) μ sig = some true := by
    intro answers x h
    unfold Board.round at h
    split at h
    · rename_i S μ f ht _
      split at h
      · exact (roundCut_sound h).imp id fun ⟨sig, a, c, d⟩ => ⟨sig, S, μ, a, c, ht, d⟩
      obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
      have s := reads_sound hz
      split at h
      · cases h; exact .inl ⟨(close_stays ..).1.trans s.1, nofun⟩
      · exact .inl ⟨(steps_stays h).1.trans s.1, (steps_stays h).2⟩
      · cases h; exact .inr ⟨_, S, μ, rfl, rfl, ht, s.2 _ _ _ _ rfl rfl⟩
      · cases h; exact .inl ⟨(resume_stays ..).1.trans ((ends_stays ..).1.trans s.1), (resume_stays ..).2⟩
    · cases h; exact .inl ⟨rfl, nofun⟩
  refine ⟨fun answers sig b' h => ?_, fun answers x h => (key answers x h).imp (·.1) fun ⟨_, _, _, _, k, _⟩ => k, (resume_stays ..).1,
    abandon_stays .., (resume_stays ..).2, fun S ctx M => ?_⟩
  · rcases key _ _ h with ⟨-, k⟩ | ⟨_, S', μ, ⟨⟩, k1, k2, k3⟩
    · exact absurd rfl (k sig)
    · refine ⟨k1, fun S ctx M hc e => ?_⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (k2.symm.trans e))
      rw [Fips204.verify, if_neg (by omega), Fips204.verifyInternal, ← hg.tr]
      exact congrArg (some <$> ·) k3
  · unfold Board.begin
    split_ifs
    · exact ⟨nofun, .inl rfl⟩
    · exact ⟨(resume_stays ..).2, .inr ⟨by omega, (resume_stays ..).1⟩⟩
    · exact ⟨nofun, .inl rfl⟩

end Refine.Frazil.Desk.Proof
