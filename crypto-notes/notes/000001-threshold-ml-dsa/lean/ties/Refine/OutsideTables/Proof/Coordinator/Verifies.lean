import Refine.OutsideTables.Proof.Coordinator.Keeps
/-! # A given signature verifies -/
noncomputable section
namespace Refine.OutsideTables.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.forms (Both)
open outside_tables.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsChosen residues ceilDiv chunk)
open Fips204 (ml65 real verifyMu)
open Refine.Mldsa (used)
variable {g : Record} {b : Board}

theorem resume_stays (g : Record) (b : Board) : (b.resume g).2.message = b.message ∧ (b.resume g).2.work = b.work ∧ ∀ sig, (b.resume g).1 ≠ .ok (.signed sig) := by
  unfold Board.resume
  split
  · rename_i i _ _ _
    cases b.pools[i]? <;> simp only [Option.elim]
    · simp
    · split <;> simp [Board.inPool]
  · simp
theorem next_cases {f μ out x} (h : b.next g f μ out = some x) : x.2.work = b.work ∧ ((x.2.message = b.message ∧ ∀ sig, x.1 ≠ .ok (.signed sig)) ∨
    ∃ sig, x.1 = .ok (.signed sig) ∧ x.2.message = none ∧ verifyMu ml65 real used (bytes g.group.pk.val) μ sig = some true) := by
  unfold Board.next at h
  split at h
  · obtain ⟨sig, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    cases sig
    · exact ⟨(resume_stays ..).2.1, .inl ⟨(resume_stays ..).1, (resume_stays ..).2.2⟩⟩
    · refine ⟨rfl, .inr ⟨_, rfl, rfl, ?_⟩⟩
      simp only [Board.signatureOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
      obtain ⟨_, -, _, -, _, -, _, -, _, -, e⟩ := hs
      simpa using (Option.filter_eq_some_iff.1 e).2
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, rfl⟩ := h
    split
    · exact ⟨rfl, .inl ⟨rfl, nofun⟩⟩
    · exact ⟨(resume_stays ..).2.1, .inl ⟨(resume_stays ..).1, (resume_stays ..).2.2⟩⟩
theorem round_cases {answers x} (h : b.round g answers = some x) : x.2.work = b.work ∧ ((x.2.message = b.message ∧ ∀ sig, x.1 ≠ .ok (.signed sig)) ∨
    ∃ sig i μ, x.1 = .ok (.signed sig) ∧ x.2.message = none ∧ b.message = some (i, μ) ∧ verifyMu ml65 real used (bytes g.group.pk.val) μ sig = some true) := by
  unfold Board.round at h
  split at h
  · rename_i hm
    dsimp only at h
    split at h
    · cases h; exact ⟨rfl, .inl ⟨rfl, nofun⟩⟩
    · exact ⟨(next_cases h).1, (next_cases h).2.imp id fun ⟨s, a, c, d⟩ => ⟨s, _, _, a, c, hm, d⟩⟩
  · cases h; exact ⟨rfl, .inl ⟨rfl, nofun⟩⟩
theorem abandon_stays (g : Record) (b : Board) : (b.abandon g).message = b.message ∧ (b.abandon g).work = b.work := by
  unfold Board.abandon; cases b.run <;> exact ⟨rfl, rfl⟩
theorem begin_work (S ctx M) : (b.begin g S ctx M).2.work = b.work := by
  unfold Board.begin
  split
  · split
    exacts [rfl, (resume_stays ..).2.1]
  · rfl
theorem verifies : Verifies := fun g b hg => by
  refine ⟨fun answers sig b' h => ?_, fun answers x h => (round_cases h).2.imp (·.1) fun ⟨_, _, _, _, k, _⟩ => k, (resume_stays ..).1,
    (abandon_stays ..).1, (resume_stays ..).2.2, fun S ctx M => ?_⟩
  · rcases (round_cases h).2 with ⟨-, k⟩ | ⟨_, i', μ, ⟨⟩, k1, k2, k3⟩
    · exact absurd rfl (k sig)
    · refine ⟨k1, fun i ctx M hc e => ?_⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (k2.symm.trans e))
      rw [Fips204.verify, if_neg (by omega), Fips204.verifyInternal, ← hg.group.1.tr]
      exact congrArg (some <$> ·) k3
  · unfold Board.begin
    split
    · split
      · exact ⟨nofun, .inl rfl⟩
      · exact ⟨(resume_stays ..).2.2, .inr ⟨by omega, _, ‹_›, (resume_stays ..).1⟩⟩
    · exact ⟨nofun, .inl rfl⟩

end Refine.OutsideTables.Desk.Proof
