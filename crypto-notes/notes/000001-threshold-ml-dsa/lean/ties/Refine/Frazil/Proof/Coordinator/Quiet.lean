import Refine.Frazil.Proof.Coordinator.Verifies
import Refine.Frazil.Proof.Coordinator.Tools
/-! # What the reading of answers leaves as it is -/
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
variable {g : Group} {b : Board} {S : ℕ} {μ : Bytes}

/-- A call has changed the counts alone, refuses nothing as used, and keeps coin, positions and keys that are due. -/
def Quiet {α : Type} (b : Board) (f : Live) (x : Move (α × Live)) : Prop := x.2 = { b with counts := x.2.counts } ∧ x.1 ≠ .error .Used ∧
  ∀ y f', x.1 = .ok (y, f') → f'.coin = f.coin ∧ f'.positions = f.positions ∧ f'.due = f.due
def Listed' (b : Board) (f : Live) : Prop := ∀ x ∈ f.positions, (b.kept x.1).isSome
theorem opens_quiet {f bodies x} (hk : Listed' b f) (hi : f.opened < f.positions.length) (h : b.opens g S μ f bodies = some x) :
    Quiet b f x ∧ ∀ f', x.1 = .ok (none, f') → f'.opened = f.opened + 1 := by
  unfold Board.opens at h
  dsimp only at h
  split at h
  · rename_i e
    have := hk _ (List.getElem_mem hi)
    rw [getElem!_pos f.positions _ hi] at e
    exact absurd this (by rw [show b.kept _ = none from e]; nofun)
  · obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 h
    split
    · exact ⟨⟨rfl, nofun, nofun⟩, nofun⟩
    · split
      · exact ⟨⟨rfl, nofun, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩, by rintro _ ⟨⟩; rfl⟩
      · exact ⟨⟨rfl, nofun, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩, nofun⟩
theorem opensAll_quiet {answers n i f x} (hk : Listed' b f) (hi : f.opened + n ≤ f.positions.length)
    (h : Board.opensAll g S μ answers n i f b = some x) : Quiet b f x := by
  induction n generalizing i f b with
  | zero => cases h; exact ⟨rfl, nofun, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, o⟩ := opens_quiet hk (by omega) hz
    split at h
    · obtain ⟨e1, e2, e3⟩ := q.2.2 _ _ rfl
      have e := q.1
      dsimp only at e
      have := ih (by rw [Listed', e2, e]; exact hk) (by rw [o _ rfl, e2]; omega) h
      exact ⟨by rw [this.1, e], this.2.1, fun y f' k => ⟨(this.2.2 y f' k).1.trans e1, (this.2.2 y f' k).2.1.trans e2, (this.2.2 y f' k).2.2.trans e3⟩⟩
    · cases h; exact q
theorem reads_quiet {f answers x} (hk : Listed' b f) (hf : FitLive g.profile f) (h : b.reads g S μ f answers = some x) : Quiet b f x := by
  unfold Board.reads at h
  dsimp only at h
  split_ifs at h
  · cases h; exact ⟨rfl, nofun, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩
  · split at h
    · cases h; exact ⟨rfl, nofun, nofun⟩
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      have := opensAll_quiet (by exact hk) (by have := hf.order; unfold Live.bodies; dsimp only; split_ifs <;> [omega; (have := this.2.2.2 ‹_›; omega)]) hz
      split
      · exact ⟨this.1, fun k => this.2.1 (by cases k; rfl), nofun⟩
      · exact ⟨this.1, nofun, by rintro _ _ ⟨⟩; exact this.2.2 _ _ rfl⟩
      · cases maskedSums answers _ _
        · exact ⟨this.1, nofun, nofun⟩
        · exact ⟨this.1, nofun, by rintro _ _ ⟨⟩; exact this.2.2 _ _ rfl⟩
  · cases h; exact ⟨rfl, nofun, nofun⟩
theorem opensHead_quiet {f bodies x} (hk : Listed' b f) (hi : f.opened < f.positions.length) (h : b.opensHead g S f bodies = some x) :
    Quiet b f x ∧ ∀ f', x.1 = .ok (none, f') → f'.opened = f.opened + 1 := by
  unfold Board.opensHead at h
  dsimp only at h
  split at h
  · rename_i e
    have := hk _ (List.getElem_mem hi)
    rw [getElem!_pos f.positions _ hi] at e
    exact absurd this (by rw [show b.kept _ = none from e]; nofun)
  · obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 h
    split
    · exact ⟨⟨rfl, nofun, nofun⟩, nofun⟩
    · split
      · exact ⟨⟨rfl, nofun, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩, nofun⟩
      · exact ⟨⟨rfl, nofun, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩, by rintro _ ⟨⟩; rfl⟩
theorem opensHeads_quiet {answers n i f x} (hk : Listed' b f) (hi : f.opened + n ≤ f.positions.length)
    (h : Board.opensHeads g S answers n i f b = some x) : Quiet b f x := by
  induction n generalizing i f b with
  | zero => cases h; exact ⟨rfl, nofun, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, o⟩ := opensHead_quiet hk (by omega) hz
    split at h
    · obtain ⟨e1, e2, e3⟩ := q.2.2 _ _ rfl
      have e := q.1
      dsimp only at e
      have := ih (by rw [Listed', e2, e]; exact hk) (by rw [o _ rfl, e2]; omega) h
      exact ⟨by rw [this.1, e], this.2.1, fun y f' k => ⟨(this.2.2 y f' k).1.trans e1, (this.2.2 y f' k).2.1.trans e2, (this.2.2 y f' k).2.2.trans e3⟩⟩
    · cases h; exact q
theorem readsHeads_quiet {f answers x} (hk : Listed' b f) (hf : FitLive g.profile f) (h : b.readsHeads g S f answers = some x) : Quiet b f x := by
  unfold Board.readsHeads at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, nofun, nofun⟩
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    have := opensHeads_quiet (by exact hk) (by have := hf.order; unfold Live.bodies; dsimp only; split_ifs <;> [omega; (have := this.2.2.2 ‹_›; omega)]) hz
    split
    · exact ⟨this.1, fun k => this.2.1 (by cases k; rfl), nofun⟩
    · exact ⟨this.1, nofun, by rintro _ _ ⟨⟩; exact this.2.2 _ _ rfl⟩
    · cases maskedSums answers _ _
      · exact ⟨this.1, nofun, nofun⟩
      · exact ⟨this.1, nofun, by rintro _ _ ⟨⟩; exact this.2.2 _ _ rfl⟩
theorem readsRests_ok {f answers} (hk : Listed' b f) (hf : FitDue g.profile f) : ∃ y, b.readsRests g S μ f answers = .ok y := by
  have hi : f.opened - 1 < f.positions.length := by have := hf.order; split at this <;> omega
  obtain ⟨h, e⟩ := Option.isSome_iff_exists.1 (hk _ (List.getElem_mem hi))
  unfold Board.readsRests
  dsimp only
  rw [getElem!_pos f.positions _ hi, e]
  exact ⟨_, rfl⟩
/-- The end of a list on the board with other debts. -/
def Ended (g : Group) (b : Board) (f : Live) (c : Board) : Prop :=
  ∃ counts owed f' k, c = Board.ends g { b with counts, owed, run := none } f' k ∧ f'.coin = f.coin ∧ f'.positions = f.positions
theorem close_ended (b : Board) (f f' : Live) (counts) (a : f'.coin = f.coin) (c : f'.positions = f.positions) :
    Ended g b f (Board.close g { b with counts, run := none } f') := by
  unfold Board.close; split <;> exact ⟨counts, _, f', _, rfl, a, c⟩
/-- A round keeps the list in work, ends it, or ends it and resumes. It refuses nothing as used before it resumes. -/
theorem round_ends {answers x} (hf : FitBoard g.profile b) (hk : ∀ f ∈ b.run, Listed' b f) (e : b.round g answers = some x) :
    x = (.error .Order, b) ∨ ∃ f ∈ b.run, (∃ c, Ended g b f c ∧ (x = c.resume g ∨ x.1 ≠ .error .Used ∧ (x.2 = c ∨ x.2 = { c with task := none }))) ∨
      x.1 ≠ .error .Used ∧ ∃ counts owed f', x.2 = { b with counts, owed, run := some f' } ∧ f'.coin = f.coin ∧ f'.positions = f.positions := by
  unfold Board.round at e
  split at e
  swap
  · cases e; exact .inl rfl
  rename_i S μ f _ hr
  have fit := fit_cases (hf.run f hr).2
  have hk : Listed' { b with run := none } f := hk f hr
  refine .inr ⟨f, hr, ?_⟩
  have steps (counts f' reply) (a : f'.coin = f.coin) (c : f'.positions = f.positions) (e : Board.steps g { b with counts, run := none } S μ f' reply = some x) :
      (∃ c, Ended g b f c ∧ (x = c.resume g ∨ x.1 ≠ .error .Used ∧ (x.2 = c ∨ x.2 = { c with task := none }))) ∨
      x.1 ≠ .error .Used ∧ ∃ counts owed f', x.2 = { b with counts, owed, run := some f' } ∧ f'.coin = f.coin ∧ f'.positions = f.positions := by
    obtain ⟨found, -, e⟩ := Option.bind_eq_some_iff.1 e
    dsimp only at e
    split at e <;> cases e
    · refine .inl ⟨_, ?_, .inl rfl⟩
      exact close_ended b f _ counts a c
    · exact .inr ⟨nofun, counts, _, _, rfl, a, c⟩
  split at e
  · unfold Board.roundCut at e
    split at e
    · cases e; exact .inl ⟨_, close_ended b f f _ rfl rfl, .inr ⟨nofun, .inl rfl⟩⟩
    split at e
    · obtain ⟨⟨r, b'⟩, hz, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨q1, q2, q3⟩ := readsHeads_quiet hk (fit.2.1 ‹_›) hz
      dsimp only at q1 q2 q3
      rw [q1] at e
      rcases r with _ | ⟨_ | _, f'⟩ <;> dsimp only at e
      · cases e; exact .inl ⟨_, close_ended b f f _ rfl rfl, .inr ⟨fun k => q2 (by cases k; rfl), .inl rfl⟩⟩
      · exact steps _ f' _ (q3 _ _ rfl).1 (q3 _ _ rfl).2.1 e
      · cases e; exact .inr ⟨nofun, _, _, _, rfl, (q3 _ _ rfl).1, (q3 _ _ rfl).2.1⟩
    · obtain ⟨y, ey⟩ := readsRests_ok (S := S) (μ := μ) (answers := answers) hk (fit.2.2.1 ‹_›)
      rw [ey] at e
      cases y <;> cases e
      · exact .inl ⟨_, ⟨_, _, f, _, rfl, rfl, rfl⟩, .inl rfl⟩
      · exact .inl ⟨_, ⟨_, _, f, _, rfl, rfl, rfl⟩, .inr ⟨nofun, .inr rfl⟩⟩
  · obtain ⟨⟨r, b'⟩, hz, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨q1, q2, q3⟩ := reads_quiet hk (fit.2.1 (fit.2.2.2 ‹_›)) hz
    dsimp only at q1 q2 q3
    rw [q1] at e
    rcases r with _ | ⟨_ | ⟨keys, _ | _⟩, f'⟩ <;> dsimp only at e
    · cases e; exact .inl ⟨_, close_ended b f f _ rfl rfl, .inr ⟨fun k => q2 (by cases k; rfl), .inl rfl⟩⟩
    · exact steps _ f' _ (q3 _ _ rfl).1 (q3 _ _ rfl).2.1 e
    · cases e; exact .inl ⟨_, ⟨_, _, f', _, rfl, (q3 _ _ rfl).1, (q3 _ _ rfl).2.1⟩, .inl rfl⟩
    · cases e; exact .inl ⟨_, ⟨_, _, f', _, rfl, (q3 _ _ rfl).1, (q3 _ _ rfl).2.1⟩, .inr ⟨nofun, .inr rfl⟩⟩

end Refine.Frazil.Desk.Proof
