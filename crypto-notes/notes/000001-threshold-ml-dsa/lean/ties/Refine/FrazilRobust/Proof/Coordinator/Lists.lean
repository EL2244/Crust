import Refine.FrazilRobust.Proof.Coordinator.Small
/-! # The fields and the counts of a list -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable {g : Group} {r : Run} {c : Course} {n : ℕ} {H : Prop}

/-- All fields at once. -/
structure Reads (r : Run) (c : Course) : Prop where
  tale : tale r.story = c.tale
  mu : bytes r.mu.val = c.mu
  coin : ident r.coin = c.coin
  positions : Desk.pairs r.positions.val = c.positions
  digests : r.digests.val.map (fun x => (bytes x.1.val, ident x.2)) = c.digests
  picks : List.Forall₂ IsChosen r.picks.val c.picks
  voices : List.Forall₂ IsVoice r.signers.val c.voices
  missed : r.missed.val = c.missed
  shown : r.shown.map (fun s => ((nats s.val)[0]!, (nats s.val)[1]!)) = c.shown
  cut : r.cut.val = c.cut
  e : nats r.e.val = c.e
theorem _root_.Refine.FrazilRobust.IsCourse.reads (h : IsCourse r c) : Reads r c := by
  obtain ⟨h1, h2, h3⟩ := h
  constructor <;> first | assumption | rw [h3]
theorem Reads.course (h : Reads r c) : IsCourse r c := ⟨h.picks, h.voices, by obtain ⟨⟩ := h; cases c; simp_all⟩
theorem Reads.signers (h : Reads r c) : r.story.signers.val = c.tale.signers := congrArg Tale.signers h.tale
theorem Reads.d_length (h : Reads r c) : c.tale.d.length = 64 := by
  rw [← h.tale, Tale.d, FrazilRobust.tale, List.getLast?_map]
  cases r.story.steps.val.getLast? <;> simp
/-- What the end of a list reads of it. -/
structure Ends (r : Run) (c : Course) : Prop where
  signers : r.story.signers.val = c.tale.signers
  coin : ident r.coin = c.coin
  positions : Desk.pairs r.positions.val = c.positions
  picks : r.picks.val.length = c.picks.length
  cut : r.cut.val = c.cut
theorem Reads.ends (h : Reads r c) : Ends r c := ⟨h.signers, h.coin, h.positions, h.picks.length_eq, h.cut⟩
theorem _root_.Refine.FrazilRobust.IsCourse.ends (h : IsCourse r c) : Ends r c := h.reads.ends

/-! ## Counts -/
theorem maskedIn_succ (y : Tale) {k} (h : k < y.steps.length) : y.maskedIn (k + 1) = y.maskedIn k + y.steps[k].masked := by
  rw [Tale.maskedIn, take_step _ h, List.map_append, List.sum_append]; simp [Tale.maskedIn]
theorem releasedIn_succ (y : Tale) {k} (h : k < y.steps.length) : y.releasedIn (k + 1) = y.releasedIn k + y.steps[k].released := by
  rw [Tale.releasedIn, take_step _ h, List.map_append, List.sum_append]; simp [Tale.releasedIn]
theorem turn_at {y : Tale} (h : y.InTurn) {k} (hk : k < y.steps.length) :
    y.steps[k].released = y.maskedIn k - y.releasedIn k ∧ 0 < y.steps[k].masked + y.steps[k].released :=
  h (y.steps[k], k) (List.mem_zipIdx_iff_getElem?.2 (by simp))
/-- Each step has released all that was masked before it. -/
theorem turn_counts {y : Tale} (h : y.InTurn) (k) (hk : k ≤ y.steps.length) :
    y.releasedIn k = y.maskedIn (k - 1) ∧ y.maskedIn (k - 1) ≤ y.maskedIn k ∧ k ≤ y.maskedIn k + y.releasedIn k := by
  induction k with
  | zero => simp [Tale.maskedIn, Tale.releasedIn]
  | succ k ih =>
    have := ih (by omega); have := turn_at h (show k < _ by omega)
    rw [maskedIn_succ y (by omega), releasedIn_succ y (by omega), Nat.add_sub_cancel]
    omega
/-- The last step has masked c.masks and released c.bodies positions. -/
theorem last_counts (c : Course) : c.tale.masked = c.tale.maskedIn (c.tale.steps.length - 1) + c.masks ∧
    c.tale.released = c.tale.releasedIn (c.tale.steps.length - 1) + c.bodies := by
  unfold Tale.masked Tale.released Course.masks Course.bodies
  rcases e : c.tale.steps.length with _ | k
  · simp [List.length_eq_zero_iff.1 e, Tale.maskedIn, Tale.releasedIn]
  · rw [List.getLast?_eq_getElem?, e, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega), maskedIn_succ _ (by omega),
      releasedIn_succ _ (by omega)]
    exact ⟨rfl, rfl⟩
theorem _root_.Refine.FrazilRobust.FitCourse.sizes (h : FitCourse g c n H) :
    c.tale.released + c.masks = c.tale.masked ∧ c.bodies ≤ c.tale.released ∧ c.tale.masked ≤ c.positions.length ∧ c.positions.length ≤ 16 ∧
    c.tale.steps.length ≤ 32 ∧ c.tale.numbers.length = c.tale.released ∧ c.tale.hashes.length = c.tale.masked ∧ c.picks.length = c.tale.masked ∧
    c.voices.length = g.profile.t.val ∧ c.all.length = g.profile.t.val ∧ c.tale.seats.length = c.positions.length := by
  have p := h.tale.1
  have := turn_counts p.counts.2.1 _ le_rfl; have := last_counts c
  have := p.counts.2.2.1; have := p.seats.1; have := h.names; have := p.numbers.1; have := p.hashes.1; have := h.picks.1; have := h.voices.1
  have : c.all.length = _ := p.signers.1
  unfold Tale.masked Tale.released at *
  omega
theorem _root_.Refine.FrazilRobust.FitCourse.signers_lt (h : FitCourse g c n H) : c.tale.signers < 2 ^ g.profile.n.val := h.tale.2.2.2
theorem _root_.Refine.FrazilRobust.FitCourse.cut_lt (h : FitCourse g c n H) : c.cut < 2 ^ g.profile.n.val := (or_lt_iff.1 h.picks.2.1).2
/-- The view is public at each height up to the released positions. -/
theorem public_at {y : Tale} {k} (h : y.Public g 0) (hk : k ≤ y.released) : y.Public g k :=
  { h with counts := ⟨h.counts.1, h.counts.2.1, h.counts.2.2.1, hk, h.counts.2.2.2.2⟩ }

end Refine.FrazilRobust.Proof.Bureau
