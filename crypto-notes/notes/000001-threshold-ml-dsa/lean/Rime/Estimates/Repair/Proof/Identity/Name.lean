import Rime.Estimates.Repair.Proof.Identity.Base
import Rime.Estimates.Repair.Proof.Identity.NameTie
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shell
open Rime.Identity (hedged)
set_option linter.unusedSectionVars false
variable [Spares]
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z}
theorem aside_tied {c : Call T} (h : Aside c) {s t : St T} (e : Tied g s t) {F F' : c.Reply × St T → ENNReal}
    (hF : ∀ r s t, Tied g s t → F (r, s) ≤ F' (r, t)) :
    avg (fixed g (read call named c s)) F ≤ avg (fixed g (read call early c t)) F' := by
  have o : c.isOra = false := by cases c <;> first | rfl | exact h.elim
  obtain ⟨l, P, rfl⟩ := e
  simp only [read, o, Bool.false_eq_true, if_false]
  rw [via_named _ (step_quiet h _), via_early _ (step_quiet h _), step_swap h, fixed_map, avg_map]
  refine avg_le_avg fun r hr => hF _ _ _ ?_
  have := leaves_fixed g (step_keeps h t) r hr
  exact ⟨this ▸ l, P, by rw [this]⟩
theorem host_tied (c : Call T) {s t : St T} (e : Tied g s t) {F F' : c.Reply × St T → ENNReal}
    (hF : ∀ r s t, Tied g s t → F (r, s) ≤ F' (r, t)) :
    avg (fixed g (host call named c s)) F ≤ avg (fixed g (host call early c t)) F' := by
  have stay (y : c.Reply) {s t : St T} (e : Tied g s t) :
      avg (fixed g (pure (y, s) : Low T _)) F ≤ avg (fixed g (pure (y, t) : Low T _)) F' := by
    rw [fixed_pure, fixed_pure, avg_pure, avg_pure]; exact hF _ _ _ e
  cases c with
  | ora z => exact stay _ e
  | name p => rw [host_read _ _ (.name p) nofun, host_read _ _ (.name p) nofun]; exact aside_tied (c := .name p) trivial e hF
  | recover i r => rw [host_read _ _ (.recover i r) nofun, host_read _ _ (.recover i r) nofun]; exact aside_tied (c := .recover i r) trivial e hF
  | request n l x => rw [host_read _ _ (.request n l x) nofun, host_read _ _ (.request n l x) nofun]; exact aside_tied (c := .request n l x) trivial e hF
  | spare n o q => rw [host_read _ _ (.spare n o q) nofun, host_read _ _ (.spare n o q) nofun]; exact aside_tied (c := .spare n o q) trivial e hF
  | adopt r q l => rw [host_read _ _ (.adopt r q l) nofun, host_read _ _ (.adopt r q l) nofun]; exact aside_tied (c := .adopt r q l) trivial e hF
  | away j x =>
    cases x with
    | ack gid y =>
      rw [host_ack, host_ack, fixed_bind, fixed_bind, avg_bind, avg_bind]
      exact avg_le_avg fun y _ => aside_tied (c := .away j (.ack gid y)) trivial e hF
    | round U k n ee y =>
      rw [host_round, host_round, fixed_bind, fixed_bind, avg_bind, avg_bind]
      exact avg_le_avg fun y _ => aside_tied (c := .away j (.round U k n ee y)) trivial e hF
    | certify z U pub n sc tl y =>
      rw [host_close, host_close, fixed_bind, fixed_bind, avg_bind, avg_bind]
      exact avg_le_avg fun y _ => aside_tied (c := .away j (.certify z U pub n sc tl y)) trivial e hF
    | reopen z U pub n b sg =>
      rw [host_reopen, host_reopen]
      exact aside_tied (c := .away j (.reopen z U pub n b sg)) trivial e hF
    | run z r => exact stay none e
  | start i =>
    obtain ⟨l, P, rfl⟩ := e
    rw [host_read _ _ (.start i) nofun, host_read _ _ (.start i) nofun]
    have may : May i (swap (tie g t.1.1.runs) P t) ↔ May i t := by simp only [May, swap, tie_length, tie_countP]
    simp only [read, Call.isOra, Bool.false_eq_true, if_false, step_start, slot, may]
    rw [show (swap (tie g t.1.1.runs) P t).1.1.description = t.1.1.description from rfl,
      show (swap (tie g t.1.1.runs) P t).1.1.runs.length = t.1.1.runs.length from tie_length _]
    cases t.1.1.description with
    | none => exact stay none ⟨l, P, rfl⟩
    | some p =>
      simp only [Option.elim_some]
      split_ifs with h
      exacts [started_tied P h p hF, stay none ⟨l, P, rfl⟩]
  | step m r =>
    obtain ⟨l, P, rfl⟩ := e
    rw [host_read _ _ (.step m r) nofun, host_read _ _ (.step m r) nofun]
    simp only [read, Call.isOra, Bool.false_eq_true, if_false, step_step, slot, brought_tie]
    rw [show (swap (tie g t.1.1.runs) P t).1.2.forged = t.1.2.forged from rfl]
    split_ifs
    · exact stay none ⟨l, P, rfl⟩
    rw [Hop.via_bind, Hop.via_bind, via_named _ (quiet_brought ..), via_early _ (quiet_brought ..), fixed_bind, fixed_bind, avg_bind, avg_bind]
    refine avg_le_avg fun b _ => ?_
    rw [show spot (swap (tie g t.1.1.runs) P t).1 b = spot t.1 b from rfl]
    cases spot t.1 b with
    | some f => exact stay none ⟨l, P, rfl⟩
    | none =>
      rw [show (swap (tie g t.1.1.runs) P t).1.1.description = t.1.1.description from rfl,
        show (swap (tie g t.1.1.runs) P t).1.1.runs[m]? = _ from tie_get _ m]
      rcases hp : t.1.1.description with _ | p
      · exact stay none ⟨l, P, rfl⟩
      rcases hi : t.1.1.runs[m]? with _ | ⟨i, _ | a⟩
      · exact stay none ⟨l, P, rfl⟩
      · exact stay none ⟨l, P, rfl⟩
      obtain ⟨a₁, a₂⟩ := stepped_tied (g := g) l P (List.getElem?_eq_some_iff.1 hi).1 p i a r
      show avg (fixed g ((stepped ..).via _)) F ≤ avg (fixed g ((stepped ..).via _)) F'
      rw [fixed_eval g (noDraw_via (noDraw_stepped _ _ _ _ _ _) (noDraw_named _)), fixed_eval g (noDraw_via (noDraw_stepped _ _ _ _ _ _) (noDraw_early _)),
        avg_pure, avg_pure]
      exact (hF _ _ _ a₂).trans_eq (congrArg F' (Prod.ext a₁ rfl))
theorem names : Names := fun G T C' ld w i A v N fit _ _ => by
  have := countable_below fit.count
  refine on_le (Shell.law T) Tied (fun g F F' h => ?_) (fun g x s t F F' e h => host_tied x e h) (fun g a s t e => ?_) A
  · rw [opening, fixed_map, avg_map, avg_map]
    exact avg_le_avg fun x _ => h _ _ _ ⟨Nat.zero_le _, [], rfl⟩
  · obtain ⟨-, P, rfl⟩ := e; exact le_rfl
end Rime.Estimates.Repair.Still.Identity
