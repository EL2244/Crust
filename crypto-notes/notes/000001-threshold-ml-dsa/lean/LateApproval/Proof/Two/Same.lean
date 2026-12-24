import LateApproval.Proof.Two.Plan
import LateApproval.Proof.Opens

/-! # Two rounds: the simulator for any form is at most that of the statement -/
noncomputable section
namespace LateApproval.Two
open Common Common.KeyOnly Finset Function Classical Opens
open MoulinTables (Counts Toss Position Spread Blind Use Moves guarded blind)
open MoulinTables.Two
open MoulinCores (bits)
open scoped ENNReal
variable {p : Profile} {N : Counts} {ball : Seed → Out} {k : Public}

/-- The state of the simulator for any form. -/
def Sim.blind (s : Sim p) : Blind (flagged p.form) p.toProfile := ⟨fun a => (s.covers a, s.may a), default, s.ahead, s.plans, s.shifts⟩
/-- The two walks draw alike, show the same values and write at the same points. -/
theorem walk_le (ok : p.Ok) {A : Mat} (hA : Spread A) (l : Listing p) (κ : Toss) {Q : ℕ} (ψ : Sim p × ℕ × Writes × Armed → ℝ≥0∞) (xs : List Position)
    (i live) (s : Sim p) (n W ar) (room : n + xs.length ≤ Q) (φ : Writes × Armed × Blind (flagged p.form) p.toProfile → ℝ≥0∞)
    (h : ∀ w a (t : Sim p), φ (w, a, t.blind) ≤ ψ (t, n + xs.length, W ++ w, ar ++ a)) :
    mean (spareWalk Prod.snd ball A l κ xs i live s.blind) φ ≤ mean (lawWith (fresh ⟨Q, 16, bits 500⟩ ball) (walk A l κ xs i live s) (n, W, ar)) ψ := by
  induction xs generalizing i live s n W ar φ with
  | nil => simpa only [spareWalk, walk, mean_pure', mean_lawWith_pure, List.append_nil, List.length_nil, add_zero] using h [] [] s
  | cons x xs ih =>
    rw [List.length_cons] at room
    rw [spareWalk, walk, mean_lawWith_seq, law_opens ball ok.ranks hA l x _ (show n < Q by omega), mean_bind, mean_bind']
    refine mean_mono _ fun y _ => ?_
    have e : (s.blind.covers x.attempt).2 = s.may x.attempt := rfl
    dsimp only
    rw [e]
    cases arm : (live && s.may x.attempt) <;>
      simp only [Bool.false_eq_true, if_false, if_true, Option.elim_none, Option.elim_some, mean_bind', mean_map, mean_pure', mean_pure,
        mean_lawWith_sample_seq, Option.isSome_none, Option.isSome_some]
    · refine mean_mono _ fun o _ => mean_mono _ fun v _ => mean_mono _ fun b _ => GE.ge.le (ih _ _ _ (n + 1) _ _ (by omega) _ ?_).ge
      refine fun w a t => (h _ _ t).trans_eq ?_
      simp only [List.length_cons, List.append_assoc, List.singleton_append, Nat.add_assoc, Nat.add_comm 1]
    · refine mean_mono _ fun v _ => mean_mono _ fun b _ => GE.ge.le (ih _ _ _ (n + 1) _ _ (by omega) _ ?_).ge
      refine fun w a t => (h _ _ t).trans_eq ?_
      simp only [List.length_cons, List.append_assoc, List.singleton_append, Nat.add_assoc, Nat.add_comm 1]; rfl

variable (N ball k) in
/-- The simulator for any form, with its bits hidden. -/
abbrev hidden := veiled (spare (F := flagged p.form) (p := p.toProfile) Prod.snd N ball k)
theorem hidden_none (x : Use₂ p) : hidden N ball k x none = .pure ((down x (up x).refuse, []), none) := PMF.pure_map ..
/-- A call that the host refuses loses the run. -/
theorem hidden_le {x : Use₂ p} {t} {φ : x.Shown × _ → ℝ≥0∞} {c} (zero : ∀ r, φ (r, none) = 0)
    (h : t.calls < N.calls → (∀ l, up x = .complete l → l.positions.length ≤ 16) →
      mean (spareAnswer Prod.snd ball k (up x) t) (fun r => φ ((down x r.1.1, r.1.2), r.2)) ≤ c) : mean (hidden N ball k x (some t)) φ ≤ c := by
  simp only [veiled, spare, guarded, Common.mean_map']
  split_ifs with g
  · exact h g.1 g.2
  · rw [mean_pure', zero]; exact zero_le
/-- The states agree, and the count of attempts is at most 16 for each call. -/
def Alike (t : Spare (flagged p.form) p.toProfile) (s : Sim p × ℕ × Armed) : Prop := t.sim = s.1.blind ∧ t.armed = s.2.2 ∧ s.2.1 ≤ 16 * t.calls

theorem alike_step (ok : p.Ok) (hA : Spread k.1.2) (x : Ask p) (t) (s : Sim p × ℕ × Armed) (i : Alike t s) (φ : x.Shown × _ → ℝ≥0∞) (ψ : x.Shown × _ → ℝ≥0∞)
    (zero : ∀ r, φ (r, none) = 0) (rel : ∀ r t s, Alike t s → φ (r, some t) ≤ ψ (r, s)) :
    mean (through (hidden N ball k) x (some t)) φ ≤ mean (spared N.caps (ruledSim p N) ball k x s) ψ := by
  obtain ⟨s, n, ar⟩ := s
  obtain ⟨_, c, _⟩ := t
  obtain ⟨rfl, rfl, hn⟩ : _ = s.blind ∧ _ = ar ∧ n ≤ 16 * c := i
  rw [spared_eq (S := ruled p N), mean_map]
  cases x with
  | key | coin =>
    simp only [through, Ask.prog, lawWith_call]
    refine hidden_le zero fun _ _ => ?_
    simp only [up, spareAnswer, blind, Common.mean_map', mean_pure', simulate, mean_lawWith_pure]
    exact rel _ _ _ ⟨rfl, rfl, by show n ≤ 16 * (c + 1); omega⟩
  | attempt a v =>
    simp only [through, Ask.prog, mean_lawWith_call_seq, mean_lawWith_pure]
    refine hidden_le (fun r => by rw [hidden_none, mean_pure, zero]) fun _ _ => ?_
    simp only [up, spareAnswer, blind, Common.mean_map', mean_pure', mean_bind', simulate, mean_lawWith_pure, mean_lawWith_sample_seq]
    refine mean_mono _ fun r _ => mean_mono _ fun b _ => hidden_le (fun _ => zero _) fun _ _ => ?_
    simp only [up, spareAnswer, blind, Common.mean_map', mean_pure']
    refine rel _ _ _ ⟨?_, rfl, by show n ≤ 16 * (c + 1 + 1); omega⟩
    simp only [Sim.blind]
    congr 1
    · funext b; simp only [update_apply]; split_ifs <;> rfl
  | commit a C split =>
    simp only [through, Ask.prog, lawWith_call]
    refine hidden_le zero fun _ _ => ?_
    have r : (split.moves C a).response (flagged p.form).row = split.response C a := by
      simp only [Moves.response, Split.moves, Split.response, add_assoc]
    simp only [up, spareAnswer, r, mean_pure', mean_bind', simulate, mean_lawWith_pure, mean_lawWith_sample_seq, mean_lawWith_seq, law_picked, mean_pure,
      mean_lawWith_sample]
    exact mean_mono _ fun o _ => mean_mono _ fun e _ => mean_mono _ fun z _ => mean_mono _ fun Ω _ =>
      rel _ _ _ ⟨rfl, rfl, by show n ≤ 16 * (c + 1); omega⟩
  | plus κ l i =>
    simp only [through, Ask.prog, lawWith_call]
    refine hidden_le zero fun _ _ => ?_
    simp only [up, spareAnswer, blind, Common.mean_map', simulate, mean_lawWith_map, mean_lawWith_sample]
    exact mean_mono _ fun y _ => rel _ _ _ ⟨rfl, rfl, by show n ≤ 16 * (c + 1); omega⟩
  | complete l =>
    simp only [through, Ask.prog, lawWith_call]
    refine hidden_le zero fun lt len => ?_
    have len := len l rfl
    have lt : c < N.calls := lt
    simp only [up, spareAnswer, mean_bind', simulate, mean_lawWith_sample_seq, List.take_of_length_le len]
    refine mean_mono _ fun κ _ => ?_
    by_cases g : ∃ i, s.shifts (κ, l, i) ≠ none
    · rw [if_pos (show ∃ i, s.blind.shifts (κ, l, i) ≠ none from g), mean_pure', zero]; exact zero_le
    · rw [if_neg (show ¬ ∃ i, s.blind.shifts (κ, l, i) ≠ none from g), if_neg g, Common.mean_map', mean_lawWith_map]
      exact walk_le ok hA l κ _ _ _ _ s n [] _ (by omega) _ fun w a t => rel _ _ _ ⟨rfl, rfl, by show n + _ ≤ 16 * (c + 1); omega⟩
  | answer a ch =>
    simp only [through, Ask.prog, mean_lawWith_call_seq, mean_lawWith_pure]
    refine hidden_le (fun r => by rw [hidden_none, mean_pure, zero]) fun _ _ => ?_
    simp only [up, spareAnswer, blind, Common.mean_map', simulate, mean_lawWith_map, mean_lawWith_sample]
    refine mean_mono _ fun v _ => hidden_le (fun _ => zero _) fun _ _ => ?_
    simp only [up, spareAnswer, blind, Common.mean_map', mean_pure']
    exact rel _ _ _ ⟨rfl, rfl, by show n ≤ 16 * (c + 1 + 1); omega⟩

theorem stepAlike : StepAlike := by
  intro p N ball k D ok hA
  refine le_trans (le_of_eq ?_) (odds_le_of_steps (h := through (hidden N ball k)) Alike (fun x => lawWith_inv (Inv := (· = none)) (fun y s e r hr => ?_) _ rfl)
    (alike_step ok hA) (E := Unwritten) (fun a ⟨_, t, e, _⟩ => nomatch e) (fun a t s i ⟨w, _, e, z⟩ => ⟨w, ?_⟩) D (s := {}) ⟨rfl, rfl, le_rfl⟩)
  · simp only [Run.odds, lawWith_via]; rfl
  · rw [e, hidden_none] at hr; rw [(PMF.mem_support_pure_iff ..).1 hr]
  · cases e; exact i.2.1 ▸ z

end LateApproval.Two
