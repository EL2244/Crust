import NunatakCores.Proof.Late.Code
/-! # Over cells that are drawn late, an attempt is drawn when it is settled or spoiled -/
noncomputable section
namespace NunatakCores.Late
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {α : Type} (key : Key)

/-- The item may still be shown. -/
def Live (s : Seen p) (y : Item p) : Prop := s.hold y = .free ∨ ∃ a, s.hold y = .held a
theorem live_of_takes {s : Seen p} {y : Item p} (h : s.Takes y) : Live s y := h.imp_right fun ⟨a, e, _⟩ => ⟨a, e⟩
/-- The attempt waits for its settling or its spoil. -/
def Waits (s : Seen p) (a : Name) : Prop := (s.tries a).chal = none ∧ s.hold (.nonce (s.tries a).plan.nonce) = .held a

/-- The cells follow the record and the outcomes. -/
structure Follows (s : Seen p) (u : Unit × Cells p) (O : Name → Outcome) : Prop where
  nonces : ∀ n, Live s (.nonce n) → u.2 (.inl (.nonce n)) = (s.births n).again.map asNonce
  cores : ∀ b, Live s (.block b) → u.2 (.inl (.block b)) = (newCore (s.named b)).map asCore
  waits : ∀ a, Waits s a → u.2 (.inr a) = behindCells key.1.2 (s.tries a).setting (s.tries a).own
  settled : ∀ a c, (s.tries a).chal = some c →
    ∃ x, u.2 (.inr a) = .pure x ∧ O a = x.outcome key.2 (s.tries a).setting (s.tries a).round c

variable {key}
/-- A mark that ends items keeps the relation, also if a cell that serves no more changes. -/
theorem Follows.mark {s : Seen p} {c c' : Cells p} {O : Name → Outcome} (f : Follows key s ((), c) O) (P : Item p → Prop) {h : Hold}
    (h1 : h ≠ .free) (h2 : ∀ a, h ≠ .held a) (items : ∀ y, ¬ P y → c' (.inl y) = c (.inl y))
    (tries : ∀ a, (s.tries a).chal ≠ none ∨ ¬ P (.nonce (s.tries a).plan.nonce) ∧ s.hold (.nonce (s.tries a).plan.nonce) = .held a →
      c' (.inr a) = c (.inr a)) : Follows key (s.mark P h) ((), c') O := by
  have live (y : Item p) (l : Live (s.mark P h) y) : ¬ P y ∧ Live s y := by
    by_cases e : P y
    · simp [Live, Seen.mark, e, h1, h2] at l
    · exact ⟨e, by simpa [Live, Seen.mark, e] using l⟩
  refine ⟨fun n l => ?_, fun b l => ?_, fun a l => ?_, fun a ch e => ?_⟩
  · exact (items _ (live _ l).1).trans (f.nonces n (live _ l).2)
  · exact (items _ (live _ l).1).trans (f.cores b (live _ l).2)
  · have n := (live _ (.inr ⟨a, l.2⟩)).1
    have l2 : s.hold (.nonce (s.tries a).plan.nonce) = .held a := (if_neg n).symm.trans l.2
    exact (tries a (.inr ⟨n, l2⟩)).trans (f.waits a ⟨l.1, l2⟩)
  · obtain ⟨x, e1, e2⟩ := f.settled a ch e
    exact ⟨x, (tries a (.inl (by rw [show (s.tries a).chal = some ch from e]; simp))).trans e1, e2⟩

theorem lazy_le (Q : ℕ) (g : Bytes → Out) (key : Key) (D : Caller p α) {F : α × Seen p → ℝ≥0∞} (one : ∀ r, F r ≤ 1) :
    value Q (onStore (fun _ => True) (code g key)) blank D F ≤ value Q (lateAns g key) (fun _ => (0, none)) D F := by
  refine value_le' (Rel := Follows key) ?_ ⟨fun _ l => by simp [Live] at l, fun _ l => by simp [Live] at l,
    fun _ l => by simp [Waits] at l, fun _ _ l => by simp at l⟩ D one
  rintro x s ⟨⟨⟩, c⟩ O w h rel
  rw [onStore_code]
  cases x with
  | key =>
    rw [show run _ (code g key .key s ()) c = .pure (key.pub, (), c) from PMF.pure_map _ _]
    exact .pure ⟨rfl, rel⟩
  | nonce n v rest =>
    rw [code, run_sets_late, lateAns]
    refine coupled_both _ _ _ fun y _ => ⟨rfl, fun n' l => ?_, fun b l => ?_, fun a l => ?_, fun a ch e => ?_⟩
    · by_cases e : n' = n
      · subst e; simp [Seen.note]
      · simpa [Seen.note, e] using rel.nonces n' (by simpa [Live, Seen.note, Seen.mark, e] using l)
    · simpa [Seen.note, Seen.mark] using rel.cores b (by simpa [Live, Seen.note, Seen.mark] using l)
    · refine Eq.trans (by simp) (rel.waits a ⟨l.1, ?_⟩)
      have := l.2
      simp only [Seen.note, Seen.mark] at this
      split_ifs at this
      exact this
    · simpa [Seen.note, Seen.mark] using rel.settled a ch e
  | block b v =>
    rw [code, run_sets_late, lateAns, PMF.pure_map]
    refine .pure ⟨rfl, fun n' l => ?_, fun b' l => ?_, fun a l => ?_, fun a ch e => ?_⟩
    · simpa [Seen.note, Seen.mark] using rel.nonces n' (by simpa [Live, Seen.note, Seen.mark] using l)
    · by_cases e : b' = b
      · subst e; simp [Seen.note]
      · simpa [Seen.note, e] using rel.cores b' (by simpa [Live, Seen.note, Seen.mark, e] using l)
    · exact Eq.trans (by simp) (rel.waits a ⟨l.1, by simpa [Seen.note, Seen.mark] using l.2⟩)
    · simpa [Seen.note, Seen.mark] using rel.settled a ch e
  | enter a π R =>
    rw [code, run_sets_late, lateAns, PMF.map_comp]
    have live (o) (y : Item p) (l : Live (s.note (.enter a π R) o) y) : Live s y := by
      by_cases e : π.Names y
      · exact live_of_takes (h.2.2 y e)
      · simpa [Live, Seen.note, Seen.mark, e] using l
    refine coupled_both _ _ _ fun d _ => ⟨by simp only [comp_def], fun n l => ?_, fun b l => ?_, fun a' l => ?_, fun a' ch e => ?_⟩
    · simpa [Seen.note, Seen.mark] using rel.nonces n (live _ _ l)
    · simpa [Seen.note, Seen.mark] using rel.cores b (live _ _ l)
    · by_cases e : a' = a
      · subst e; simp [Seen.note]
      · have l1 : (s.tries a').chal = none := by simpa [Seen.note, e] using l.1
        have l2 := l.2
        simp only [Seen.note, Seen.mark, update_of_ne e] at l2
        split_ifs at l2
        · exact absurd (Hold.held.inj l2).symm e
        · simpa [Seen.note, e] using rel.waits a' ⟨l1, l2⟩
    · by_cases e' : a' = a
      · subst e'; simp [Seen.note] at e
      · simpa [Seen.note, e'] using rel.settled a' ch (by simpa [Seen.note, e'] using e)
  | showNonce n =>
    rw [code, run_reads_map _ _ (rel.nonces n (live_of_takes h)), lateAns]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, rel.mark _ nofun nofun (fun y e => update_of_ne (by simpa using e) ..)
      fun a _ => update_of_ne (by simp) ..⟩
  | showBlock b =>
    rw [code, run_reads_map _ _ (rel.cores b (live_of_takes h)), lateAns]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, rel.mark _ nofun nofun (fun y e => update_of_ne (by simpa using e) ..)
      fun a _ => update_of_ne (by simp) ..⟩
  | spoil a =>
    rw [code, run_reads_map _ _ ((rel.waits a ⟨h.1, h.2 _ (.inl rfl)⟩).trans (PMF.map_id _).symm), lateAns]
    refine coupled_both _ _ _ fun x _ => ⟨rfl, rel.mark _ nofun nofun (fun y e => update_of_ne (by simp) ..) fun a' e => update_of_ne ?_ ..⟩
    rintro ⟨⟩
    exact e.elim (· h.1) fun e => e.1 (.inl rfl)
  | settle a msg ρ =>
    obtain ⟨own, e⟩ := Option.ne_none_iff_exists'.1 h.1
    have cell : c (.inr a) = ((s.tries a).setting.real key.1.2 ((s.tries a).own.getD 0)).map id := by
      rw [PMF.map_id]; exact (rel.waits a ⟨h.2.1, h.2.2.1 _ (.inl rfl)⟩).trans (by rw [e]; rfl)
    rw [code, run_reads_map _ _ cell, lateAns]
    refine coupled_both _ _ _ fun x _ => ⟨by simp only [id], fun n l => ?_, fun b l => ?_, fun a' l => ?_, fun a' ch e => ?_⟩
    · simpa [Seen.note] using rel.nonces n l
    · simpa [Seen.note] using rel.cores b l
    · by_cases e : a' = a
      · subst e; simp [Waits, Seen.note] at l
      · simpa [Seen.note, e] using rel.waits a' (by simpa [Waits, Seen.note, e] using l)
    · by_cases e' : a' = a
      · subst e'
        obtain rfl : chalOf g key.pub.pk msg (x.top (s.tries a').setting ρ) = ch := by simpa [Seen.note] using e
        exact ⟨x, by simp, by simp [Seen.note]⟩
      · simpa [Seen.note, e'] using rel.settled a' ch (by simpa [Seen.note, e'] using e)
  | low a b ch =>
    obtain ⟨c₀, e⟩ := Option.ne_none_iff_exists'.1 h.1
    obtain ⟨x, e1, e2⟩ := rel.settled a c₀ e
    have : opening (s.tries a) ch (O a).1.2.1 = opening (s.tries a) ch (x.low key.2 (s.tries a).round.J ch) := by
      unfold opening
      split_ifs with t
      · obtain rfl : c₀ = ch := Option.some.inj (e.symm.trans t)
        rw [e2]; rfl
      · rfl
    rw [code, run_reads_pure _ _ e1, lateAns, this, PMF.map_comp]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, rel.mark _ nofun nofun (fun _ _ => rfl) fun _ _ => rfl⟩
  | resp a ch =>
    obtain ⟨c₀, e⟩ := Option.ne_none_iff_exists'.1 h.1
    obtain ⟨x, e1, e2⟩ := rel.settled a c₀ e
    have : opening (s.tries a) ch (O a).1.2.2 = opening (s.tries a) ch (x.resp key.2 ch) := by
      unfold opening
      split_ifs with t
      · obtain rfl : c₀ = ch := Option.some.inj (e.symm.trans t)
        rw [e2]; rfl
      · rfl
    rw [code, run_reads_pure _ _ e1, lateAns, this]
    exact coupled_both _ _ _ fun x _ => ⟨rfl, rel.mark _ nofun nofun (fun _ _ => rfl) fun _ _ => rfl⟩
  | release a =>
    obtain ⟨c₀, e, -⟩ := h
    obtain ⟨x, e1, e2⟩ := rel.settled a c₀ e
    rw [code, run_reads_pure _ _ e1, lateAns, PMF.pure_map, e2, e]
    exact .pure ⟨rfl, rel⟩
end NunatakCores.Late
