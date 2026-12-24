import MoulinCores.Proof.Close.Defs

/-! # The invariants of the record and of the lazy host -/
noncomputable section
namespace MoulinCores.Close
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {N : Counts} {s : Seen p}

theorem Counted.start : Counted N ({} : Seen p) := ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
theorem Counted.note (h : Counted N s) {x : Ask p} (hx : s.Allows N x) (r : x.Reply) : Counted N (s.note x r) := by
  cases x with
  | key | check => exact h
  | nonce | kit | block | spoilDither | mask | verdict => exact ⟨h.finite, h.card, h.cap, h.wide, h.rounded, h.fresh⟩
  | truth a v => simp only [Seen.note]; split_ifs; exacts [⟨h.finite, h.card, h.cap, h.wide, h.rounded, h.fresh⟩, h]
  | start a π =>
    obtain ⟨h0, h1, -, -, h2, -⟩ := hx
    have e : {b | update s.plans a (some π) b ≠ none} = insert a {b | s.plans b ≠ none} := by
      ext b; by_cases hb : b = a <;> simp [hb]
    refine ⟨?_, ?_, h1, fun b π' hb => ?_, fun b hb => ?_, h.fresh⟩
    · show {b | update s.plans a (some π) b ≠ none}.Finite
      rw [e]; exact h.finite.insert a
    · show {b | update s.plans a (some π) b ≠ none}.ncard = s.tries + 1
      rw [e, Set.ncard_insert_of_notMem (by simp [h0]) h.finite, h.card]
    · by_cases hb' : b = a
      · subst hb'; simp only [Seen.note, update_self, Option.some.injEq] at hb; exact hb ▸ h2
      · exact h.wide b π' (by simpa [Seen.note, hb'] using hb)
    · have := h.rounded b hb
      have hb' : b ≠ a := fun e => this.1 (e ▸ h0)
      simpa [Seen.note, Seen.plan, hb'] using this
  | enter a j R u =>
    refine ⟨h.finite, h.card, h.cap, h.wide, fun b hb => ?_, h.fresh⟩
    have := h.rounded b hb
    have hb' : b ≠ a := fun e => hx.2 (by subst e; rw [this.2]; exact hx.1)
    simpa [Seen.note, Seen.plan, hb'] using this
  | round a J υ v =>
    refine ⟨h.finite, h.card, h.cap, h.wide, fun b hb => ?_, fun b hb => ?_⟩
    · by_cases hb' : b = a
      · subst hb'; exact ⟨hx.1, hx.2.1⟩
      · exact h.rounded b (by simpa [Seen.note, hb'] using hb)
    · by_cases hb' : b = a
      · simp [Seen.note, hb'] at hb
      · exact h.fresh b (by simpa [Seen.note, hb'] using hb)
  | spoilBlock b =>
    refine ⟨h.finite, h.card, h.cap, h.wide, h.rounded, fun a ha => ⟨(h.fresh a ha).1, (h.fresh a ha).2.1, fun b' c => ?_⟩⟩
    by_cases hb : b' = b
    · simp [Seen.note, hb]
    · simpa [Seen.note, hb] using (h.fresh a ha).2.2 b' c
  | top a slots =>
    refine ⟨h.finite, h.card, h.cap, h.wide, h.rounded, fun b hb => ?_⟩
    have hb' : b ≠ a := fun e => hx.1 (e ▸ hb)
    simpa [Seen.note, hb'] using h.fresh b hb
  | settle a msg =>
    refine ⟨h.finite, h.card, h.cap, h.wide, h.rounded, fun b hb => ?_⟩
    have hb' : b ≠ a := fun e => hx.1.1 (e ▸ hb)
    simpa [Seen.note, hb'] using h.fresh b hb
  | low a slots c =>
    refine ⟨h.finite, h.card, h.cap, h.wide, h.rounded, fun b hb => ⟨(h.fresh b hb).1, (h.fresh b hb).2.1, fun b' c' => ?_⟩⟩
    have hb' : a ≠ b := fun e => hx.1.1 (e ▸ hb)
    simp only [Seen.note]
    split_ifs
    · simp [hb']
    · exact (h.fresh b hb).2.2 b' c'
theorem Counted.turns (h : Counted N s) : {a | s.turn a ≠ none} ⊆ {a | s.plans a ≠ none} := fun a ha => (h.rounded a ha).1
theorem Counted.settled (h : Counted N s) : s.settled ⊆ {a | s.turn a ≠ none} := fun a ha e => (h.fresh a e).2.1 ha
/-- A set of started attempts that misses one of them has fewer members than the cap. -/
theorem Counted.lt (h : Counted N s) {S : Set Name} (hS : S ⊆ {a | s.plans a ≠ none}) {a : Name} (ha : s.plans a ≠ none) (ha' : a ∉ S) :
    S.ncard < N.tries :=
  ((Set.ncard_lt_ncard ⟨hS, fun e => ha' (e ha)⟩ h.finite).trans_eq h.card).trans_le h.cap

variable {ball : Seed → Out} {k : Public} {u : Lazy p}
theorem Sound.start : Sound N ({} : Lazy p) := ⟨.start, by simp, by simp, by simp⟩

end MoulinCores.Close
