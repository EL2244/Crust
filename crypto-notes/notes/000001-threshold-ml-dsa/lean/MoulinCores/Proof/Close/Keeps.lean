import MoulinCores.Proof.Close.Sound

/-! # The lazy host keeps its invariant -/
noncomputable section
namespace MoulinCores.Close
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {N : Counts} {ball : Seed → Out} {k : Public} {u : Lazy p}

theorem Lazy.fill_settled {a : Name} (h : a ∈ u.seen.settled) (w : High) : u.fill a w = u.arc a := funext fun _ => if_pos (.inl h)
/-- A slot of an attempt that has read all its blocks is not opened again. -/
theorem no_slot {s : Seen p} {a : Name} {c c' : Chal} {slots : Finset p.Slot} (h : s.ReadAll a c) (hx : s.Allows N (.low a slots c')) :
    slots = ∅ := eq_empty_of_forall_notMem fun b hb => by simpa [hx.2.2 b hb] using h.2.2 b
theorem plan_start {s : Seen p} {a b : Name} (π : Plan p) (h : b ≠ a) : (s.note (.start a π) ()).plan b = s.plan b := by
  simp [Seen.note, Seen.plan, h]

theorem Sound.plain (h : Sound N u) {x : Ask p} (hx : u.seen.Allows N x) (hs : ∀ a msg, x ≠ .settle a msg) :
    ∀ r ∈ (u.plain k x).support, Sound N r.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have hc := h.counted.note hx y
  cases x with
  | settle a msg => exact absurd rfl (hs a msg)
  | key | check => exact h
  | nonce | kit | block | spoilDither | mask | top | enter => exact ⟨hc, h.count, h.agreed, h.shown⟩
  | verdict a v => exact ⟨hc, h.count, h.agreed, fun b hb => ⟨(h.shown b hb).1, .inr (h.shown b hb).2⟩⟩
  | truth a v =>
    have hy : y = _ := (PMF.mem_support_pure_iff _ _).1 hy
    by_cases t : y
    · refine ⟨hc, by simpa [Seen.note, t] using h.count, fun b v' hb => ?_, by simpa [Seen.note, t, Seen.plan] using h.shown⟩
      simp only [Seen.note, t, if_true] at hb ⊢
      by_cases e : b = a
      · subst e
        simp only [update_self, Option.some.injEq] at hb
        subst hb
        rw [hy] at t
        exact ⟨hx.1, t.1, t.2.1⟩
      · exact h.agreed b v' (by simpa [e] using hb)
    · simpa [Seen.note, t] using h
  | start a π =>
    have ne {b} (hb : u.seen.turn b ≠ none) : b ≠ a := fun e => (h.counted.rounded b hb).1 (e ▸ hx.1)
    refine ⟨hc, h.count, fun b v hb => ?_, fun b hb => ?_⟩
    · have := h.agreed b v hb
      refine ⟨⟨this.1.1, this.1.2.1, fun l => ?_⟩, this.2⟩
      rw [plan_start π (ne (h.counted.settled this.1.1))]; exact this.1.2.2 l
    · have := h.shown b hb
      exact ⟨this.1, by rw [plan_start π (ne this.1)]; exact this.2⟩
  | round a J υ v =>
    refine ⟨hc, h.count, h.agreed, fun b hb => ⟨?_, (h.shown b hb).2⟩⟩
    by_cases e : b = a
    · simp [Seen.note, e]
    · simpa [Seen.note, e] using (h.shown b hb).1
  | spoilBlock b =>
    refine ⟨hc, h.count, fun a v ha => ?_, h.shown⟩
    have := h.agreed a v ha
    refine ⟨⟨this.1.1, this.1.2.1, fun l => ?_⟩, this.2⟩
    have e : ((u.seen.plan a).born l, l) ≠ b := fun e => by simpa [← e, this.1.2.2 l] using hx.2
    exact (update_of_ne e ..).trans (this.1.2.2 l)
  | low a slots c =>
    refine ⟨hc, h.count, fun b v hb => ?_, h.shown⟩
    have := h.agreed b v hb
    refine ⟨⟨this.1.1, this.1.2.1, fun l => ?_⟩, this.2.1, ?_⟩
    · refine (if_neg fun e => ?_).trans (this.1.2.2 l)
      have h1 := hx.2.2 l e.1
      have h2 := this.1.2.2 l
      rw [← show (u.seen.plan b).born l = (u.seen.plan a).born l from e.2, h2] at h1
      cases h1
    · by_cases e : b = a
      · subst e
        simp [Seen.note, no_slot this.1 hx, this.2.2]
      · simpa [Seen.note, e] using this.2.2

theorem Sound.keeps (x : Ask p) (u : Lazy p) (h : Sound N u) : ∀ r ∈ (lazy N ball k x u).support, Sound N r.2 := by
  intro r hr
  unfold lazy at hr
  split_ifs at hr with hx
  swap
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
  cases x with
  | key => rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨h.counted, h.count, h.agreed, h.shown⟩
  | top a slots =>
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨h.counted.note hx (0 : High), h.count, fun b v hb => ?_, h.shown⟩
    have := h.agreed b v hb
    refine ⟨this.1, ?_, this.2.2⟩
    by_cases e : b = a
    · subst e; simp [Lazy.fill_settled this.1.1, this.2.1]
    · simpa [e] using this.2.1
  | settle a msg =>
    obtain ⟨w, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨h.counted.note hx (0 : High), ?_, fun b v hb => ?_, h.shown⟩
    · show u.count + 1 = (insert a u.seen.settled).ncard
      rw [Set.ncard_insert_of_notMem hx.2.1 (h.counted.finite.subset (h.counted.settled.trans h.counted.turns)), h.count]
    · have := h.agreed b v hb
      have e : b ≠ a := fun e => hx.2.1 (e ▸ this.1.1)
      exact ⟨⟨.inr this.1.1, this.1.2⟩, by simpa [e] using this.2.1, this.2.2⟩
  | verdict a v =>
    dsimp only at hr
    split_ifs at hr
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨h.counted.note hx y, h.count, h.agreed, fun b hb => ?_⟩
      by_cases e : b = a
      · subst e; exact ⟨h.counted.settled (h.agreed b v hx.1).1.1, .inl rfl⟩
      · have := h.shown b (by simpa [e] using hb)
        exact ⟨this.1, .inr this.2⟩
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
  | _ => exact h.plain hx (by simp) r hr

end MoulinCores.Close
