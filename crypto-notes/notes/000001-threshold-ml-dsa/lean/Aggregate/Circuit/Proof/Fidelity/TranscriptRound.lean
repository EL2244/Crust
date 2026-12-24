import Aggregate.Circuit.Statement.Fidelity.TranscriptMeaning

open Finset Classical

namespace Aggregate.Iop.Fidelity.Transcript

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {salt : ℕ → K} {tag : K}

structure Inv (X : Model K R) (iv : List K) (m : Mach K) : Prop where
  pend : m.pend.length ≤ 16
  cap : m.cap = cv X iv m.log
  small : ∀ r ∈ m.log, ∀ b ∈ r, b.length ≤ 16
  fresh : m.called = false → m.log = [] ∧ m.drawn = false
  last : m.called = true → ∃ b o rest, m.log = (b :: o) :: rest ∧ m.msg = b ∧
    m.icap = enter X (cv X iv rest) o ∧ m.j ≤ 31 ∧ m.sq ≤ 7 ∧
    m.buf = (if m.j = 0 then bufOut X b m.icap else counted X b m.icap m.j) ∧
    (m.drawn = false → m.j = 0 ∧ m.sq = 0 ∧ b ≠ [])

theorem Inv.call {iv : List K} {m : Mach K} (h : Inv X iv m) :
    (m.call X).cap = cv X iv (m.call X).log ∧ (∀ r ∈ (m.call X).log, ∀ b ∈ r, b.length ≤ 16) ∧
    ∃ o, (m.call X).log = (m.pend :: o) :: m.ended ∧ m.cap = enter X (cv X iv m.ended) o ∧
      (m.pend :: o).reverse.flatten = m.since := by
  have hc := h.cap
  have hp := h.pend
  have hs := h.small
  by_cases hd : m.drawn = true
  · simp only [Mach.call, Mach.ended, Mach.since, hd, if_true]
    exact ⟨by simp [cv, enter, hc], by simpa using ⟨hp, hs⟩, [], rfl, hc, by simp⟩
  · simp only [Mach.call, Mach.ended, Mach.since, hd]
    rcases hl : m.log with _ | ⟨r, rest⟩ <;> rw [hl] at hc hs
    · exact ⟨by simp [cv, enter, hc], by simpa using hp, [], rfl, hc, by simp⟩
    · refine ⟨by simp [cv, enter, hc], ?_, r, rfl, hc, by simp⟩
      simpa using ⟨⟨hp, hs r (by simp)⟩, fun a ha => hs a (by simp [ha])⟩

theorem Inv.call' {iv : List K} {m : Mach K} (h : Inv X iv m) (hp : m.pend ≠ []) :
    Inv X iv (m.call X) := by
  obtain ⟨h1, h2, o, h3, h4, -⟩ := h.call
  exact ⟨by simp [Mach.call], h1, h2, by simp [Mach.call],
    fun _ => ⟨_, o, _, h3, rfl, h4, by simp [Mach.call, hp]⟩⟩

theorem Inv.absorb {iv : List K} {m : Mach K} (h : Inv X iv m) (w : K) : Inv X iv (m.absorb X w) := by
  unfold Mach.absorb
  split_ifs with h16
  · have := h.call' (by rintro e; simp [e] at h16)
    exact ⟨by simp [Mach.call], this.cap, this.small, this.fresh, this.last⟩
  · have := h.pend
    exact ⟨by simp; omega, h.cap, h.small, h.fresh, h.last⟩

theorem read_eq {l : List K} {a n p : ℕ} {s : ℕ → K} (hl : l.length = 7) (h : a + n ≤ 7)
    (hs : ∀ i < n, s (p + i) = l.getD (a + i) 0) : (l.drop a).take n = (List.range' p n).map s :=
  List.ext_getElem (by simp; omega) fun i h1 h2 => by
    have hi : i < n := by simpa using h2
    simp [hs i hi, show a + i < l.length by omega]

theorem Inv.squeeze {iv : List K} {m m' : Mach K} {n : ℕ} {ws : List K} (h : Inv X iv m)
    (hs : m.squeeze X n = some (ws, m')) : Inv X iv m' ∧ ∃ r older p, m'.ended = r :: older ∧
      m'.since = [] ∧ ws = (List.range' p n).map (stream X (cv X iv older) r) ∧
      m'.place = p + n ∧ p % 7 + n ≤ 7 ∧ p + n ≤ 7 * 32 ∧ (∀ b ∈ r, b.length ≤ 16) ∧
      if m.since = [] ∧ m.called then m'.ended = m.ended ∧ m.place ≤ p
      else older = m.ended ∧ r.reverse.flatten = m.since ∧ p = 0 := by
  have l1 : ∀ a b, (bufOut X a b).length = 7 := fun _ _ => by simp [bufOut]
  have l2 : ∀ a b j, (counted X a b j).length = 7 := fun _ _ _ => l1 _ _
  unfold Mach.squeeze at hs
  simp only at hs
  split_ifs at hs with h0 h1 h2 h3
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    obtain ⟨c1, c2, o, c3, c4, c5⟩ := h.call
    refine ⟨⟨by simp [Mach.call], c1, c2, by simp [Mach.call], fun _ => ⟨_, o, _, c3, rfl, c4, ?_⟩⟩,
      m.pend :: o, m.ended, 0, c3, by simp [Mach.since, Mach.call], ?_, by simp [Mach.place, Mach.call],
      by omega, by omega, c2 _ (by simp [c3]), ?_⟩
    · simp [Mach.call, h0.2]
    · refine read_eq (l1 _ _) (by simp [Mach.call, h0.2]) fun i hi => ?_
      have : i < 7 := by omega
      simp [stream, Mach.call, this, ← c4, Nat.mod_eq_of_lt this]
    · rw [if_neg]
      · exact ⟨rfl, c5, rfl⟩
      · rintro ⟨a, b⟩
        rcases h1 with h1 | h1
        · simp [Mach.since] at a; simp [a.2] at h1
        · simp [h1] at b
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    have hc : m.called = true := by simpa using (not_or.1 h1).2
    have hp : m.pend = [] := by simpa using (not_or.1 h1).1
    obtain ⟨b, o, rest, e1, e2, e3, e4, e5, e6, e7⟩ := h.last hc
  · have hd : m.drawn = true := by
      by_contra hd
      have := e7 (by simpa using hd); omega
    refine ⟨⟨h.pend, h.cap, h.small, by simp [hc], fun _ => ⟨b, o, rest, e1, e2, e3, ?_⟩⟩,
      b :: o, rest, 7 * (m.j + 1), e1, by simp [Mach.since, hp], ?_, by simp [Mach.place],
      by omega, by omega, h.small _ (by simp [e1]), ?_⟩
    · simp [e2, h0.2]; omega
    · refine read_eq (l2 _ _ _) (by simp [h0.2]) fun i hi => ?_
      have a1 : ¬ 7 * (m.j + 1) + i < 7 := by omega
      have a2 : (7 * (m.j + 1) + i) / 7 = m.j + 1 := by omega
      have a3 : (7 * (m.j + 1) + i) % 7 = i := by omega
      simp [stream, a1, a2, a3, e2, e3]
    · rw [if_pos ⟨by simp [Mach.since, hd, hp], hc⟩]
      exact ⟨by simp [Mach.ended, hd], by simp only [Mach.place]; omega⟩
  · refine ⟨⟨h.pend, h.cap, h.small, by simp [hc], fun _ => ⟨b, o, rest, e1, e2, e3, e4, ?_, e6, ?_⟩⟩,
      b :: o, rest, 7 * m.j + m.sq, e1, by simp [Mach.since, hp], ?_, by simp [Mach.place]; omega,
      by omega, by omega, h.small _ (by simp [e1]), ?_⟩
    · simp; omega
    · simp
    · refine read_eq (by rw [e6]; split_ifs <;> simp [l1, l2]) (by omega) fun i hi => ?_
      have a1 : 7 * m.j + m.sq + i < 7 ↔ m.j = 0 := by omega
      have a2 : (7 * m.j + m.sq + i) / 7 = m.j := by omega
      have a3 : (7 * m.j + m.sq + i) % 7 = m.sq + i := by omega
      simp only [stream, a1, a2, a3, e6, e3, List.headD_cons, List.tail_cons]
    · by_cases hd : m.drawn = true
      · rw [if_pos ⟨by simp [Mach.since, hd, hp], hc⟩]
        exact ⟨by simp [Mach.ended, hd], le_rfl⟩
      · obtain ⟨a1, a2, a3⟩ := e7 (by simpa using hd)
        rw [if_neg (by simp [Mach.since, hd, e1, a3])]
        simp [Mach.ended, Mach.since, hd, e1, hp, a1, a2]

theorem Reach.inv {m : Mach K} (h : Reach X salt tag m) : Inv X (ivFs X salt tag) m := by
  induction h with
  | init => exact ⟨by simp [Mach.init], rfl, by simp [Mach.init], fun _ => ⟨rfl, rfl⟩, by simp [Mach.init]⟩
  | absorb w _ ih => exact ih.absorb w
  | call _ hp ih => exact ih.call' hp
  | squeeze _ hs ih => exact (ih.squeeze hs).1

theorem Reach.absorbAll {m : Mach K} (h : Reach X salt tag m) (ws : List K) :
    Reach X salt tag (m.absorbAll X ws) := by
  induction ws generalizing m with
  | nil => exact h
  | cons w ws ih => exact ih (h.absorb w)

theorem Reach.block {m : Mach K} (h : Reach X salt tag m) {ws : List K} (hw : ws ≠ []) :
    Reach X salt tag ((m.absorbAll X ws).call X) := by
  refine (h.absorbAll ws).call ?_
  obtain ⟨l, w, rfl⟩ := (List.eq_nil_or_concat' ws).resolve_left hw
  simp [Mach.absorbAll, Mach.absorb]

theorem Reach.foldl {ι : Type} {f : Mach K → ι → Mach K} {l : List ι} {m : Mach K}
    (h : Reach X salt tag m) (hf : ∀ i ∈ l, ∀ m, Reach X salt tag m → Reach X salt tag (f m i)) :
    Reach X salt tag (l.foldl f m) := by
  induction l generalizing m with
  | nil => exact h
  | cons i l ih => exact ih (hf i (by simp) m h) fun j hj => hf j (by simp [hj])

theorem Reach.boundary {m : Mach K} (h : Reach X salt tag m) : Reach X salt tag (m.boundary X) := by
  unfold Mach.boundary
  split_ifs with h0
  · exact h.call (List.length_pos_iff.1 h0)
  · exact h

theorem call_keeps {iv : List K} {m : Mach K} (h : Inv X iv m) :
    (m.call X).ended = m.ended ∧ (m.call X).since = m.since := by
  obtain ⟨-, -, o, h3, -, h5⟩ := h.call
  have d : (m.call X).drawn = false := rfl
  have p : (m.call X).pend = [] := rfl
  exact ⟨by rw [Mach.ended, d, h3]; rfl, by rw [Mach.since, d, h3, p, ← h5]; simp⟩

theorem call_fill (b : List K) (cap : ℕ → K) :
    Fidelity.call X (b ++ List.replicate (16 - b.length) 0) cap = Fidelity.call X b cap := by
  unfold Fidelity.call
  congr 1
  funext i
  split_ifs with h
  · rcases Nat.lt_or_ge i b.length with hi | hi
    · simp [List.getElem?_append_left hi]
    · simp [List.getElem?_append_right hi, hi, List.getElem?_replicate]
      split_ifs <;> rfl
  all_goals rfl

theorem rounds_chain : RoundStmt := by
  intro K R _ _ _ X salt tag
  refine ⟨fun m h => ⟨fun w => ?_, fun _ => call_keeps h.inv, fun e => ?_, h.boundary, fun n w => ?_,
    fun n ws hw => ?_, fun n ws m' hs => (h.inv.squeeze hs).2⟩, fun cap r => ?_⟩
  · have k := call_keeps h.inv
    unfold Mach.absorb
    split_ifs
    · exact ⟨k.1, by rw [← k.2]; simp [Mach.since]⟩
    · exact ⟨rfl, by simp [Mach.since]⟩
  · unfold Mach.element
    split_ifs with h0
    · exact (h.call (by rintro e; simp [e] at h0)).absorbAll e
    · exact h.absorbAll e
  · refine h.boundary.foldl fun l _ m hm => hm.foldl fun b hb m hm => hm.block ?_
    have := List.mem_range.1 hb
    rw [← List.length_pos_iff, List.length_map, List.length_range']; omega
  · refine h.boundary.foldl fun b hb m hm => hm.block ?_
    have := List.mem_range.1 hb
    rw [← List.length_pos_iff, List.length_take, List.length_drop]; omega
  · intro fill
    have e : ∀ r : List (List K), enter X cap (r.map fill) = enter X cap r := fun r => by
      induction r with
      | nil => rfl
      | cons b r ih => simp only [List.map_cons, enter, ih, capOut, fill, call_fill]
    refine ⟨e r, funext fun p => ?_⟩
    rcases r with _ | ⟨b, r⟩
    · rfl
    · simp only [stream, List.map_cons, List.headD_cons, List.tail_cons, e, counted, bufOut, fill, call_fill]

end Aggregate.Iop.Fidelity.Transcript
