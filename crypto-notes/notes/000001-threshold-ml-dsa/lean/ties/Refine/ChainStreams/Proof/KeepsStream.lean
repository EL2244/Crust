import Refine.ChainStreams.Proof.Maps
/-! # The steps of one stream keep it good -/
namespace Refine.ChainStreams.Spec
open Common (Bytes)
variable {B : ℕ}

theorem Stream.fresh_good (order most : ℕ) (h : most ≤ B) : ({ ({} : Stream) with order, most } : Stream).Good B :=
  ⟨h, by simp, by simp, by simp, by simp [Rises], by simp⟩

/-- The parts of a request. -/
theorem Stream.ask_some {s s' : Stream} {now room again room' again' : ℕ} {a : Asked}
    (e : s.ask now room again = some (s', a, room', again')) : ∃ place count twice g,
    place = s.upTo.getD s.held.length ∧
    count = (if s.most - place ≤ room then max (chunks (s.most - place)) 1 else room / chunk) ∧ count ≠ 0 ∧ twice ≤ count ∧
    (g = s.again ∨ g = (place + twice * chunk, s.asked)) ∧
    s' = { s with upTo := some (place + count * chunk), asked := max s.asked (place + count * chunk), again := g,
                   sent := (if s.asked = 0 then now else s.sent.1, now), since := now,
                   leave := if 0 < twice then now else s.leave, yields := false } ∧
    a = ⟨place, count, twice⟩ ∧ room' = room - min (s.most - place) (count * chunk) ∧ again' ≤ again := by
  unfold Stream.ask at e
  dsimp only at e
  generalize hp : s.upTo.getD s.held.length = place at e
  generalize hc : (if s.most - place ≤ room then max (chunks (s.most - place)) 1 else room / chunk) = count at e
  by_cases c0 : count = 0
  · simp [c0] at e
  rw [if_neg c0] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  refine ⟨place, count, _, _, rfl, hc.symm, c0, ?_, ?_, e1.symm, e2.symm, e3.symm, ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> simp
  · rw [← e4]; split_ifs <;> omega

theorem Stream.ask_good {s s' : Stream} {now room again room' again' : ℕ} {a : Asked} (h : s.Good B) (hw : s.waiting)
    (hr : room ≤ 255 * chunk) (e : s.ask now room again = some (s', a, room', again')) :
    s'.Good B ∧ a.place ≤ B ∧ a.count ≤ 255 ∧ a.again ≤ a.count ∧ room' ≤ room ∧ again' ≤ again ∧
      s'.flying + room' ≤ s.flying + room ∧ s'.upTo.isSome ∧
      s'.order = s.order ∧ s'.most = s.most ∧ s'.held = s.held ∧ s'.ahead = s.ahead ∧ s'.done = s.done := by
  obtain ⟨place, count, twice, g, hp, hc, c0, ht, hg, rfl, rfl, rfl, ha⟩ := Stream.ask_some e
  obtain ⟨h1, ⟨h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, h9, ⟨h10, h11⟩, h12⟩ := h
  have hd : s.done = false := by simp [Stream.waiting] at hw; exact hw.1
  have hplace : chunk ∣ place ∧ place ≤ B ∧ s.held.length ≤ place ∧
      min (place + count * chunk) s.most - s.held.length ≤ s.flying + min (s.most - place) (count * chunk) := by
    cases hu : s.upTo with
    | none => simp only [hu, Option.getD_none] at hp; subst hp; exact ⟨h2, h3, le_rfl, by omega⟩
    | some u =>
      simp only [hu, Option.getD_some] at hp; subst hp
      have := h9 place (by simp [hu])
      have hl : place < s.most := by simp [Stream.waiting, hu] at hw; exact hw.2
      refine ⟨this.1, by omega, by omega, ?_⟩
      simp only [Stream.flying, hu]; omega
  obtain ⟨p1, p2, p3, p4⟩ := hplace
  have hcount : count ≤ 255 ∧ min (s.most - place) (count * chunk) ≤ room := by
    split_ifs at hc with c
    · exact ⟨hc ▸ max_le (by have := c.trans hr; unfold chunks chunk at *; omega) (by omega), (Nat.min_le_left ..).trans c⟩
    · exact ⟨hc ▸ Nat.div_le_of_le_mul (hr.trans_eq (Nat.mul_comm ..)), (Nat.min_le_right ..).trans (hc ▸ Nat.div_mul_le_self ..)⟩
  simp only [chunk] at *
  refine ⟨⟨h1, ⟨h2, h3, by dsimp only; omega⟩, ⟨?_, by simp only [chunk]; omega, ?_, ?_⟩, ?_, ⟨h10, fun x hx => ?_⟩, ?_⟩,
    p2, hcount.1, ht, by omega, ha, ?_, by trivial, by trivial, by trivial, by trivial, by trivial, by trivial⟩
  · simp only [chunk]; omega
  · rcases hg with rfl | rfl <;> dsimp only <;> omega
  · rcases hg with rfl | rfl <;> dsimp only <;> omega
  · intro e he
    simp only [Option.mem_def, Option.some.injEq] at he
    subst he; simp only [chunk]; omega
  · have := h11 x hx
    simp only [chunk]; omega
  · simp [hd]
  · simp only [Stream.flying] at p4 ⊢; omega

theorem Stream.ask_isSome (s : Stream) {now room : ℕ} (hr : chunk ≤ room) (again : ℕ) : (s.ask now room again).isSome := by
  unfold Stream.ask
  dsimp only
  rw [if_neg]
  · rfl
  · simp only [chunk] at hr ⊢; split_ifs <;> omega

/-- What holds between the taking of a chunk and the judgement on it. -/
structure Stream.Mid (B : ℕ) (s : Stream) : Prop where
  most : s.most ≤ B
  held : chunk ∣ s.held.length ∧ s.held.length ≤ B ∧ s.held.length ≤ s.asked
  asked : chunk ∣ s.asked ∧ s.asked ≤ B + 255 * chunk ∧ s.again.1 ≤ s.asked ∧ s.again.2 ≤ s.asked
  upTo : ∀ e ∈ s.upTo, chunk ∣ e ∧ e ≤ s.asked
  ahead : s.done = false → Rises s.ahead ∧ ∀ x ∈ s.ahead,
    chunk ∣ x.1 ∧ s.held.length < x.1 ∧ x.1 < s.asked ∧ x.2.2.length ≤ chunk ∧ x.1 + x.2.2.length ≤ B
  done : s.done → s.held = []

theorem Stream.Good.mid {s : Stream} (h : s.Good B) : s.Mid B :=
  ⟨h.most, h.held, h.asked, fun e he => ⟨(h.upTo e he).1, (h.upTo e he).2.2⟩, fun _ => h.ahead, fun d => (h.done d).1⟩

theorem Stream.judge_same (s : Stream) (marked : Bool × Bool) (total place : ℕ) :
    (s.judge marked total place).1.order = s.order ∧ (s.judge marked total place).1.most = s.most ∧
      (s.judge marked total place).1.held = s.held ∧ (s.judge marked total place).1.done = s.done ∧
      ∀ x ∈ (s.judge marked total place).1.ahead, x ∈ s.ahead := by
  unfold Stream.judge; split_ifs <;> simp

theorem Stream.judge_good {s : Stream} (h : s.Mid B) (marked : Bool × Bool) (total place : ℕ) :
    (s.judge marked total place).1.Good B ∧ (s.judge marked total place).2 ≤ B + 255 * chunk ∧
      (s.judge marked total place).1.flying ≤ (if s.done then 0 else s.flying) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold Stream.judge
  by_cases hd : s.done
  · rw [if_pos hd]
    exact ⟨⟨h1, h2, h3, by simp, by simp [Rises], fun _ => ⟨h6 hd, rfl, rfl⟩⟩, by simp only [chunk]; omega, by simp [Stream.flying]⟩
  have hd' : s.done = false := by simpa using hd
  rw [if_neg hd]
  split_ifs
  · refine ⟨⟨h1, h2, h3, by simp, h5 hd', fun d => absurd d hd⟩, ?_, by simp [Stream.flying]⟩
    dsimp only
    cases ha : s.ahead with
    | nil => simp only [List.head?_nil, Option.map_none, Option.getD_none]; omega
    | cons x l =>
      have := (h5 hd').2 x (by simp [ha])
      simp only [List.head?_cons, Option.map_some, Option.getD_some]; omega
  · refine ⟨⟨h1, h2, h3, fun e he => ?_, h5 hd', fun d => absurd d hd⟩, by simp only [chunk]; omega, ?_⟩
    · simp only [Option.mem_def, Option.filter_eq_some_iff, decide_eq_true_eq] at he
      exact ⟨(h4 e he.1).1, he.2, (h4 e he.1).2⟩
    · cases hu : s.upTo with
      | none => simp [Stream.flying]
      | some u => by_cases c : s.held.length < u <;> simp [Stream.flying, hu, Option.filter, c]

theorem Stream.append_same (total : ℕ) (bytes : Bytes) (ahead : List (ℕ × ℕ × Bytes)) (s : Stream) :
    (s.append total bytes ahead).1.order = s.order ∧ (s.append total bytes ahead).1.most = s.most ∧
      (s.append total bytes ahead).1.upTo = s.upTo ∧ (s.append total bytes ahead).1.asked = s.asked ∧
      (s.append total bytes ahead).1.again = s.again ∧ (∀ x ∈ (s.append total bytes ahead).1.ahead, x ∈ ahead) ∧
      ((s.append total bytes ahead).2.isSome → (s.append total bytes ahead).1.done) := by
  induction ahead generalizing s total bytes with
  | nil => unfold Stream.append; dsimp only; split_ifs <;> simp
  | cons x later ih =>
    obtain ⟨place, total', bytes'⟩ := x
    unfold Stream.append; dsimp only
    split_ifs
    · simp
    · simp
    · have := ih total' bytes' { s with held := s.held ++ bytes, misses := 0 }
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1,
        fun y hy => List.mem_cons_of_mem _ (this.2.2.2.2.2.1 y hy), this.2.2.2.2.2.2⟩
    · simp

theorem Stream.append_mid (total : ℕ) (bytes : Bytes) (ahead : List (ℕ × ℕ × Bytes)) (s : Stream)
    (h : ({ s with ahead } : Stream).Mid B) (hd : s.done = false) (hp : s.held.length < s.asked) (hb : bytes.length ≤ chunk) :
    (s.append total bytes ahead).1.Mid B ∧ (∀ w ∈ (s.append total bytes ahead).2, w.length ≤ B) ∧
      ((s.append total bytes ahead).1.done = false → s.held.length ≤ (s.append total bytes ahead).1.held.length) := by
  induction ahead generalizing s total bytes with
  | nil =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    dsimp only at h1 h2 h3 h4 h5 h6
    unfold Stream.append; dsimp only
    split_ifs with c1 c2
    · exact ⟨⟨h1, by simp, h3, h4, by simp, by simp⟩, by simp, by simp⟩
    · refine ⟨⟨h1, by simp, h3, h4, by simp, by simp⟩, fun w hw => ?_, by simp⟩
      simp only [Option.mem_def, Option.some.injEq] at hw; subst hw; omega
    · simp only [List.length_append, chunk] at *
      exact ⟨⟨h1, by simp only [List.length_append, chunk]; omega, h3, h4, by simp [Rises], by simp [hd]⟩, by simp, by simp⟩
  | cons x later ih =>
    obtain ⟨place, total', bytes'⟩ := x
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    dsimp only at h1 h2 h3 h4 h5 h6
    have h7 := h5 hd
    have h8 := h7.2 (place, total', bytes') (by simp)
    unfold Stream.append; dsimp only
    split_ifs with c1 c2 c3
    · exact ⟨⟨h1, by simp, h3, h4, by simp, by simp⟩, by simp, by simp⟩
    · refine ⟨⟨h1, by simp, h3, h4, by simp, by simp⟩, fun w hw => ?_, by simp⟩
      simp only [Option.mem_def, Option.some.injEq] at hw; subst hw; omega
    · have := ih total' bytes' { s with held := s.held ++ bytes, misses := 0 }
        ⟨h1, by simp only [List.length_append, chunk] at *; omega, h3, h4, fun _ => ⟨h7.1.tail, fun y hy => ?_⟩, by simp [hd]⟩
        hd (by dsimp only at h8 ⊢; omega) h8.2.2.2.1
      · refine ⟨this.1, this.2.1, fun d => le_trans ?_ (this.2.2 d)⟩
        simp
      · have a := h7.2 y (List.mem_cons_of_mem _ hy)
        have b := h7.1.head y hy
        dsimp only at b ⊢
        exact ⟨a.1, by omega, a.2.2⟩
    · refine ⟨⟨h1, by simp only [List.length_append, chunk] at *; omega, h3, h4, fun _ => ⟨h7.1, fun y hy => ?_⟩, by simp [hd]⟩,
        by simp, by simp⟩
      have a := h7.2 y hy
      refine ⟨a.1, ?_, a.2.2⟩
      have b : place ≤ y.1 := by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact le_rfl
        · exact le_of_lt (h7.1.head y hy)
      simp only [List.length_append, chunk] at *
      omega

/-- The stream after a chunk and before the judgement, with the whole piece. -/
def Stream.placed (s : Stream) (total place : ℕ) (bytes : Bytes) : Stream × Option Bytes :=
  if place = s.held.length then s.append total bytes s.ahead
  else if s.held.length < place ∧ chunk ∣ place ∧ place + bytes.length ≤ s.most then
    ({ s with ahead := put s.ahead place (total, bytes) }, none)
  else (s, none)
theorem Stream.take_eq (s : Stream) (marked : Bool × Bool) (total place : ℕ) (bytes : Bytes) : s.take marked total place bytes =
    (((s.placed total place bytes).1.judge marked total place).1, ((s.placed total place bytes).1.judge marked total place).2,
      (s.placed total place bytes).2) := rfl

theorem Stream.placed_mid {s : Stream} (h : s.Good B) (hd : s.done = false) (total place : ℕ) (bytes : Bytes)
    (hp : place < s.asked) (hb : bytes.length ≤ chunk) :
    (s.placed total place bytes).1.Mid B ∧ (∀ w ∈ (s.placed total place bytes).2, w.length ≤ B) ∧
      ((s.placed total place bytes).1.done = false → (s.placed total place bytes).1.flying ≤ s.flying) := by
  unfold Stream.placed
  split_ifs with c1 c2
  · have a := Stream.append_mid total bytes s.ahead s h.mid hd (c1 ▸ hp) hb
    have b := Stream.append_same total bytes s.ahead s
    refine ⟨a.1, a.2.1, fun d => ?_⟩
    have := a.2.2 d
    simp only [Stream.flying, b.2.1, b.2.2.1]
    split <;> omega
  · refine ⟨⟨h.most, h.held, h.asked, h.mid.upTo, fun _ => ⟨h.ahead.1.put _ _, fun x hx => ?_⟩, h.mid.done⟩, by simp,
      fun _ => le_rfl⟩
    rcases mem_put.1 hx with rfl | ⟨hx, -⟩
    · have := h.most
      exact ⟨c2.2.1, c2.1, hp, hb, by dsimp only; omega⟩
    · exact h.ahead.2 x hx
  · exact ⟨h.mid, by simp, fun _ => le_rfl⟩

theorem Stream.take_good {s : Stream} (h : s.Good B) (hd : s.done = false) (marked : Bool × Bool) (total place : ℕ) (bytes : Bytes)
    (hp : place < s.asked) (hb : bytes.length ≤ chunk) :
    (s.take marked total place bytes).1.Good B ∧ (s.take marked total place bytes).2.1 ≤ B + 255 * chunk ∧
      (s.take marked total place bytes).1.flying ≤ s.flying ∧ ∀ w ∈ (s.take marked total place bytes).2.2, w.length ≤ B := by
  have a := Stream.placed_mid h hd total place bytes hp hb
  have b := Stream.judge_good a.1 marked total place
  rw [Stream.take_eq]
  refine ⟨b.1, b.2.1, le_trans b.2.2 ?_, a.2.1⟩
  split_ifs with c
  · exact Nat.zero_le _
  · exact a.2.2 (by simpa using c)

/-! ## The tick from which a stream waits bears on nothing else -/
def Stream.at (s : Stream) (t : ℕ) : Stream := { s with since := t }
theorem Stream.renew_eq (s : Stream) (first now : ℕ) : s.renew first now = s.at (if first ≤ s.sent.2 then now else s.since) := by
  unfold Stream.renew; split_ifs <;> rfl
theorem Stream.Good.at {s : Stream} (h : s.Good B) (t : ℕ) : (s.at t).Good B := ⟨h.most, h.held, h.asked, h.upTo, h.ahead, h.done⟩
theorem Stream.Good.renew {s : Stream} (h : s.Good B) (first now : ℕ) : (s.renew first now).Good B := s.renew_eq .. ▸ h.at _
theorem ite_both {α β : Type} {c : Prop} {i j : Decidable c} (f : α → β) {a b : α} {a' b' : β} (h : c → a' = f a)
    (h' : ¬ c → b' = f b) : @ite _ c i a' b' = f (@ite _ c j a b) := by
  by_cases d : c
  · rw [if_pos d, if_pos d, h d]
  · rw [if_neg d, if_neg d, h' d]
theorem Stream.append_at (total : ℕ) (bytes : Bytes) (ahead : List (ℕ × ℕ × Bytes)) (s : Stream) (t : ℕ) :
    (s.at t).append total bytes ahead = ((s.append total bytes ahead).1.at t, (s.append total bytes ahead).2) := by
  induction ahead generalizing s total bytes with
  | nil =>
    unfold Stream.append
    exact ite_both (fun r : Stream × Option Bytes => (r.1.at t, r.2)) (fun _ => rfl) fun _ =>
      ite_both (fun r : Stream × Option Bytes => (r.1.at t, r.2)) (fun _ => rfl) fun _ => rfl
  | cons x later ih =>
    obtain ⟨place, total', bytes'⟩ := x
    unfold Stream.append
    exact ite_both (fun r : Stream × Option Bytes => (r.1.at t, r.2)) (fun _ => rfl) fun _ =>
      ite_both (fun r : Stream × Option Bytes => (r.1.at t, r.2)) (fun _ => rfl) fun _ =>
        ite_both (fun r : Stream × Option Bytes => (r.1.at t, r.2))
          (fun _ => ih total' bytes' { s with held := s.held ++ bytes, misses := 0 }) fun _ => rfl
theorem Stream.judge_at (s : Stream) (how : Bool × Bool) (total place t : ℕ) :
    (s.at t).judge how total place = ((s.judge how total place).1.at t, (s.judge how total place).2) := by
  unfold Stream.judge
  exact ite_both (fun r : Stream × ℕ => (r.1.at t, r.2)) (fun _ => rfl) fun _ =>
    ite_both (c := s.Lost how total place) (fun r : Stream × ℕ => (r.1.at t, r.2)) (fun _ => rfl) fun _ => rfl
theorem Stream.take_at (s : Stream) (how : Bool × Bool) (total place : ℕ) (bytes : Bytes) (t : ℕ) :
    (s.at t).take how total place bytes = ((s.take how total place bytes).1.at t, (s.take how total place bytes).2) := by
  have : (s.at t).placed total place bytes = ((s.placed total place bytes).1.at t, (s.placed total place bytes).2) := by
    unfold Stream.placed
    exact ite_both (fun r : Stream × Option Bytes => (r.1.at t, r.2)) (fun _ => Stream.append_at ..) fun _ =>
      ite_both (fun r : Stream × Option Bytes => (r.1.at t, r.2)) (fun _ => rfl) fun _ => rfl
  rw [Stream.take_eq, Stream.take_eq, this, Stream.judge_at]

end Refine.ChainStreams.Spec
