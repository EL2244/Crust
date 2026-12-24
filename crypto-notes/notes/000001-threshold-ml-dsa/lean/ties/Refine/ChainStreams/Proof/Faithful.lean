import Refine.ChainStreams.Proof.Lookup
/-! # Whole streams -/
namespace Refine.ChainStreams.Spec
open Common (Bytes)
variable {B : ℕ} {P : Type} [LinearOrder P]

/-- All that the stream holds is cut from d. -/
def Stream.Of (d : Bytes) (s : Stream) : Prop :=
  s.held <+: d ∧ ∀ x ∈ s.ahead, x.2.1 = d.length ∧ x.2.2 = (d.drop x.1).take chunk

theorem Stream.append_of (d : Bytes) (ahead : List (ℕ × ℕ × Bytes)) (s : Stream) (h : s.held <+: d)
    (ha : ∀ x ∈ ahead, x.2.1 = d.length ∧ x.2.2 = (d.drop x.1).take chunk) :
    let r := s.append d.length ((d.drop s.held.length).take chunk) ahead
    r.1.Of d ∧ (∀ w ∈ r.2, w = d) ∧ (d.length ≤ s.most → s.done = false → r.1.done → r.2 = some d) := by
  induction ahead generalizing s with
  | nil =>
    obtain ⟨t, rfl⟩ := h
    have p : s.held ++ t.take chunk <+: s.held ++ t := (List.prefix_append_right_inj _).2 (List.take_prefix ..)
    rw [List.drop_left]
    unfold Stream.append; dsimp only
    split_ifs with c1 c2
    · refine ⟨⟨List.nil_prefix, ha⟩, by simp, fun hm _ _ => ?_⟩
      simp only [List.length_append, List.length_take] at c1 hm; omega
    · have := p.eq_of_length c2
      exact ⟨⟨List.nil_prefix, ha⟩, by simp [this], fun _ _ _ => by rw [this]⟩
    · exact ⟨⟨p, ha⟩, by simp, fun _ hd => by simp [hd]⟩
  | cons x later ih =>
    obtain ⟨place, total', bytes'⟩ := x
    obtain ⟨t, rfl⟩ := h
    have p : s.held ++ t.take chunk <+: s.held ++ t := (List.prefix_append_right_inj _).2 (List.take_prefix ..)
    rw [List.drop_left]
    unfold Stream.append; dsimp only
    split_ifs with c1 c2 c3
    · refine ⟨⟨List.nil_prefix, ha⟩, by simp, fun hm _ _ => ?_⟩
      simp only [List.length_append, List.length_take] at c1 hm; omega
    · have := p.eq_of_length c2
      exact ⟨⟨List.nil_prefix, ha⟩, by simp [this], fun _ _ _ => by rw [this]⟩
    · obtain ⟨e1, e2⟩ := ha (place, total', bytes') (by simp)
      dsimp only at e1 e2
      subst e1 e2 c3
      exact ih { s with held := s.held ++ t.take chunk, misses := 0 } p fun y hy => ha y (List.mem_cons_of_mem _ hy)
    · exact ⟨⟨p, ha⟩, by simp, fun _ hd => by simp [hd]⟩

theorem Stream.take_of {d : Bytes} {s : Stream} (h : s.Of d) (marked : Bool × Bool) (place : ℕ) :
    let r := s.take marked d.length place ((d.drop place).take chunk)
    r.1.Of d ∧ (∀ w ∈ r.2.2, w = d) ∧ (d.length ≤ s.most → s.done = false → r.1.done → r.2.2 = some d) := by
  have a : let r := s.placed d.length place ((d.drop place).take chunk)
      r.1.Of d ∧ (∀ w ∈ r.2, w = d) ∧ (d.length ≤ s.most → s.done = false → r.1.done → r.2 = some d) := by
    unfold Stream.placed
    split_ifs with c1 c2
    · subst c1; exact Stream.append_of d s.ahead s h.1 h.2
    · refine ⟨⟨h.1, fun x hx => ?_⟩, by simp, fun _ hd => by simp [hd]⟩
      rcases mem_put.1 hx with rfl | ⟨hx, -⟩
      exacts [⟨rfl, rfl⟩, h.2 x hx]
    · exact ⟨h, by simp, fun _ hd => by simp [hd]⟩
  have b := Stream.judge_same (s.placed d.length place ((d.drop place).take chunk)).1 marked d.length place
  rw [Stream.take_eq]
  exact ⟨⟨b.2.2.1 ▸ a.1.1, fun x hx => a.1.2 x (b.2.2.2.2 x hx)⟩, a.2.1, fun hm hd c => a.2.2 hm hd (b.2.2.2.1 ▸ c)⟩

theorem Stream.Of.view {d : Bytes} {a b : Stream} (h : b.Of d) (e : a.view = b.view) : a.Of d := by
  obtain ⟨-, e1, e2, -⟩ := Stream.view_eq e
  unfold Stream.Of; rw [e1, e2]; exact h

theorem step_of {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) {p : P} {n : Name} {d : Bytes}
    (hf : x.Feeds p n → x.From d) (hs : ∀ z ∈ s.stream p n, z.Of d) :
    (∀ z ∈ (step s x).1.stream p n, z.Of d) ∧ (x.Feeds p n → ∀ w ∈ (step s x).2.2, w = d) ∧
      ∀ got : Prop, (∀ w, x = .keep w → ∀ y ∈ look w (toLex (p, n)), d.length ≤ y.2) →
        (∀ z ∈ s.stream p n, d.length ≤ z.most ∧ (z.done → got)) → ∀ z ∈ (step s x).1.stream p n,
          d.length ≤ z.most ∧ (z.done → got ∨ (x.Feeds p n ∧ (step s x).2.2 = some d)) := by
  rcases step_view h hx p n with ⟨a, b⟩ | ⟨w, rfl, a⟩ | ⟨q, m, total, place, bytes, z, marked, rfl, a1, a2, a3, a4, a5, a6⟩
  · refine ⟨fun z hz => ?_, fun c => by simp [b c], fun got _ hg z hz => ?_⟩
    · obtain ⟨y, hy, e⟩ := of_view a z hz; exact (hs y hy).view e
    · obtain ⟨y, hy, e⟩ := of_view a z hz
      have e := Stream.view_eq e
      exact ⟨e.1 ▸ (hg y hy).1, fun c => .inl ((hg y hy).2 (e.2.2.2 ▸ c))⟩
  · have key : ∀ z ∈ (step s (.keep w)).1.stream p n, ∃ y ∈ look w (toLex (p, n)),
        z.view = ({ (s.stream p n).getD {} with order := y.1, most := y.2 } : Stream).view := fun z hz => by
      rw [Option.mem_def.1 hz] at a
      cases e : look w (toLex (p, n)) with
      | none => simp [e] at a
      | some y => exact ⟨y, rfl, by simpa [e] using a⟩
    refine ⟨fun z hz => ?_, fun c => c.elim, fun got hw hg z hz => ?_⟩
    · obtain ⟨y, -, e⟩ := key z hz
      refine Stream.Of.view ?_ e
      cases e' : s.stream p n with
      | none => exact ⟨List.nil_prefix, by simp⟩
      | some t => exact hs t e'
    · obtain ⟨y, hy, e⟩ := key z hz
      have e := Stream.view_eq e
      refine ⟨e.1 ▸ hw w rfl y hy, fun c => .inl ?_⟩
      rw [e.2.2.2] at c
      cases e' : s.stream p n with
      | none => simp [e'] at c
      | some t => exact (hg t e').2 (by simpa [e'] using c)
  · obtain ⟨rfl, rfl⟩ : total = d.length ∧ bytes = (d.drop place).take chunk := (hf a1).resolve_left a2
    have t := Stream.take_of (hs z a3) marked place
    have key : ∀ y ∈ (step s (.take q m d.length place ((d.drop place).take chunk))).1.stream p n,
        y.view = (z.take marked d.length place ((d.drop place).take chunk)).1.view := fun y hy => by
      simpa [Option.mem_def.1 hy] using a5
    refine ⟨fun y hy => t.1.view (key y hy), fun _ => a6 ▸ t.2.1, fun got _ hg y hy => ?_⟩
    have e := Stream.view_eq (key y hy)
    have g := (hg z a3).1
    exact ⟨by rw [e.1, (Stream.take_same ..).1]; exact g, fun c => .inr ⟨a1, a6 ▸ t.2.2 g a4 (e.2.2.2 ▸ c)⟩⟩

theorem run_of {s : Streams P} (h : s.Good B) {xs : List (Call P)} (hx : ∀ x ∈ xs, x.Fits B) {p : P} {n : Name} {d : Bytes}
    (hf : ∀ x ∈ (run s xs).2, x.1.Feeds p n → x.1.From d) (hs : ∀ z ∈ s.stream p n, z.Of d) :
    (∀ x ∈ (run s xs).2, x.1.Feeds p n → ∀ w ∈ x.2.2, w = d) ∧
      ∀ got : Prop, (∀ x ∈ (run s xs).2, ∀ w, x.1 = .keep w → ∀ y ∈ look w (toLex (p, n)), d.length ≤ y.2) →
        (∀ z ∈ s.stream p n, d.length ≤ z.most ∧ (z.done → got)) → ∀ z ∈ (run s xs).1.stream p n,
          z.done → got ∨ ∃ x ∈ (run s xs).2, x.1.Feeds p n ∧ x.2.2 = some d := by
  induction xs generalizing s with
  | nil => exact ⟨by simp [run], fun got _ hg z hz c => .inl ((hg z hz).2 c)⟩
  | cons x xs ih =>
    have m : (x, (step s x).2) ∈ (run s (x :: xs)).2 := List.mem_cons_self
    have a := step_of h (hx x (by simp)) (hf _ m) hs
    have b := ih (step_good h (hx x (by simp))).1 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (fun y hy => hf y (List.mem_cons_of_mem _ hy)) a.1
    refine ⟨fun y hy => ?_, fun got hw hg z hz c => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [a.2.1, b.1 y hy]
    · rcases b.2 _ (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (a.2.2 got (hw _ m) hg) z hz c with (g | g) | ⟨y, hy, g⟩
      exacts [.inl g, .inr ⟨_, m, g⟩, .inr ⟨y, List.mem_cons_of_mem _ hy, g⟩]

theorem faithful : Holds Faithful := by
  intro P _ B s xs h _ hx p n d h0 hf
  have a := run_of h hx hf (by simp [h0])
  exact ⟨a.1, fun hw z hz c => (a.2 False hw (by simp [h0]) z hz c).resolve_left id⟩

/-- The stream is there and has ended. -/
def Streams.Ended (s : Streams P) (p : P) (n : Name) : Prop := ∃ z ∈ s.stream p n, z.done = true

theorem ended_of_view {a : Option Stream} {z : Stream} (h : a.map Stream.view = some z.view) (hd : z.done = true) :
    ∃ y ∈ a, y.done = true := by
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 h
  exact ⟨y, hy, (Stream.view_eq e).2.2.2 ▸ hd⟩

theorem step_ended {s : Streams P} (h : s.Good B) {x : Call P} (hx : x.Fits B) {p : P} {n : Name}
    (hw : ∀ w, x = .keep w → (look w (toLex (p, n))).isSome) :
    (s.Ended p n → (step s x).1.Ended p n ∧ (x.Feeds p n → (step s x).2.2 = none)) ∧
      (x.Feeds p n → (step s x).2.2 ≠ none → (step s x).1.Ended p n) := by
  rcases step_view h hx p n with ⟨a, b⟩ | ⟨w, rfl, a⟩ | ⟨q, m, total, place, bytes, z, marked, rfl, a1, a2, a3, a4, a5, a6⟩
  · refine ⟨fun ⟨z, hz, hd⟩ => ⟨ended_of_view (by rw [a, Option.mem_def.1 hz]; rfl) hd, b⟩, fun c d => absurd (b c) d⟩
  · refine ⟨fun ⟨z, hz, hd⟩ => ⟨?_, fun c => c.elim⟩, fun c => c.elim⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hw w rfl)
    rw [hy, Option.mem_def.1 hz] at a
    exact ended_of_view a hd
  · refine ⟨fun ⟨y, hy, hd⟩ => ?_, fun _ c => ended_of_view a5 ((Stream.take_same ..).2 ?_)⟩
    · rw [Option.mem_def, a3] at hy
      rw [← Option.some.inj hy, a4] at hd
      exact absurd hd (by simp)
    · rw [← a6]; exact Option.isSome_iff_ne_none.2 c

theorem run_once {s : Streams P} (h : s.Good B) {xs : List (Call P)} (hx : ∀ x ∈ xs, x.Fits B) {p : P} {n : Name}
    (hw : ∀ x ∈ (run s xs).2, ∀ w, x.1 = .keep w → (look w (toLex (p, n))).isSome) :
    (s.Ended p n → ∀ y ∈ (run s xs).2, y.1.Feeds p n → y.2.2 = none) ∧
      (run s xs).2.Pairwise fun x y => x.1.Feeds p n → y.1.Feeds p n → x.2.2 = none ∨ y.2.2 = none := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    have a := step_ended h (hx x (by simp)) (hw _ List.mem_cons_self)
    have b := ih (step_good h (hx x (by simp))).1 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      fun y hy => hw y (List.mem_cons_of_mem _ hy)
    refine ⟨fun e y hy => ?_, List.pairwise_cons.2 ⟨fun y hy c d => ?_, b.2⟩⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [(a.1 e).2, b.1 (a.1 e).1 y hy]
    · by_cases e : (step s x).2.2 = none
      exacts [.inl e, .inr (b.1 (a.2 c e) y hy d)]

theorem once : Holds Once := fun _ _ _ _ _ h _ hx _ _ hw => (run_once h hx hw).2

end Refine.ChainStreams.Spec
