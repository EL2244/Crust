import KeyMoves.Bytes.Proof.SetupAccept
import KeyMoves.Proof.SetupHide

/-! # Streams of set-ups in the table game -/
noncomputable section
namespace KeyMoves.Bytes.Setups
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {k : ℕ → T.V} {s : State (On T)} {tr : List (State (On T))} {p n q j l g x : ℕ}
  {r : Run (On T)} {K : Com (On T)} {kind : Kind} {L : Finset ℕ}

theorem host_good {G : Scene F} (h : (G.host K j).isSome) : j ∉ K.bad G.D := by
  obtain ⟨q, h⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨a, b⟩ := G.host_iff.1 h
  simp [Com.bad, a, b]
theorem fine_host {G : Scene F} (f : r.Fine G.D p n) : G.host (r.invite.side r.me.new) r.me.index = some p := G.host_iff.2 ⟨f.line, by simpa using f.named⟩
theorem part_ends {D : Design (On T)} (h : r.Sets D K kind L) (e : (D.forest K kind L).part L g x ≠ []) : g ≠ x ∧ g ∈ L ∧ x ∈ L := by
  obtain ⟨W, hW⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨a, b, c⟩ := Layout.mem_part.1 hW
  have w := h.fits.wood h.lines
  exact ⟨by rintro rfl; exact w.maker_not_added a (Layout.giver_maker c) b, (mem_sdiff.1 (w.maker a (Layout.giver_maker c))).1, b.1⟩
theorem takes_iff {G : Scene F} (f : r.Fine G.D p n) (h2 : 2 ≤ r.step) {I} (e : r.invite = .setup K kind I) {l : Role} :
    G.Takes r.th l ↔ (G.host K l.index).isSome := by
  obtain ⟨h, hr⟩ := (f.sets h2 e).name
  obtain ⟨t, -, -, -, -, a⟩ := f.task h2
  have th : r.th = r.rid := by cases t <;> simp only [e] at a; exact a.2.2.2.1
  rw [th, hr]
  exact ⟨fun ⟨_, _, _, _, a, b⟩ => by simp only [Scene.D_H, Scene.word_H, Option.some.injEq, Word.rid.injEq, Task.setup.injEq] at a; exact a.1.1 ▸ b,
    fun b => ⟨_, _, _, _, G.word_H _, b⟩⟩
section
variable (t : Trace X.G.D C k (s :: tr))
include t
/-- The streams of the keys that honest places have sent. -/
theorem wrap_stream {w} (e : w ∈ s.logs.wraps) : (∃ q m r K kind I x, Was (s :: tr) q m r ∧ r.step = 3 ∧ r.invite = .setup K kind I ∧
    w = r.partFor X.G.D (X.G.D.forest K kind r.sets.1) x) ∨ ∃ a y q R c, w.stream = .prf a (X.G.H (.saltPad y q R c)) ∧ q < F.n := by
  rcases t.wrap_origin e with ⟨q, m, r, l, a, -, ⟨-, b, K, kind, I, c, -, d⟩ | ⟨_, _, -, d⟩⟩ | ⟨q, K, j, y, R, c, rid, z, a, -, -, -, rfl⟩
  · exact .inl ⟨q, m, r, K, kind, I, l.index, a, b, c, Entry.part.inj d⟩
  · omega
  · exact .inr ⟨_, _, _, _, _, rfl, by simpa using (t.seat_ok List.mem_cons_self a).1⟩
theorem idle_unsent {key} (h : X.Idle key) : ∀ w ∈ s.logs.wraps, w.stream ≠ key := by
  rintro w e rfl
  rcases wrap_stream t e with ⟨q, m, r, K, kind, I, x, a, b, c, rfl⟩ | ⟨_, _, _, _, _, a, b⟩ <;> rcases h with ⟨_, _, _, _, _, _, _, d, d'⟩ | ⟨_, _, _, _, _, d, d'⟩
  · have f := t.fine a
    obtain ⟨h, hr⟩ := (f.sets (by omega) c).name
    have := fine_host f
    simp only [Run.partFor, Run.stream, hr, Scene.D_H, Key.prf.injEq, X.G.H_inj.eq_iff, Word.send.injEq, Word.rid.injEq, Task.setup.injEq] at d
    rw [c, d.2.2.1] at this
    exact absurd (d.2.1.1.1 ▸ this) (by simp [Invite.side, d'])
  · simp [Run.partFor, Run.stream, X.G.H_inj.eq_iff] at d
  · simp [a, X.G.H_inj.eq_iff] at d
  · simp only [a, Key.prf.injEq, X.G.H_inj.eq_iff, Word.saltPad.injEq] at d; exact absurd (d.2.2.1 ▸ b) (not_lt.2 d')
variable (e : (s.place p).runs n = some r) {I} (inv : r.invite = .setup K kind I)
include e inv
theorem stream_fresh (h2 : r.step = 2) : ∀ w ∈ s.logs.wraps, w.stream ≠ r.stream X.G.D l r.me.index x := by
  intro w m d
  rcases wrap_stream t m with ⟨q, m, r₀, K, kind, I, x, a, b, c, rfl⟩ | ⟨_, _, _, _, _, a, b⟩
  · simp only [Run.partFor, Run.stream, Scene.D_H, Key.prf.injEq, X.G.H_inj.eq_iff, Word.send.injEq] at d
    have me : r₀.me = r.me := by
      have := (t.fine a).setup_old c; have := (t.fine (.head e)).setup_old inv
      have := d.2.2.1
      cases h : r₀.me; cases h' : r.me; simp_all
    obtain ⟨rfl, rfl⟩ := (t.same_rid X.G.H_inj a (.head e) (by omega) (by omega) d.2.1).2.2.2 me
    have := (t.rises a e).1; omega
  · simp [a, Run.stream, X.G.H_inj.eq_iff] at d
theorem stream_busy (h2 : 2 ≤ r.step) (h : (X.G.host K g).isSome) : ¬ X.Idle (r.stream X.G.D l g x) := by
  obtain ⟨_, hr⟩ := ((t.fine (.head e)).sets h2 inv).name
  rintro (⟨_, _, _, _, _, _, _, d, d'⟩ | ⟨_, _, _, _, _, d, -⟩)
  · simp only [Run.stream, hr, Scene.D_H, Key.prf.injEq, X.G.H_inj.eq_iff, Word.send.injEq, Word.rid.injEq, Task.setup.injEq] at d
    rw [d.2.1.1.1, d.2.2.1, d'] at h; cases h
  · simp [Run.stream, X.G.H_inj.eq_iff] at d
theorem stream_idle (h2 : 2 ≤ r.step) (h : X.G.host K g = none) : X.Idle (r.stream X.G.D l g x) := by
  obtain ⟨_, hr⟩ := ((t.fine (.head e)).sets h2 inv).name
  exact .inl ⟨_, _, _, _, _, _, _, by rw [Run.stream, hr]; rfl, h⟩
theorem stream_hidden (h2 : 2 ≤ r.step) (hl : l ∈ r.sets.1.erase r.me.index) (h : (X.G.host K l).isSome) : ¬ s.Knows X.G.D (r.stream X.G.D l g x) := by
  obtain ⟨a, b⟩ := ((t.fine (.head e)).sets h2 inv).peers l hl
  exact (t.kappa_hidden X.G.H_inj (t.key_hidden X.G.H_inj (.head e) h2 (.inl (by rw [e]; rfl)) a b (by rw [Run.Good, inv]; exact host_good h))).2.2 _ _
end

end KeyMoves.Bytes.Setups
