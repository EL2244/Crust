import KeyMoves.Proof.StepsDid

/-! # The steps of key runs and set-ups, read backwards -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st st' : State T} {o : List (Val T)} {p n : ℕ}

theorem did_invite {v new} (h : Can (invite D st p v new) (o, st')) : Did D C k st (.invite p v new) st' := by
  obtain ⟨⟨K, j⟩, a, h⟩ := h.bind
  replace h := h.guard
  obtain ⟨⟨rfl, g⟩, h⟩ := h
  have done {point} (l : (st.place p).Loads v new point) := Did.invite (C := C) (k := k) a.seat g.1 g.2.1 g.2.2.1 g.2.2.2 l rfl
  cases v with
  | setup K kind I =>
    obtain ⟨_, b, h⟩ := h.bind; cases b.done; rw [h.last, State.put_putRun]; exact done rfl
  | rows old S R K' S' ticket =>
    obtain ⟨G, b, h⟩ := h.some
    cases new
    · obtain ⟨point, c, h⟩ := Can.bind h
      obtain ⟨row, c', e⟩ := (can_map ..).1 c
      rw [h.last, State.put_putRun]; exact done ⟨by simp [show (st.place p).gen = some G from b], row, c', e⟩
    · obtain ⟨point, c, h⟩ := Can.bind h
      cases c.done; rw [h.last, State.put_putRun]; exact done ⟨by simp [show (st.place p).gen = some G from b], rfl⟩
theorem did_hear {list leaf} (h : Can (hear D st p n list leaf) (o, st')) : Did D C k st (.hear p n list leaf) st' := by
  obtain ⟨r, a, h⟩ := h.bind
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]
  exact .hear a.run.1 (.hear a.run.2 g.1 g.2.1 g.2.2.1 fun y hy hp => g.2.2.2 y (List.mem_filter.2 ⟨hy, by simpa using hp⟩))
theorem did_openCoins {l} (h : Can (openCoins D st p n l) (o, st')) : Did D C k st (.openCoins p n l) st' := by
  obtain ⟨r, a, h⟩ := h.bind
  obtain ⟨b, e, h⟩ := h.some
  obtain ⟨g, h⟩ := h.guard
  rw [h.last, State.put_putRun]
  rcases can_orElse a with a | a
  · exact .openCoins a.run.1 (.openCoins (by simp [a.run.2]) e g) e
  · exact .openCoins a.run.1 (.openCoins (by simp [a.run.2]) e g) e
theorem did_takeTask {t} (h : Can (takeTask D st p n t) (o, st')) : Did D C k st (.takeTask p n t) st' := by
  replace h := h.bind
  obtain ⟨r, a, h⟩ := h
  dsimp only at h
  split at h
  · rename_i e
    obtain ⟨g, h⟩ := h.guard; obtain ⟨g', h⟩ := h.guard; rw [h.last]
    exact .takeTask a.run.1 (.takeTask a.run.2 (by rw [e]; exact g) g'.1 g'.2 rfl)
  · rename_i e
    obtain ⟨G, b, h⟩ := h.some; obtain ⟨g, h⟩ := h.guard; obtain ⟨g', h⟩ := h.guard; rw [h.last]
    exact .takeTask a.run.1 (.takeTask a.run.2 (by rw [e]; exact ⟨G, b, g⟩) g'.1 g'.2 rfl)
  · obtain ⟨_, b, -⟩ := h.bind; exact (can_failure _ b).elim
theorem did_disclose (h : Can (disclose D st p n) (o, st')) : Did D C k st (.disclose p n) st' := by
  obtain ⟨⟨K, j⟩, a, h⟩ := h.bind
  obtain ⟨r, b, h⟩ := h.some
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]; exact .disclose a.seat b g.1 g.2
theorem did_complain {l} (h : Can (complain D st p n l) (o, st')) : Did D C k st (.complain p n l) st' := by
  obtain ⟨y, a, h⟩ := h.bind
  obtain ⟨r, b, h⟩ := h.some
  obtain ⟨c, e, h⟩ := h.some
  obtain ⟨g, h⟩ := h.guard
  dsimp only at h
  split at h <;> rename_i e' <;> obtain ⟨g', h⟩ := h.guard <;> rw [h.last] <;>
    exact .complain ⟨⟨_, _, a.seat⟩, b⟩ e g.1 g.2 (by unfold Run.Waits; rw [e']; exact g')

theorem did_send (h : Can (send D st p n) (o, st')) : Did D C k st (.send p n) st' := by
  obtain ⟨⟨r, K, kind, y⟩, a, h⟩ := h.bind
  obtain ⟨a, b, ⟨I, c⟩, e⟩ := a.setupRun
  rw [h.last]; exact .send a (.send b c) c e
theorem did_roots {part} (h : Can (roots D st p n part) (o, st')) : Did D C k st (.roots p n part) st' := by
  obtain ⟨⟨r, K, kind, y⟩, a, h⟩ := h.bind
  obtain ⟨a, b, ⟨I, c⟩, e⟩ := a.setupRun
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]; exact .roots a (.roots b c e g)
theorem did_accept {list} (h : Can (accept D st p n list) (o, st')) : Did D C k st (.accept p n list) st' := by
  obtain ⟨⟨r, K, kind, y⟩, a, h⟩ := h.bind
  obtain ⟨a, b, ⟨I, c⟩, e⟩ := a.setupRun
  obtain ⟨g, h⟩ := h.guard
  have := Did.accept (C := C) (k := k) a b c g.1 (e ▸ g.2) rfl
  rw [h.last]; convert this using 3 <;> simp [State.putRun, State.put_put, Run.written]
theorem did_admit {kind L heard list} (h : Can (admit D st p kind L heard list) (o, st')) : Did D C k st (.admit p kind L heard list) st' := by
  obtain ⟨⟨K, j⟩, a, h⟩ := h.bind
  obtain ⟨s, b, h⟩ := h.some
  obtain ⟨g, h⟩ := h.guard
  rw [h.last]; exact .admit a.seat rfl b g
theorem did_dropSetup {su} (h : Can (dropSetup D st p su) (o, st')) : Did D C k st (.dropSetup p su) st' := by
  obtain ⟨y, a, h⟩ := h.bind
  rw [h.last]; exact .dropSetup a.seat

end KeyMoves
