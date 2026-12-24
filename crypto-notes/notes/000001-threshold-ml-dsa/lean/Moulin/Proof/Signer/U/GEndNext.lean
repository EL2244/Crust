import Moulin.Proof.Signer.U.GEndDefs
import Moulin.Proof.Signer.U.GEndMoves
noncomputable section
namespace Moulin.Proof.FirmUp.End
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Box.KeepWave
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table}

theorem took_eq {a b : Request G} (h : b.start = a.start) : b.took = a.took := by simp only [Request.took, h]

theorem Keeps.of_moves {D : Duo G} (F : D.Facts O) {m' : Sim G} {f : ℕ → Prop} (hm : Moves D.1.s m'.s f)
    (hn : ∀ c u a i, D.1.s.led c = some (u, a) → (m'.notes a.run i).tie = (D.1.notes a.run i).tie ∧
      (a.out2 = none → i ∈ a.took → (m'.notes a.run i).W = (D.1.notes a.run i).W)) : Keeps D.1 m' f := by
  refine ⟨hm.runs, fun c u a h => ?_, hn, fun c u a' h => ?_⟩
  · obtain ⟨hw, hr, hl⟩ := led_iff.1 h
    obtain ⟨b, hb, e1, e2, e3, e4, e5, e6, o, w⟩ := hm.waves c a hw
    exact ⟨b, led_iff.2 ⟨hb, by rw [e2]; exact hm.runs _ _ hr, by rw [e1]; exact hl⟩, e2, e3, e4, e5, e6, o, w⟩
  · obtain ⟨hw', hr', hl'⟩ := led_iff.1 h
    cases ha : D.1.s.requests[c]? with
    | none => exact .inr (hm.new c a' hw' ha)
    | some a =>
      obtain ⟨b, hb, e1, e2, -, -, -, -, -, -⟩ := hm.waves c a ha
      rw [hw'] at hb; cases hb
      obtain ⟨P, key, hu⟩ := F.started a (List.mem_of_getElem? ha)
      have hu' := hm.runs _ _ hu
      rw [← e2, hr'] at hu'
      cases hu'
      exact .inl ⟨a, led_iff.2 ⟨ha, hu, by rw [← e1]; exact hl'⟩⟩

theorem Named.keep {m m' : Sim G} {f : ℕ → Prop} (K : Keeps m m' f) {κ no : ℕ} {i : Fin 4}
    {P P' : Run G → Request G → Tn → Note → Prop} (h : Named m κ no i P)
    (hP : ∀ u a a' i n n', a'.run = a.run → a'.A = a.A → a'.mu = a.mu → a'.m = a.m → n'.tie = n.tie → n'.W = n.W →
      P u a i n → P' u a' i n') : Named m' κ no i P' := by
  obtain ⟨c, u, a, j, hl, hj, ho, hk, hn, hi, hp⟩ := h
  obtain ⟨a', hl', e1, e2, e3, e4, e5, o, -⟩ := K.led c u a hl
  obtain ⟨t1, t2⟩ := K.notes c u a j hl
  refine ⟨c, u, a', j, hl', by rw [took_eq e2]; exact hj, o ho, hk, by rw [e1]; exact hn, hi, ?_⟩
  rw [e1]
  exact hP u a a' j _ _ e1 e3 e4 e5 t1 (t2 ho hj) hp

theorem Book.Later.find {l l' : Book} (hl : Book.Later l l') {e : Entry} (he : e ∈ l) :
    ∃ e' ∈ l', e'.c = e.c ∧ e'.i = e.i ∧ e'.of = e.of ∧ e'.row = e.row ∧ e'.A = e.A ∧ e'.mu = e.mu ∧ e'.m = e.m ∧
      e'.wt = e.wt ∧ (e.counted = true → e'.counted = true) := by
  obtain ⟨e', he', rfl | rfl⟩ := hl e he
  · exact ⟨e', he', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · exact ⟨_, he', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem Inv.next {t : Trio G} (I : Inv t) {m' : Sim G} {l' : List Box.KeyState} {lg' : Book} {lb' : Logs} {f : ℕ → Prop}
    (K : Keeps t.1.1 m' f) (hl : Book.Later t.2.1 lg')
    (hf : ∀ c u a' i, f c → m'.s.led c = some (u, a') → a'.attempts.Late i → LateOk m' lg' c u a' i)
    (hb : ∀ κ E, E ∈ lb' κ → Loud E → E ∈ t.2.2 κ ∨ (FirstOk m' κ E ∧ ThirdOk m' lg' κ E)) :
    Inv (((m', l'), lg', lb') : Trio G) := by
  refine ⟨fun κ no i mm aw sh w hE => ?_, fun κ no i z hE => ?_, fun c u a' i h hL => ?_⟩
  · rcases hb κ _ hE trivial with e | e
    · exact (I.first κ no i mm aw sh w e).keep K fun u a a' i n n' _ eA _ em et eW ⟨x, y, z⟩ =>
        ⟨x.trans em.symm, eW.trans y, by rw [z, eA, et]⟩
    · exact e.1 no i mm aw sh w rfl
  · rcases hb κ _ hE trivial with e | e
    · exact (I.third κ no i z e).keep K fun u a a' i n n' _ eA emu _ et eW ⟨x, hx, c1, c2, c3, c4, c5, c6⟩ => by
        obtain ⟨x', hx', -, -, d1, d2, d3, d4, -, d6, dc⟩ := hl.find hx
        exact ⟨x', hx', dc c1, d1.trans c2, d2.trans c3, d3.trans (c4.trans eA.symm), d4.trans (c5.trans emu.symm),
          by rw [d6, c6, eW, et, eA]⟩
    · exact e.2 no i z rfl
  · by_cases hfc : f c
    · exact hf c u a' i hfc h hL
    rcases K.new c u a' h with ⟨a, ha⟩ | n
    · obtain ⟨a'', h'', e1, -, e3, e4, e5, -, w⟩ := K.led c u a ha
      rw [h] at h''; cases h''
      obtain ⟨eW, eL⟩ := w hfc
      obtain ⟨x, hx, c0, c1, c2, c3, c4, c5, c6, c7⟩ := I.late c u a i ha (eL i hL)
      obtain ⟨x', hx', d0, d1, d2, d3, d4, d5, d6, d7, -⟩ := hl.find hx
      refine ⟨x', hx', d0.trans c0, d1.trans c1, d2.trans c2, d3.trans c3, d4.trans (c4.trans e3.symm),
        d5.trans (c5.trans e4.symm), d6.trans (c6.trans e5.symm), ?_⟩
      rw [d7, c7, eW, e3, e1, (K.notes c u a i ha).1]
    · exact (n i hL).elim
end Moulin.Proof.FirmUp.End
