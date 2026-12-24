import MoulinUnaided.Proof.Whole.Flat.KeyByUpNet
open MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {O : (z : Ora) → z.Ans} {gs : Gates G} {x : Lanes} {s : Bool} {r' c : ℕ} {g : Passed G} {z z' : State G}
  {t : Bool → State G} {u : Run G} {a : Request G}

theorem sure_elim {β γ : Type} {c : γ} (o : Option β) {f : β → X γ} (h : ∀ b, Sure O (f b)) : Sure O (o.elim (pure c) f) := by
  cases o
  exacts [sure_pure _, h _]
theorem runs_set (hc : z.requests[c]? = some a) {b : Request G} (e : b.run = a.run) : (z.request c b).requests.map (·.run) = z.requests.map (·.run) := by
  obtain ⟨l₁, l₂, q, rfl⟩ := split_at hc
  simp [State.request, q, e]
theorem twin_turn (h : Seven gs x z (update t s z')) (hp : gs.pick s a.run = some r') (hg : gs[a.run]? = some g)
    (hc : z.requests[c]? = some a) (y : Item G) :
    Twin O (z.turn u c a y) (z'.turn (gs.run a.run u) (rank (z.requests.map fun a => gs.side a.run) c) { a with run := r' } y)
      (Left gs x t s a.run false none z) := by
  have hm : ¬ g.makes := let ⟨_, e, k⟩ := h.1.waves a (List.mem_of_getElem? hc); Option.some.inj (e.symm.trans hg) ▸ k
  have one {m} (n : ¬ ∃ σ, m = .opening σ) (b : Request G) (e : b.run = a.run) : Left gs x t s a.run false none z m (z.request c b)
      (z'.request (rank (z.requests.map fun a => gs.side a.run) c) { b with run := r' }) :=
    ⟨h.wave hp hc rfl e, grew_none rfl rfl n, waved_none (runs_set hc e) rfl⟩
  have two (b : Request G) (e : b.run = a.run) : Twin O (pure (z.padded c b))
      (pure (z'.padded (rank (z.requests.map fun a => gs.side a.run) c) { b with run := r' })) (Left gs x t s a.run false none z) := by
    have := (h.wave hp hc rfl e).tag hp b.party b.seen none
    rw [← e] at this
    exact twin_some ⟨this, grew_tag hg (by rw [← e]) rfl (absurd · hm), waved_none (runs_set hc e) rfl⟩
  obtain ⟨seat, run, start, seen, m, mu, A, ks, d, dw, picks, W, gv, tries, o2, o3, o4⟩ := a
  simp only [State.turn, Gates.run_row, Gates.run_seats]
  cases y <;> cases tries <;> try exact twin_none
  · refine twin_bind (sure_each fun _ => sure_each fun _ => sure_elim _ fun _ => (sure_steer ..).map _) fun p => ?_
    split_ifs
    exacts [twin_some (one (by simp) _ rfl), two _ rfl]
  · exact two _ rfl
  · exact twin_some (one (by simp) _ rfl)
theorem upTurn : UpTurn := fun G O gs x z t h c y => by
  have hl : (z.requests.map fun a => (gs.side a.run, a.run)).map (·.1) = z.requests.map fun a => gs.side a.run := by simp
  intro l w
  have hl' : l.map (·.1) = _ := hl
  rw [hl']
  simp only [w, l]
  by_cases lt : c < z.requests.length
  · have hc := List.getElem?_eq_getElem lt
    generalize z.requests[c] = a at hc
    obtain ⟨g, hg, _⟩ := h.1.waves a (List.mem_of_getElem? hc)
    have hp := Gates.pick_side (List.getElem?_eq_some_iff.1 hg).1
    have e : (t (gs.side a.run)).requests[rank (z.requests.map fun a => gs.side a.run) c]? = some { a with run := gs.rank a.run } := by
      rw [(h.2 _).waves, getElem?_rank (h.1.wave_side _) hc rfl, hp]; rfl
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hc, Option.map_some, Option.getD_some, Box.answer, State.inRequest, e, Option.elim]
    obtain ⟨o, z₁, z₂, a, b, c, ⟨new, d, _, d'⟩, e⟩ := in_run (O := O) (r := a.run) h (relay := false) (n := none) (f := fun u => z.turn u c a y)
      (f' := fun u => (t (gs.side a.run)).turn u (rank (z.requests.map fun a => gs.side a.run) c) { a with run := gs.rank a.run } y)
      fun g u hg hu hp => by exact twin_turn (u := u) (h.start (gs.side a.run)) hp hg hc y
    exact ⟨o, z₁, z₂, a, b, c, ⟨new, d, nofun, d'⟩, by simpa using e⟩
  · have e : (t false).requests[rank (z.requests.map fun a => gs.side a.run) c]? = none := by
      rw [rank_past (by simpa using lt), (h.2 _).waves, List.getElem?_eq_none (length_filterMap_side (h.1.wave_side false)).le]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (not_lt.1 lt), Option.map_none, Option.getD_none,
      Box.answer, State.inRequest, e, Option.elim]
    exact ⟨none, z, _, rfl, rfl, h.start _, grew_none rfl rfl id, waved_none rfl rfl⟩
end MoulinUnaided.Whole.Marking.Spot.Pairs
