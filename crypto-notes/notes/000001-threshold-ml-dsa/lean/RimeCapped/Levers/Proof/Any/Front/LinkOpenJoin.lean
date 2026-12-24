import RimeCapped.Levers.Proof.Any.Front.LinkTake
/-! # Any T of N: a view is joined -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {G : Sharing} {D : Draws G} {key : Key G} {ν : Names G} {t : St G} {f : Front.State D} {c : Core.State G} {u : Rec G}

theorem mates_start {l : List (Front.Shadow G)} {S : Signers G} {i : Party G} {P : Front.Shadow G → Prop}
    (h : ∀ x ∈ S.honest.erase i, ∃ u ∈ l, u.i = x ∧ P u) :
    ∃ num, Front.mates l S i P = some num ∧ ∀ x ∈ S.honest.erase i, ∃ u ∈ l, (u.i = x ∧ P u) ∧ num x = u.start := by
  refine ⟨_, if_pos h, fun x hx => ?_⟩
  obtain ⟨v, hv, e⟩ := h x hx
  rcases q : l.find? fun w => w.i = x ∧ P w with _ | w
  · exact absurd (decide_eq_true e) (List.find?_eq_none.1 q _ hv)
  · have := List.find?_some q
    exact ⟨w, List.mem_of_find?_eq_some q, of_decide_eq_true this, by simp only [q]; rfl⟩
/-- The front finds the mates that the middle game finds. -/
theorem mates_at_open (S : Signers G) (i : Party G) (vw : Dig) :
    let o := Front.mates (t.sessions.map (shadow t ν)) S i fun v => v.stage = 2 ∧ v.vw = vw
    (¬ t.Mates S i (fun v => v.stage = 2 ∧ v.vw = vw) → o = none) ∧ (t.Mates S i (fun v => v.stage = 2 ∧ v.vw = vw) → ∃ num, o = some num ∧
      ∀ l ∈ S.honest.erase i, ∃ v ∈ t.sessions, v.i = l ∧ v.stage = 2 ∧ v.vw = vw ∧ num l = ν.st v.run) := by
  refine ⟨fun h => if_neg fun q => h fun l hl => ?_, fun h => ?_⟩
  · obtain ⟨_, m, e⟩ := q l hl
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 m
    exact ⟨v, hv, e⟩
  · obtain ⟨num, a, b⟩ := mates_start (l := t.sessions.map (shadow t ν)) (P := fun v => v.stage = 2 ∧ v.vw = vw) fun l hl =>
      let ⟨v, hv, e⟩ := h l hl; ⟨_, List.mem_map_of_mem hv, e⟩
    refine ⟨num, a, fun l hl => ?_⟩
    obtain ⟨_, m, e, e'⟩ := b l hl
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 m
    exact ⟨v, hv, e.1, e.2.1, e.2.2, e'⟩
/-- All attempts on the view get their teams. -/
theorem Tied.join (L : Tied key ν t f c) (hs : t.Shape) (hu : u ∈ t.sessions) (p : 2 ≤ u.passed) (J : Joined G) (old : t.joined u.vw = none)
    (all : ∀ v ∈ t.sessions, v.vw = u.vw → (2 ≤ v.passed → v.stage = 2 ∧ v.passed = 2) ∧ (v.stage = 2 → 2 ≤ v.passed))
    {log : Core.Record G Pair Challenge}
    (near : ∀ v ∈ t.sessions, 2 ≤ v.passed → v.vw = u.vw → ∀ j : Fin G.ρ.K,
      log.attempts (ν.of v j) = (c.log.attempts (ν.of v j)).map ({ · with team := some (ν.of u j) }))
    (off : ∀ v ∈ t.sessions, 2 ≤ v.passed → v.vw ≠ u.vw → ∀ j : Fin G.ρ.K, log.attempts (ν.of v j) = c.log.attempts (ν.of v j))
    (team : ∀ j : Fin G.ρ.K, ∃ num, log.teams (ν.of u j) = some ⟨J.S, num, J.x j, J.os, J.keys j, none, 0⟩ ∧
      ∀ v ∈ t.sessions, 2 ≤ v.passed → v.vw = u.vw → num v.i = ν.st v.run + j)
    (teams : ∀ m, (∀ j : Fin G.ρ.K, m ≠ ν.of u j) → log.teams m = c.log.teams m) (aimed : log.aimed = c.log.aimed)
    (flagged : log.flagged = c.log.flagged) :
    Tied key { ν with ld := update ν.ld u.vw (u.i, ν.st u.run) } { t with joined := update t.joined u.vw (some J) }
      { f with sessions := f.sessions.map fun s => if s.stage = 2 ∧ s.vw = u.vw then { s with seeds := some J.seeds } else s }
      { c with log := log } := by
  have tm (vw) (e : vw ≠ u.vw) : Names.team { ν with ld := update ν.ld u.vw (u.i, ν.st u.run) } vw = ν.team vw := by
    funext j; simp only [Names.team, update_of_ne e]
  have tm' (j) : Names.team { ν with ld := update ν.ld u.vw (u.i, ν.st u.run) } u.vw j = ν.of u j := by
    simp only [Names.team, update_self]; rfl
  refine ⟨L.key₁, L.key₂, L.gid, L.books, L.given, L.next, aimed ▸ L.aimed, flagged ▸ L.flagged, ?_, L.early, fun v hv q j => ?_, L.room, L.apart,
    fun vw h => ?_, fun vw J' h j => ?_, L.owed, L.listed, L.tags⟩
  · show f.sessions.map _ = t.sessions.map _
    rw [L.shadows, List.map_map]
    refine List.map_congr_left fun v hv => ?_
    by_cases e : v.vw = u.vw
    · by_cases q : 2 ≤ v.passed
      · simp [shadow, e, q, ((all v hv e).1 q).1]
      · have : v.stage ≠ 2 := mt (all v hv e).2 q
        simp [shadow, q, this]
    · simp [shadow, e]
  · obtain ⟨g, g1, g2⟩ := L.attempts v hv q j
    refine ⟨g, g1, ?_⟩
    show log.attempts (ν.of v j) = _
    by_cases e : v.vw = u.vw
    · rw [near v hv q e, g2]
      simp only [attempt, e, update_self, Option.map_some, tm', L.early v hv (by have := ((all v hv e).1 q).2; omega), Option.map_none]
    · rw [off v hv q e, g2]
      simp only [attempt, update_of_ne e, tm _ e]
  · by_cases e : vw = u.vw
    · exact ⟨u, hu, p, e.symm, e ▸ update_self ..⟩
    · obtain ⟨v, a⟩ := L.lead vw (by simpa only [update_of_ne e] using h)
      exact ⟨v, by simpa only [update_of_ne e] using a⟩
  · by_cases e : vw = u.vw
    · subst e
      obtain rfl : J = J' := by simpa using h
      obtain ⟨num, a, b⟩ := team j
      refine ⟨num, none, 0, by rw [tm']; exact a, b, nofun, fun v hv q e => ?_⟩
      have := ((all v hv e).1 (by omega)).2
      omega
    · have h' : J' ∈ t.joined vw := by simpa only [update_of_ne e] using h
      obtain ⟨v, hv, q, a, b⟩ := L.lead vw (by rw [show t.joined vw = some J' from h']; rfl)
      have n : ν.team vw j = ν.of v j := by simp only [Names.team, b]; rfl
      rw [tm _ e]
      show Teamed t ν vw J' j (log.teams _)
      rw [teams _ fun j' => n ▸ L.of_ne hv hu q p (fun z => e (a.symm.trans (congrArg _ (hs.eq (St.mem_all hv) (St.mem_all hu) z)))) j j']
      exact L.teams vw J' h' j
end RimeCapped.Levers.Any.Middle
