import RimeCapped.Levers.Proof.Any.Front.LinkTake
/-! # Any T of N: the states before and after a team is aimed -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {G : Sharing} {D : Draws G} {key : Key G} {ν : Names G} {t : St G} {f f' : Front.State D} {c c' : Core.State G} {u v : Rec G}
  {S : Signers G} {vw : Dig} {live : Fin G.ρ.K → Option G.ρ.Fine}

/-- The team of the attempts j once u has aimed it at x. -/
def aimTeam (u : Rec G) (j : Fin G.ρ.K) (x : Option (Bytes × Bytes × Challenge)) (o : Option (Core.Team G Challenge)) :
    Option (Core.Team G Challenge) :=
  (x.bind fun x => (u.kept j).map fun k => o.map fun m => { m with aim := some (k.I, x.1), val := x.2.2 }).getD o
theorem Names.team_inj (ν : Names G) (vw : Dig) : Injective fun j : Fin G.ρ.K => ν.team vw j :=
  fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Prod.snd e))
/-- Teams on different views have different names. -/
theorem Tied.team_ne (L : Tied key ν t f c) (hs : t.Shape) {vw vw' : Dig} (h : (t.joined vw).isSome) (h' : (t.joined vw').isSome) (e : vw ≠ vw')
    (j j' : Fin G.ρ.K) : ν.team vw j ≠ ν.team vw' j' := by
  obtain ⟨v, m, p, a, b⟩ := L.lead vw h
  obtain ⟨v', m', p', a', b'⟩ := L.lead vw' h'
  simp only [Names.team, b, b']
  exact L.of_ne m m' p p' (fun q => e (by rw [← a, ← a', hs.eq (St.mem_all m) (St.mem_all m') q])) j j'
/-- A view is aimed. -/
theorem Tied.aim (L : Tied key ν t f c) (hs : t.Shape) (X : Aimed G) (hu : u ∈ t.sessions) (p : 4 ≤ u.passed) (jo : (t.joined u.vw).isSome)
    (new : t.aims u.last = none) (zero : ∀ j, t.done (u.last, j) = ∅ ∧ t.owed (u.last, j) = 0)
    (alike : ∀ v ∈ t.sessions, 4 ≤ v.passed → v.last = u.last → v.vw = u.vw ∧ ∀ j, ∀ k ∈ v.kept j, ∀ k' ∈ u.kept j, k.I = k'.I)
    (free : ∀ j : Fin G.ρ.K, ∀ m ∈ c.log.teams (ν.team u.vw j), m.aim = none) (kept : ∀ j, (X.hit j).isSome → (u.kept j).isSome)
    (teams : (∀ j : Fin G.ρ.K, c'.log.teams (ν.team u.vw j) = aimTeam u j (X.hit j) (c.log.teams (ν.team u.vw j))) ∧
      ∀ m, (∀ j : Fin G.ρ.K, m ≠ ν.team u.vw j) → c'.log.teams m = c.log.teams m)
    (hc : c'.key = c.key ∧ c'.books = c.books ∧ c'.log.attempts = c.log.attempts ∧ c'.log.aimed = c.log.aimed ∧ c'.log.flagged = c.log.flagged)
    (hf : f'.key = f.key ∧ f'.gid = f.gid ∧ f'.given = f.given ∧ f'.tags = f.tags)
    (shadows : f'.sessions = t.sessions.map (shadow { t with aims := update t.aims u.last (some X) } ν)) :
    Tied key ν { t with aims := update t.aims u.last (some X) } f' c' := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨f1, f2, f3, f4⟩ := hf
  have old {w : Dig} {Y : Aimed G} (h : Y ∈ t.aims w) : Y ∈ update t.aims u.last (some X) w := by
    rwa [update_of_ne fun q => by rw [q, new] at h; cases h]
  refine ⟨f1 ▸ L.key₁, c1 ▸ L.key₂, f2 ▸ L.gid, c2 ▸ L.books, f3 ▸ L.given, L.next, c4 ▸ L.aimed, c5 ▸ L.flagged, shadows, L.early,
    c3 ▸ L.attempts, L.room, L.apart, L.lead, fun w J hJ j => ?_, fun w Y hY j x hx => ?_, L.listed, f4 ▸ L.tags⟩
  · obtain ⟨num, aim, val, a1, a2, a3, a4⟩ := L.teams w J hJ j
    by_cases q : w = u.vw
    · subst q
      obtain rfl : aim = none := free j _ a1
      have no : ∀ v ∈ t.sessions, 4 ≤ v.passed → v.vw = u.vw → v.last ≠ u.last → ∀ Y ∈ update t.aims u.last (some X) v.last, ∀ x ∈ Y.hit j,
          ∀ k ∈ v.kept j, False := fun v m p' e l Y hY x hx k hk => by
        rw [update_of_ne l] at hY
        cases (a4 v m p' e Y hY x hx k hk).1
      rw [teams.1, a1]
      rcases hx : X.hit j with _ | x
      · refine ⟨num, none, val, rfl, a2, fun z => absurd rfl z, fun v m p' e Y hY x hx' k hk => ?_⟩
        by_cases l : v.last = u.last
        · simp only [l, update_self, Option.mem_def, Option.some.injEq] at hY
          rw [← hY, hx] at hx'; cases hx'
        · exact (no v m p' e l Y hY x hx' k hk).elim
      · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 (kept j (by simp [hx]))
        refine ⟨num, some (k'.I, x.1), x.2.2, by simp [aimTeam, hk'], a2, fun _ => ⟨u, hu, p, rfl, X, update_self .., by simp [hx]⟩,
          fun v m p' e Y hY x' hx' k hk => ?_⟩
        by_cases l : v.last = u.last
        · simp only [l, update_self, Option.mem_def, Option.some.injEq] at hY
          rw [← hY, hx] at hx'; cases hx'
          exact ⟨by rw [(alike v m p' l).2 j k hk k' hk'], rfl⟩
        · exact (no v m p' e l Y hY x' hx' k hk).elim
    · refine ⟨num, aim, val, ?_, a2, fun z => ?_, fun v m p' e Y hY => ?_⟩
      · rw [teams.2 _ (L.team_ne hs (Option.isSome_of_mem hJ) jo q j), a1]
      · obtain ⟨v, m, p', e, Y, hY, hx⟩ := a3 z
        exact ⟨v, m, p', e, Y, old hY, hx⟩
      · exact a4 v m p' e Y ((update_of_ne (fun l => q (e.symm.trans (alike v m p' l).1)) _ t.aims).symm.trans hY)
  · by_cases q : w = u.last
    · subst q; intro _ _
      show t.owed _ = ∑ l ∈ t.done _, _
      rw [(zero j).1, (zero j).2, sum_empty]
    · exact L.owed w Y ((update_of_ne q _ t.aims).symm.trans hY) j x hx

/-! ## The state before Reveal -/
/-- The records that have revealed the view vw agree with u. -/
def Fits (t : St G) (u : Rec G) (vw : Dig) (live : Fin G.ρ.K → Option G.ρ.Fine) : Prop := ∀ v ∈ t.sessions, 4 ≤ v.passed → v.last = vw →
  v.vw = u.vw ∧ v.live = live ∧ ∀ j, ∀ k ∈ v.kept j, ∀ k' ∈ u.kept j, (v.es j = u.es j ∧ k.o = k'.o) ∧ k.I = k'.I
section
variable (s : t.Fine) (hu : u ∈ t.sessions) (p : u.passed = 3) (hS : u.S = some S)
include s hu p
theorem other_party (hv : v ∈ t.sessions) (p' : 4 ≤ v.passed) (e : v.vw = u.vw) : v.i ≠ u.i := fun q => by
  cases s.2.one_view s.1 hv hu (by omega) (by omega) e q
  omega
include hS
/-- No view that follows the first view of u is aimed. -/
theorem not_aimed (hv : v ∈ t.sessions) (p' : 4 ≤ v.passed) (e : v.vw = u.vw) : t.aims v.last = none := by
  rcases hX : t.aims v.last with _ | X
  · rfl
  obtain ⟨⟨w, m, a1, a2, a3, -⟩, b⟩ := s.2.aims _ X hX
  have e1 : w.vw = u.vw := (s.1.last w m v hv a1 p' a2).1.trans e
  obtain rfl : S = X.S := Option.some.inj (hS.symm.trans ((s.1.view w m u hu (by omega) (by omega) e1).1.symm.trans a3))
  obtain ⟨w', m', b1, b2, b3⟩ := b u.i ((s.2.well u hu).mem (by omega) hS)
  exact absurd b1 (other_party s hu p m' b2 ((s.1.last w' m' v hv b2 p' b3).1.trans e))
theorem Fits.aims (F : Fits t u vw live) : t.aims vw = none := by
  rcases hX : t.aims vw with _ | X
  · rfl
  obtain ⟨⟨w, m, a1, a2, -⟩, -⟩ := s.2.aims _ X hX
  rw [← hX, ← a2]; exact not_aimed s hu p hS m a1 (F w m a1 a2).1
theorem Fits.four (F : Fits t u vw live) (hv : v ∈ t.sessions) (p' : 4 ≤ v.passed) (e : v.last = vw) : v.passed = 4 := by
  have := (s.2.well v hv).passed.2
  by_contra q
  obtain ⟨X, hX, -⟩ := s.2.ready v hv (by omega)
  rw [e, F.aims s hu p hS] at hX; cases hX
theorem Fits.zero (F : Fits t u vw live) (j : Fin G.ρ.K) : t.done (vw, j) = ∅ ∧ t.owed (vw, j) = 0 := by
  have : t.done (vw, j) = ∅ := eq_empty_of_forall_notMem fun l hl => by
    obtain ⟨v, m, -, a, b, -⟩ := s.2.done vw j l hl
    have := F.four s hu p hS m (by omega) b
    omega
  exact ⟨this, (s.2.zero _ this).2⟩
theorem Tied.free (L : Tied key ν t f c) (jo : (t.joined u.vw).isSome) (j : Fin G.ρ.K) : ∀ m ∈ c.log.teams (ν.team u.vw j), m.aim = none := by
  obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 jo
  obtain ⟨num, aim, val, a1, -, a3, -⟩ := L.teams _ J hJ j
  intro m hm
  cases a1.symm.trans hm
  by_contra z
  obtain ⟨v, hv, p', e, X, hX, -⟩ := a3 z
  rw [not_aimed s hu p hS hv p' e] at hX; cases hX
/-- If all other honest signers have revealed the view, the core finds their attempts shown on the offset and set of u. -/
theorem Tied.others (L : Tied key ν t f c) (F : Fits t u vw live) {J : Joined G} (hJ : t.joined u.vw = some J)
    (mates : t.Mates S u.i fun v => 4 ≤ v.passed ∧ v.last = vw) {j : Fin G.ρ.K} (hl : (live j).isSome) {k : Kept G.ρ} (hk : u.kept j = some k) :
    ∃ m, c.log.teams (ν.team u.vw j) = some m ∧ m.aim = none ∧ (m.offsets = J.os ∧ m.x = J.x j) ∧
      c.log.Others m.S m.num u.i fun v => v.stage = .shown ∧ ∃ k' ∈ v.kept, k'.e = u.es j ∧ k'.I = k.I := by
  obtain ⟨num, aim, val, a1, a2, -⟩ := L.teams _ J hJ j
  refine ⟨_, a1, L.free s hu p hS (by simp [hJ]) j _ a1, ⟨rfl, rfl⟩, fun l hl' => ?_⟩
  obtain ⟨⟨w, m, b1, b2, b3, -⟩, -⟩ := s.2.joined _ J hJ
  obtain rfl : S = J.S := Option.some.inj (hS.symm.trans ((s.1.view w m u hu b1 (by omega) b2).1.symm.trans b3))
  obtain ⟨v, hv, rfl, p', e⟩ := mates l hl'
  obtain ⟨e1, e2, e3⟩ := F v hv p' e
  obtain ⟨g, g1, g2⟩ := L.attempts v hv (by omega) j
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 (((s.2.well v hv).live p').2 j (e2 ▸ hl))
  refine ⟨_, (congrArg (fun n => c.log.attempts (v.i, n)) (a2 v hv (by omega) e1)).trans g2, ?_, ⟨v.es j, k'.I, k'.y.2 - (v.y j).2⟩, ?_, ?_⟩
  · simpa [hk', attempt] using g1.2.2.1 (F.four s hu p hS hv p' e)
  · simp [attempt, hk', e1, hJ]
  · exact ⟨(e3 j k' hk' k hk).1.1, (e3 j k' hk' k hk).2⟩
end
end RimeCapped.Levers.Any.Middle
