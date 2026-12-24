import RimeCapped.Levers.Proof.Any.Front.LinkTake
/-! # Any T of N: Sign in the middle game and behind the front -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Mid (folds folds_inv)
open RimeCapped.Any (Tag)
variable {G : Sharing} {D : Draws G} {key : Key G} {ν : Names G} {t : St G} {f : Front.State D} {c : Core.State G} {u v : Rec G}
  {S : Signers G} {X : Aimed G}

namespace Sign
/-- The signers of an aimed view and of the view that was joined for it. -/
theorem signers (s : t.Fine) (hu : u ∈ t.sessions) (p : 4 ≤ u.passed) (hS : u.S = some S) (hX : t.aims u.last = some X) :
    X.S = S ∧ ∃ J, t.joined u.vw = some J ∧ J.S = S := by
  obtain ⟨⟨w, mw, w1, w2, w3, w4, -⟩, -⟩ := s.2.aims _ X hX
  have e := (s.1.last w mw u hu w1 p w2).1
  obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 (e ▸ w4)
  obtain ⟨⟨x, mx, x1, x2, x3, -⟩, -⟩ := s.2.joined _ J hJ
  exact ⟨Option.some.inj (w3.symm.trans ((s.1.view w mw u hu (by omega) (by omega) e).1.trans hS)), J, hJ,
    Option.some.inj (x3.symm.trans ((s.1.view x mx u hu x1 (by omega) x2).1.trans hS))⟩
/-- All sessions on the first view of an aimed session have revealed on its last view. -/
theorem last_eq (s : t.Fine) (hu : u ∈ t.sessions) (p : 4 ≤ u.passed) (hS : u.S = some S) (hX : t.aims u.last = some X)
    (hv : v ∈ t.sessions) (p' : 2 ≤ v.passed) (e : v.vw = u.vw) : v.S = some S ∧ 4 ≤ v.passed ∧ v.last = u.last := by
  have eS := (s.1.view v hv u hu p' (by omega) e).1.trans hS
  obtain ⟨w, mw, w1, w2, w3⟩ := (s.2.aims _ X hX).2 v.i ((signers s hu p hS hX).1 ▸ (s.2.well v hv).mem p' eS)
  cases s.2.one_view s.1 mw hv (by omega) p' ((s.1.last w mw u hu w2 p w3).1.trans e.symm) w1
  exact ⟨eS, w2, w3⟩
theorem tags_eq (L : Tied key ν t f c) (s : t.Fine) (hu : u ∈ t.sessions) (p : 4 ≤ u.passed) (hS : u.S = some S) (hX : t.aims u.last = some X) :
    ∀ l ∈ S.honest.erase u.i, f.tags (u.last, l, u.i) = t.tags (u.last, l, u.i) := fun l hl => by
  obtain ⟨w, mw, rfl, w2, w3⟩ := (s.2.aims _ X hX).2 l ((signers s hu p hS hX).1 ▸ mem_of_mem_erase hl)
  have e := (last_eq s hu p hS hX mw (by omega) (s.1.last w mw u hu w2 p w3).1).1
  exact w3 ▸ L.tags.2 w mw w2 S e u.i (mem_erase.2 ⟨(ne_of_mem_erase hl).symm, (s.2.well u hu).mem (by omega) hS⟩)

/-- What the flag of the attempt n leaves in the core's state, for the tested value x and the outcome r. -/
def raise (n : Name G) (a : Core.Attempt G Pair) (m : Core.Team G Challenge) (x r : Option (Ready G.ρ × Bytes)) (s : Core.State G) : Core.State G :=
  x.elim s fun x => { s with log := s.log.flag n a m x.1.input r.isSome }
theorem after_flag {A : Mat} {n : Name G} {a : Core.Attempt G Pair} {m : Core.Team G Challenge} {x : Option (Ready G.ρ × Bytes)} {live : Prop}
    [Decidable live] {s : Core.State G} (no : x = none → live → s.log.member n .shown = none)
    (yes : ∀ y ∈ x, live ∧ y.1.c = m.val ∧ ∃ k, s.log.member n .shown = some (a, m, (y.1.I, y.1.input), k) ∧ y.1.y = (a.val.1, a.val.2 + k.r))
    (T : Table D) (Φ : Bool → World D → ℝ≥0∞) : after A key (if live then Front.core D (.flag n) else pure false) (world T f s) Φ =
      mean (run (sample (flag (D := D) (key.rest n.1 m.S) x)) T) fun r => Φ r.1.isSome (world r.2 f (raise n a m x r.1 s)) := by
  rw [mean_run_sample]
  rcases x with _ | y
  · simp only [flag, raise, Option.elim_none, mean_pure', Option.isSome_none]
    split_ifs with q
    · erw [after_core]
      simp only [world, Core.answer, no rfl q, Option.elim_none, mean_lawWith_pure]
    · exact after_pure _ _ _
  · obtain ⟨q, e1, k, e2, e3⟩ := yes y rfl
    rw [if_pos q]
    erw [after_core]
    simp only [world, Core.answer, e2, Option.elim_some, flag, mean_map', mean_lawWith_map, mean_lawWith_sample, ← e1, ← e3, raise]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> rfl
/-- The attempts and teams of a session that passes the tests of Sign. -/
theorem members (L : Tied key ν t f c) (s : t.Fine) (hu : u ∈ t.sessions) (p : u.passed = 4) (hS : u.S = some S) (hX : t.aims u.last = some X)
    (j : Fin G.ρ.K) : ∃ (g : Core.Stage) (m : Core.Team G Challenge), (g = .shown ∨ g = .done) ∧ m.S = S ∧
      c.log.attempts (ν.of u j) = some (attempt t ν u j g) ∧ (∀ v ∈ t.sessions, 2 ≤ v.passed → v.vw = u.vw → m.num v.i = ν.st v.run + j) ∧
      ∀ s' : Core.State G, s'.log.attempts (ν.of u j) = c.log.attempts (ν.of u j) → s'.log.teams = c.log.teams →
        (u.target X j = none → (u.live j).isSome → s'.log.member (ν.of u j) .shown = none) ∧ ∀ y ∈ u.target X j, (u.live j).isSome ∧ y.1.c = m.val ∧
          ∃ k, s'.log.member (ν.of u j) .shown = some (attempt t ν u j g, m, (y.1.I, y.1.input), k) ∧
            y.1.y = ((attempt t ν u j g).val.1, (attempt t ν u j g).val.2 + k.r) := by
  obtain ⟨-, J, hJ, eJ⟩ := signers s hu p.ge hS hX
  obtain ⟨g, g1, g2⟩ := L.attempts u hu (by omega) j
  obtain ⟨num, aim, val, a1, a2, a3, a4⟩ := L.teams _ J hJ j
  have hg := g1.2.2.1 p
  refine ⟨g, ⟨J.S, num, J.x j, J.os, J.keys j, aim, val⟩, by split_ifs at hg <;> simp [hg], eJ, g2, a2, fun s' e1 e2 => ⟨fun no q => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (((s.2.well u hu).live p.ge).2 j q)
    obtain ⟨S', hl⟩ := Option.isSome_iff_exists.1 q
    have h0 : X.hit j = none := by
      rcases e : X.hit j with _ | x
      · rfl
      · simp [Rec.target, hl, hk, e] at no
    have : aim = none := by
      by_contra z
      obtain ⟨v, hv, v1, v2, X', v3, v4⟩ := a3 z
      rw [(last_eq s hu p.ge hS hX hv (by omega) v2).2.2, hX] at v3
      cases v3; simp [h0] at v4
    subst this
    simp [Core.Record.member, e1, e2, g2, attempt, hJ, a1, Option.filter]
  · rcases hl : u.live j with _ | S'
    · simp [Rec.target, hl] at hy
    rcases hk : u.kept j with _ | k
    · simp [Rec.target, hl, hk] at hy
    rcases hx : X.hit j with _ | x
    · simp [Rec.target, hl, hk, hx] at hy
    obtain rfl : ((⟨k.I, k.y, x.1, x.2.2⟩ : Ready G.ρ), x.2.1) = y := by simpa [Rec.target, hl, hk, hx] using hy
    obtain ⟨rfl, rfl⟩ := a4 u hu p.ge rfl X hX x hx k hk
    obtain rfl : g = .shown := by simpa [hk] using hg
    refine ⟨rfl, rfl, ⟨u.es j, k.I, k.y.2 - (u.y j).2⟩, by simp [Core.Record.member, e1, e2, g2, attempt, hJ, a1, Option.filter, hk], ?_⟩
    exact Prod.ext (((s.2.well u hu).kept (by omega) j k hk).2) (by simp [attempt])
/-- If all other members have their flag set, their flags are on the list at this input. -/
theorem others (L : Tied key ν t f c) (s : t.Fine) (hu : u ∈ t.sessions) (p : u.passed = 4) (hS : u.S = some S) (hX : t.aims u.last = some X)
    {j : Fin G.ρ.K} {num : Party G → ℕ} (hn : ∀ v ∈ t.sessions, 2 ≤ v.passed → v.vw = u.vw → num v.i = ν.st v.run + j) {y} (hy : u.target X j = some y)
    {l : Party G} (hl : l ∈ S.honest) {a} (ha : c.log.attempts (l, num l) = some a) (st : a.stage ∈ [Core.Stage.flagged, .answered]) :
    (l, S, u.last, j, y.1.input) ∈ t.flags := by
  obtain ⟨w, mw, rfl, w2, w3⟩ := (s.2.aims _ X hX).2 l ((signers s hu p.ge hS hX).1 ▸ hl)
  have e := (s.1.last w mw u hu w2 p.ge w3).1
  obtain ⟨g, g1, g2⟩ := L.attempts w mw (by omega) j
  rw [hn w mw (by omega) e] at ha
  cases ha.symm.trans g2
  have five : w.passed = 5 := by
    by_contra z
    have := g1.2.2.1 (by have := (s.2.well w mw).passed; omega)
    split_ifs at this <;> simp [attempt, this] at st
  rcases hr : w.ready j with _ | r
  · have := g1.2.2.2 five
    simp only [hr, Option.isSome_none, Bool.false_eq_true, if_false] at this
    rcases this with rfl | rfl <;> simp [attempt] at st
  obtain ⟨X', x1, x2⟩ := s.2.ready w mw five
  rw [w3, hX] at x1
  cases x1
  have : r.1.input = y.1.input := by
    have := x2 j r hr
    simp only [Rec.target, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at this hy
    obtain ⟨-, -, -, -, x, hx, rfl⟩ := this
    obtain ⟨-, -, -, -, x', hx', rfl⟩ := hy
    cases hx.symm.trans hx'; rfl
  exact this ▸ w3 ▸ L.listed w mw five S (last_eq s hu p.ge hS hX mw (by omega) e).1 j r hr
end Sign

theorem sign_sim (_hn : 1 ≤ G.ρ.ns) (_hK : G.ρ.ns ≤ G.ρ.K) (a : Rho × Mat) (L : Tied key ν t f c) (s : t.Fine) (T : Table D) (h : ℕ)
    (sds : Fin G.ρ.T → Seed) (tags : Party G → Tag) :
    Sim a.2 key (answer D a key (.sign h sds tags) (t, T)) (Front.answer D a (.sign h sds tags)) (world T f c) (Moved key) := by
  refine take_sim L s.2 T h 4 _ _ fun u g hu hst p hg F Φ hF => ?_
  have mu := List.mem_of_getElem? hu
  obtain ⟨S, -, hS, -⟩ := (s.2.well u mu).listed (by omega)
  simp only [sign, hS, shadow, Option.elim_some, mean_bind', after_obind, after_need, after_odiscard]
  rw [Mirrors.highs]
  refine mean_mono _ fun l _ => ?_
  have no : F (none, l.2) ≤ Φ none (world l.2 f c) := hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
  rcases hp : l.1 with _ | pads
  · simpa [Option.filter_eq_none_iff.2] using no
  simp only [Option.map_some, Option.elim_some, after_obind, after_oget, after_test, p, le_refl, Nat.reduceLeDiff, if_true,
    show (world l.2 f c).1.tags = f.tags from rfl]
  rcases hX : t.aims u.last with _ | X
  · simpa using no
  have q1 : (∀ x ∈ S.honest.erase u.i, f.tags (u.last, x, u.i) = some (tags x)) ↔ ∀ x ∈ S.honest.erase u.i, t.tags (u.last, x, u.i) = some (tags x) :=
    forall₂_congr fun x hx => by rw [Sign.tags_eq L s mu p.ge hS hX x hx]
  simp only [q1, Option.map_some, Option.some.injEq, Option.filter_some, Option.isSome_some, true_and, decide_eq_true_eq]
  split_ifs with q
  swap; · simpa using no
  choose st m m1 m2 m3 m4 m5 using Sign.members L s mu p hS hX
  let I (n : ℕ) (s' : Core.State G) : Prop := (s'.key = c.key ∧ s'.books = c.books ∧ s'.log.teams = c.log.teams ∧ s'.log.aimed = c.log.aimed) ∧
    ∀ z, (∀ j : Fin G.ρ.K, j.val < n → z ≠ ν.of u j) → s'.log.attempts z = c.log.attempts z
  let up (j : Fin G.ρ.K) := Sign.raise (ν.of u j) (attempt t ν u j (st j)) (m j) (u.target X j)
  let new (j : Fin G.ρ.K) (r : Option (Ready G.ρ × Bytes)) : Core.Stage := (u.target X j).elim (st j) fun _ => if r.isSome then .flagged else .done
  have fresh (j : Fin G.ρ.K) s' (i : I j s') : s'.log.attempts (ν.of u j) = c.log.attempts (ν.of u j) :=
    i.2 _ fun j' l e => l.ne (congrArg Fin.val (ν.of_inj u e)).symm
  have put (j : Fin G.ρ.K) r s' (i : I j s') : (up j r s').log.attempts = update s'.log.attempts (ν.of u j) (some (attempt t ν u j (new j r))) := by
    simp only [up, new, Sign.raise]
    rcases u.target X j with _ | y
    · rw [Option.elim_none, Option.elim_none, ← m3, ← fresh j s' i, update_eq_self]
    · rfl
  have keep (j : Fin G.ρ.K) s' r (i : I j s') : I (j + 1) (up j r s') := by
    refine ⟨?_, fun z hz => by rw [put j r s' i, update_of_ne (hz j (Nat.lt_succ_self _))]; exact i.2 z fun j' l => hz j' (by omega)⟩
    simp only [up, Sign.raise]
    rcases u.target X j with _ | y <;> exact i.1
  have start : I 0 c := ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  simp only [Option.elim_some, after_obind, after_lift, after_opure, mean_bind', mean_pure']
  refine le_of_le_of_eq ?_ (after_each _ (fun j => sample (flag (D := D) (key.rest u.i S) (u.target X j))) (fun _ r => r.isSome) up I f
    (fun j s' i T Φ => m2 j ▸ Sign.after_flag (m5 j s' (fresh j s' i) i.1.2.2.1).1 (m5 j s' (fresh j s' i) i.1.2.2.1).2 T Φ) keep start _ _).symm
  rw [mean_run_samples]
  refine mean_mono _ fun r _ => ?_
  by_cases fine : (flagged t h u S r).Fine
  swap; · exact Stepped.free hF fine _ _ _
  have mem := (mem_set (t' := flagged t h u S r) (v := { u with stage := 5, passed := 5, ready := r }) s.2.shape hu rfl).2 (.inl rfl)
  have hr : ∀ j, ∀ y ∈ r j, u.target X j = some y := by
    obtain ⟨X', x1, x2⟩ := fine.2.ready _ mem rfl
    cases hX.symm.trans x1
    exact x2
  have sent : ∀ j, ∀ y ∈ r j, (u.i, S, u.last, j, y.1.input) ∈ (flagged t h u S r).flags := fun j y hy =>
    List.mem_append_left _ (List.mem_filterMap.2 ⟨j, List.mem_finRange j, by rw [show r j = some y from hy]; rfl⟩)
  have old : ∀ x ∈ t.flags, x ∈ (flagged t h u S r).flags := fun _ => List.mem_append_right _
  obtain ⟨b1, b2⟩ := folds_at (g := fun j => up j (r j)) (fun s' => s'.log.attempts) (ν.of_inj u)
    (new := fun j => some (attempt t ν u j (new j (r j)))) I (fun j s' => keep j s' _) (fun j s' => put j _ s') start
  obtain ⟨⟨⟨k1, k2, k3, k4⟩, -⟩, k5⟩ := folds_inv (g := fun j => up j (r j))
    (fun n s' => I n s' ∧ ∀ y ∈ s'.log.flagged, Released (flagged t h u S r).flags y) (fun j s' i => ⟨keep j s' _ i.1, fun z hz => by
      simp only [up, Sign.raise] at hz
      rcases hy : u.target X j with _ | y <;> rw [hy] at hz
      · exact i.2 z hz
      simp only [Option.elim_some, Core.Record.flag] at hz
      split_ifs at hz with w
      swap; · exact i.2 z hz
      rcases List.mem_cons.1 hz with rfl | hz
      swap; · exact i.2 z hz
      obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 w.1
      cases hy.symm.trans (hr j y' hy')
      refine ⟨_, sent j y hy', rfl, fun l hl => ?_⟩
      by_cases e : l = u.i
      · exact e ▸ sent j y hy'
      obtain ⟨b, hb, e'⟩ := w.2 l (mem_erase.2 ⟨e, m2 j ▸ hl⟩)
      rw [i.1.2 _ fun j' _ z => e (congrArg Prod.fst z)] at hb
      exact old _ (Sign.others L s mu p hS hX (m4 j) hy hl hb e')⟩) (s := c) ⟨start, fun y hy => Released.mono old (L.flagged y hy)⟩
  have n : u.Then { u with stage := 5, passed := 5, ready := r } :=
    ⟨rfl, rfl, fun _ => ⟨by simp, rfl, rfl, rfl⟩, fun _ => ⟨by simp, rfl, rfl⟩, fun z => by omega⟩
  refine hF _ _ _ (.inr ⟨_, _, rfl, .inr ⟨_, ν, f, _, rfl, rfl, ?_⟩⟩)
  refine L.set s.2.shape hu rfl n rfl rfl (fun _ _ => rfl) rfl (fun _ => ⟨.inl ⟨by omega, rfl⟩, L.room u mu (by omega)⟩) (fun _ => .inl p.ge)
    (fun _ => le_rfl) (fun _ _ _ _ _ => .rfl) (fun z hz => b2 z (hz (by simp))) k3 (fun _ j => ⟨_, ⟨nofun, nofun, nofun, fun _ => ?_⟩, b1 j⟩)
    (by simp) L.key₁ (k1.trans L.key₂) L.gid (k2.trans L.books) L.given L.next (k4 ▸ L.aimed) k5 (by simp [shadow, flagged, St.put, hS, hX])
    (L.owed.put s.2.shape hu rfl n rfl rfl rfl) (L.listed.put s.2.shape hu rfl old fun _ S' e j y hy => ?_)
    (L.tags.put s.2.shape hu rfl n (fun _ => p.ge) rfl)
  · have free : u.i ∉ t.done (u.last, j) := fun z => by
      obtain ⟨v, hv, v1, v2, v3, -⟩ := s.2.done _ _ _ z
      cases s.2.one_last s.1 hv mu (by omega) p.ge v3 v1
      omega
    show if (r j).isSome then new j (r j) = if u.i ∈ t.done (u.last, j) then .answered else .flagged else new j (r j) = .shown ∨ new j (r j) = .done
    rcases e : r j with _ | y
    · simp only [new]
      rcases u.target X j with _ | y
      · simpa using m1 j
      · simp
    · simp [new, hr j y e, free]
  · cases hS.symm.trans e
    exact sent j y hy
end RimeCapped.Levers.Any.Middle
