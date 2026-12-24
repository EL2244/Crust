import RimeCapped.Levers.Proof.Any.Front.LinkBase
/-! # Any T of N: the relation between the middle game and the front with the core -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (Tag)
variable {G : Sharing} {D : Draws G} {α β γ : Type}

/-- The number of the first attempt of each run, and the first attempt of the run that joined a view. -/
structure Names (G : Sharing) where (st : ℕ → ℕ) (ld : Dig → Name G)
def Names.of (ν : Names G) (u : Rec G) (j : ℕ) : Name G := (u.i, ν.st u.run + j)
def Names.team (ν : Names G) (vw : Dig) (j : ℕ) : Name G := ((ν.ld vw).1, (ν.ld vw).2 + j)
/-- What the front keeps of a record. -/
def shadow (t : St G) (ν : Names G) (u : Rec G) : Front.Shadow G :=
  ⟨u.i, u.stage, u.passed, u.cm, u.cm', u.sent, u.first, ν.st u.run, u.S, u.list, u.sums, u.vw, u.last, u.pk, u.file,
    if 2 ≤ u.passed then (t.joined u.vw).map (·.seeds) else none, if 4 ≤ u.passed then (t.aims u.last).map (·.seeds) else none, u.lows,
    fun j => (u.kept j).map fun k => u.fine j + steps k.I (k.y.2 - (u.y j).2), u.live, fun j => (u.ready j).isSome⟩
/-- The stage of the attempt j in the core. -/
def Staged (t : St G) (u : Rec G) (j : Fin G.ρ.K) (g : Core.Stage) : Prop :=
  (u.passed = 2 → g = .drawn) ∧ (u.passed = 3 → if (u.kept j).isSome then g = .kept else g = .drawn ∨ g = .dropped) ∧
  (u.passed = 4 → g = if (u.kept j).isSome then .shown else .done) ∧
  (u.passed = 5 → if (u.ready j).isSome then g = if u.i ∈ t.done (u.last, j) then .answered else .flagged else g = .shown ∨ g = .done)
def attempt (t : St G) (ν : Names G) (u : Rec G) (j : Fin G.ρ.K) (g : Core.Stage) : Core.Attempt G Pair :=
  ⟨u.first + j % G.ρ.ns, (t.joined u.vw).map fun _ => ν.team u.vw j, g,
    (u.kept j).map fun k => ⟨(t.joined u.vw).bind fun _ => u.es j, k.I, k.y.2 - (u.y j).2⟩, u.y j⟩
/-- The team of the attempts j on a joined view. -/
def Teamed (t : St G) (ν : Names G) (vw : Dig) (J : Joined G) (j : Fin G.ρ.K) (o : Option (Core.Team G Challenge)) : Prop :=
  ∃ num aim val, o = some ⟨J.S, num, J.x j, J.os, J.keys j, aim, val⟩ ∧ (∀ v ∈ t.sessions, 2 ≤ v.passed → v.vw = vw → num v.i = ν.st v.run + j) ∧
    (aim ≠ none → ∃ v ∈ t.sessions, 4 ≤ v.passed ∧ v.vw = vw ∧ ∃ X ∈ t.aims v.last, (X.hit j).isSome) ∧
    ∀ v ∈ t.sessions, 4 ≤ v.passed → v.vw = vw → ∀ X ∈ t.aims v.last, ∀ x ∈ X.hit j, ∀ k ∈ v.kept j, aim = some (k.I, x.1) ∧ val = x.2.2
/-- What is owed is the sum of the responses without masks. -/
def Owed (key : Key G) (t : St G) : Prop := ∀ vw, ∀ X ∈ t.aims vw, ∀ j, ∀ x ∈ X.hit j, ∀ Y : Party G → Vec 5 ℤ,
  (∀ v ∈ t.sessions, v.passed = 5 → v.last = vw → Y v.i = (v.y j).1) →
    t.owed (vw, j) = ∑ l ∈ t.done (vw, j), (Y l + scale x.2.2 (key.answering l X.S))
/-- Each flag that was set is on the list. -/
def Listed (t : St G) : Prop := ∀ v ∈ t.sessions, v.passed = 5 → ∀ S ∈ v.S, ∀ j, ∀ r ∈ v.ready j, (v.i, S, v.last, j, r.1.input) ∈ t.flags
/-- The front's tags are those of the middle game wherever they are read. -/
def Tags (t : St G) (tags : Dig × Party G × Party G → Option Tag) : Prop := (∀ z, tags z ≠ none → t.tags z ≠ none) ∧
  ∀ v ∈ t.sessions, 4 ≤ v.passed → ∀ S ∈ v.S, ∀ l ∈ S.honest.erase v.i, tags (v.last, v.i, l) = t.tags (v.last, v.i, l)
/-- The relation on states. It does not read the front's table. -/
structure Tied (key : Key G) (ν : Names G) (t : St G) (f : Front.State D) (c : Core.State G) : Prop where
  key₁ : f.key = t.key
  key₂ : c.key = t.key
  gid : f.gid = t.gid
  books : c.books = t.books
  given : f.given = t.given
  next : ∀ i, (t.books i).next ≤ (t.books i).att
  aimed : ∀ y ∈ c.log.aimed, y ∈ t.aimed
  flagged : ∀ y ∈ c.log.flagged, Released t.flags y
  shadows : f.sessions = t.sessions.map (shadow t ν)
  early : ∀ u ∈ t.sessions, u.passed < 3 → ∀ j, u.kept j = none
  attempts : ∀ u ∈ t.sessions, 2 ≤ u.passed → ∀ j : Fin G.ρ.K, ∃ g, Staged t u j g ∧ c.log.attempts (ν.of u j) = some (attempt t ν u j g)
  room : ∀ u ∈ t.sessions, 2 ≤ u.passed → ν.st u.run + G.ρ.K ≤ (t.books u.i).att
  apart : ∀ u ∈ t.sessions, ∀ v ∈ t.sessions, 2 ≤ u.passed → 2 ≤ v.passed → u.i = v.i → u.run ≠ v.run →
    ν.st u.run + G.ρ.K ≤ ν.st v.run ∨ ν.st v.run + G.ρ.K ≤ ν.st u.run
  lead : ∀ vw, (t.joined vw).isSome → ∃ v ∈ t.sessions, 2 ≤ v.passed ∧ v.vw = vw ∧ ν.ld vw = (v.i, ν.st v.run)
  teams : ∀ vw, ∀ J ∈ t.joined vw, ∀ j : Fin G.ρ.K, Teamed t ν vw J j (c.log.teams (ν.team vw j))
  owed : Owed key t
  listed : Listed t
  tags : Tags t f.tags

variable {key : Key G} {ν ν' : Names G} {t t' : St G} {f f' : Front.State D} {c c' : Core.State G} {h : ℕ} {u u' v : Rec G}
/-- The record u' follows u, and keeps what u has fixed. -/
structure Rec.Then (u u' : Rec G) : Prop where
  run : u'.run = u.run
  i : u'.i = u.i
  two : 2 ≤ u.passed → 2 ≤ u'.passed ∧ u'.vw = u.vw ∧ u'.S = u.S ∧ u'.y = u.y
  four : 4 ≤ u.passed → 4 ≤ u'.passed ∧ u'.last = u.last ∧ u'.kept = u.kept
  five : u.passed = 5 → u'.passed = 5 ∧ u'.ready = u.ready
theorem Rec.Then.refl (u : Rec G) : u.Then u := ⟨rfl, rfl, fun c => ⟨c, rfl, rfl, rfl⟩, fun c => ⟨c, rfl, rfl⟩, fun c => ⟨c, rfl⟩⟩
section Put
variable (hs : t.Shape) (hu : t.sessions[h]? = some u) (e : t'.sessions = t.sessions.set h u')
include hs hu e
theorem mem_set : v ∈ t'.sessions ↔ v = u' ∨ v ∈ t.sessions ∧ v.run ≠ u.run := e ▸ St.mem_put hs hu
/-- Each old record has a follower. -/
theorem follower (n : u.Then u') (hv : v ∈ t.sessions) : ∃ v' ∈ t'.sessions, v.Then v' ∧ (v' = v ∨ v = u ∧ v' = u') := by
  by_cases q : v.run = u.run
  · cases hs.eq (St.mem_all hv) (St.mem_all (List.mem_of_getElem? hu)) q
    exact ⟨u', (mem_set hs hu e).2 (.inl rfl), n, .inr ⟨rfl, rfl⟩⟩
  · exact ⟨v, (mem_set hs hu e).2 (.inr ⟨hv, q⟩), .refl v, .inl rfl⟩
theorem map_set {F F' : Rec G → α} (same : ∀ v ∈ t.sessions, v.run ≠ u.run → F' v = F v) :
    t'.sessions.map F' = (t.sessions.map F).set h (F' u') := by
  rw [e]
  refine List.ext_getElem? fun n => ?_
  simp only [List.getElem?_map, List.getElem?_set, List.length_map]
  split_ifs with q
  · rfl
  · rfl
  · rcases hv : t.sessions[n]? with _ | v
    · rfl
    · exact congrArg some (same v (List.mem_of_getElem? hv) (hs.ne hv hu (Ne.symm q)))
theorem Owed.put (o : Owed key t) (n : u.Then u') (ai : t'.aims = t.aims) (d : t'.done = t.done) (w : t'.owed = t.owed) : Owed key t' := by
  intro vw X hX j x hx Y hY
  rw [d, w]
  refine o vw X (ai ▸ hX) j x hx Y fun v hv p l => ?_
  obtain ⟨v', m, n', -⟩ := follower hs hu e n hv
  rw [← n'.i, ← (n'.two (by omega)).2.2.2]
  exact hY v' m (n'.five p).1 ((n'.four (by omega)).2.1.trans l)
theorem Listed.put (o : Listed t) (fl : ∀ x ∈ t.flags, x ∈ t'.flags)
    (new : u'.passed = 5 → ∀ S ∈ u'.S, ∀ j, ∀ r ∈ u'.ready j, (u'.i, S, u'.last, j, r.1.input) ∈ t'.flags) : Listed t' := fun v hv p => by
  rcases (mem_set hs hu e).1 hv with rfl | c
  · exact new p
  · exact fun S hS j r hr => fl _ (o v c.1 p S hS j r hr)
theorem Tags.put {tags} (o : Tags t tags) (n : u.Then u') (same : 4 ≤ u'.passed → 4 ≤ u.passed) (w : t'.tags = t.tags) : Tags t' tags := by
  refine ⟨w ▸ o.1, fun v hv p => ?_⟩
  rw [w]
  rcases (mem_set hs hu e).1 hv with rfl | c
  · have p' := same p
    rw [n.i, (n.four p').2.1, (n.two (by omega)).2.2.1]
    exact o.2 u (List.mem_of_getElem? hu) p'
  · exact o.2 v c.1 p
end Put
theorem Released.mono {l l' : List (Flag G)} (h : ∀ x ∈ l, x ∈ l') {y : Bytes} (r : Released l y) : Released l' y :=
  let ⟨x, a, b, c⟩ := r; ⟨x, h _ a, b, fun i hi => h _ (c i hi)⟩
/-- Attempts of different runs have different names. -/
theorem Tied.of_ne (L : Tied key ν t f c) (hu : u ∈ t.sessions) (hv : v ∈ t.sessions) (p : 2 ≤ u.passed) (p' : 2 ≤ v.passed) (e : u.run ≠ v.run)
    (j j' : Fin G.ρ.K) : ν.of u j ≠ ν.of v j' := fun q => by
  have := L.apart u hu v hv p p' (congrArg Prod.fst q) e
  have : ν.st u.run + j = ν.st v.run + j' := congrArg Prod.snd q
  have := j.2; have := j'.2; omega
theorem Names.of_inj (ν : Names G) (u : Rec G) : Injective fun j : Fin G.ρ.K => ν.of u j :=
  fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Prod.snd e))
/-- One session changes, with its attempts. Joined and aimed views and teams stay. -/
theorem Tied.set (L : Tied key ν t f c) (hs : t.Shape) (hu : t.sessions[h]? = some u) (e : t'.sessions = t.sessions.set h u') (n : u.Then u')
    (jo : t'.joined = t.joined) (ai : t'.aims = t.aims) (st : ∀ k, k ≠ u.run → ν'.st k = ν.st k) (ld : ν'.ld = ν.ld)
    (two : 2 ≤ u'.passed → (2 ≤ u.passed ∧ ν'.st u.run = ν.st u.run ∨
      u.passed < 2 ∧ ν'.st u.run = (t.books u.i).att ∧ t.joined u'.vw = none) ∧ ν'.st u.run + G.ρ.K ≤ (t'.books u.i).att)
    (four : 4 ≤ u'.passed → 4 ≤ u.passed ∨ t.aims u'.last = none) (later : ∀ i, (t.books i).att ≤ (t'.books i).att)
    (done : ∀ v ∈ t.sessions, v.run ≠ u.run → v.passed = 5 → ∀ j, v.i ∈ t'.done (v.last, j) ↔ v.i ∈ t.done (v.last, j))
    (frame : ∀ m, (2 ≤ u'.passed → ∀ j : Fin G.ρ.K, m ≠ ν'.of u' j) → c'.log.attempts m = c.log.attempts m) (teams : c'.log.teams = c.log.teams)
    (own : 2 ≤ u'.passed → ∀ j : Fin G.ρ.K, ∃ g, Staged t' u' j g ∧ c'.log.attempts (ν'.of u' j) = some (attempt t' ν' u' j g))
    (early : u'.passed < 3 → ∀ j, u'.kept j = none) (key₁ : f'.key = t'.key) (key₂ : c'.key = t'.key) (gid : f'.gid = t'.gid)
    (books : c'.books = t'.books) (given : f'.given = t'.given) (next : ∀ i, (t'.books i).next ≤ (t'.books i).att)
    (aimed : ∀ y ∈ c'.log.aimed, y ∈ t'.aimed) (flagged : ∀ y ∈ c'.log.flagged, Released t'.flags y)
    (shadows : f'.sessions = f.sessions.set h (shadow t' ν' u')) (owed : Owed key t') (listed : Listed t') (tags : Tags t' f'.tags) :
    Tied key ν' t' f' c' := by
  have mu := List.mem_of_getElem? hu
  have far : 2 ≤ u'.passed → ∀ v ∈ t.sessions, v.run ≠ u.run → 2 ≤ v.passed → v.i = u.i →
      ν.st v.run + G.ρ.K ≤ ν'.st u.run ∨ ν'.st u.run + G.ρ.K ≤ ν.st v.run := fun p v hv q p' ei => by
    rcases (two p).1 with ⟨a, b⟩ | ⟨-, b, -⟩
    · exact b ▸ L.apart v hv u mu p' a ei q
    · exact .inl (b ▸ ei ▸ L.room v hv p')
  have keepst : ∀ v ∈ t.sessions, 2 ≤ v.passed → ν'.st v.run = ν.st v.run := fun v hv p => by
    by_cases q : v.run = u.run
    · cases hs.eq (St.mem_all hv) (St.mem_all mu) q
      exact ((two (n.two p).1).1.resolve_right fun z => absurd p z.1.not_ge).2
    · exact st _ q
  have tm : ν'.team = ν.team := by funext vw j; simp only [Names.team, ld]
  refine ⟨key₁, key₂, gid, books, given, next, aimed, flagged, ?_, fun v hv => ?_, fun v hv p j => ?_, fun v hv p => ?_,
    fun v hv w hw p p' ei q => ?_, fun vw hj => ?_, fun vw J hJ j => ?_, owed, listed, tags⟩
  · rw [shadows, L.shadows, map_set hs hu e fun v _ q => ?_]
    simp only [shadow, jo, ai, st _ q]
  · exact ((mem_set hs hu e).1 hv).elim (· ▸ early) fun z => L.early v z.1
  · rcases (mem_set hs hu e).1 hv with rfl | ⟨m, q⟩
    · exact own p j
    obtain ⟨g, g1, g2⟩ := L.attempts v m p j
    refine ⟨g, ⟨g1.1, g1.2.1, g1.2.2.1, fun z => by simpa only [done v m q z j] using g1.2.2.2 z⟩, ?_⟩
    have : ν'.of v j = ν.of v j := by simp only [Names.of, st _ q]
    rw [this, frame _ fun p' j' z => ?_, g2]
    · simp only [attempt, jo, tm]
    · have := far p' v m q p ((congrArg Prod.fst z).trans n.i)
      have : ν.st v.run + j = ν'.st u'.run + j' := congrArg Prod.snd z
      rw [n.run] at this
      have := j.2; have := j'.2; omega
  · rcases (mem_set hs hu e).1 hv with rfl | ⟨m, q⟩
    · rw [n.run, n.i]; exact (two p).2
    · exact st _ q ▸ (L.room v m p).trans (later _)
  · rcases (mem_set hs hu e).1 hv with rfl | ⟨m, a⟩ <;> rcases (mem_set hs hu e).1 hw with rfl | ⟨m', b⟩
    · exact absurd rfl q
    · rw [n.run, st _ b]; exact (far p w m' b p' (ei.symm.trans n.i)).symm
    · rw [n.run, st _ a]; exact far p' v m a p (ei.trans n.i)
    · rw [st _ a, st _ b]; exact L.apart v m w m' p p' ei q
  · obtain ⟨v, m, p, a, b⟩ := L.lead vw (jo ▸ hj)
    obtain ⟨v', m', n', -⟩ := follower hs hu e n m
    exact ⟨v', m', (n'.two p).1, (n'.two p).2.1.trans a, by rw [ld, b, n'.i, n'.run, keepst v m p]⟩
  · rw [jo] at hJ
    obtain ⟨num, aim, val, a1, a2, a3, a4⟩ := L.teams vw J hJ j
    refine ⟨num, aim, val, by rw [tm, teams, a1], fun v hv p q => ?_, fun z => ?_, fun v hv p q X hX => ?_⟩
    · rcases (mem_set hs hu e).1 hv with rfl | ⟨m, b⟩
      · rcases (two p).1 with ⟨a, b⟩ | ⟨-, -, b⟩
        · rw [n.i, n.run, b]; exact a2 u mu a ((n.two a).2.1.symm.trans q)
        · rw [q, hJ] at b; cases b
      · exact st _ b ▸ a2 v m p q
    · obtain ⟨v, m, p, a, b⟩ := a3 z
      obtain ⟨v', m', n', -⟩ := follower hs hu e n m
      exact ⟨v', m', (n'.four p).1, (n'.two (by omega)).2.1.trans a, by rwa [ai, (n'.four p).2.1]⟩
    · rw [ai] at hX
      rcases (mem_set hs hu e).1 hv with rfl | ⟨m, -⟩
      · rcases four p with a | a
        · rw [(n.four a).2.2]; exact a4 u mu a ((n.two (by omega)).2.1.symm.trans q) X ((n.four a).2.1 ▸ hX)
        · rw [a] at hX; cases hX
      · exact a4 v m p q X hX
end RimeCapped.Levers.Any.Middle
