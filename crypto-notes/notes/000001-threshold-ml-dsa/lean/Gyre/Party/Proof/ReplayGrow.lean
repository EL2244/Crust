import Gyre.Party.Proof.ReplayLog
/-! # Naming: what a handler adds to the log -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical
open Gyre.Engine (Plan)
variable {w : World} {d : Lead} {M : Plan Two} {a : Answers}

theorem object_rest {O : Oracles} (d : Lead) (a : Answers) : (d.object O a).vouched = d.vouched ∧ (d.object O a).plan = d.plan ∧
    (d.object O a).locked = d.locked ∧ (d.object O a).mode = d.mode := by
  refine ⟨?_, (same_object O d a).plan, (same_object O d a).locked, (same_object O d a).mode⟩
  rw [object_eq]
  split; · rfl
  rename_i h; clear h
  generalize a.filter _ = l
  induction l generalizing d with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih]; unfold objectStep; split <;> [split <;> rfl; rfl]
theorem decoded_some {dec kind n t g e} (h : d.decoded dec a kind n t = some (g, e)) : ∃ l, e = d.name l := by
  obtain ⟨_, -, q⟩ := Option.map_eq_some_iff.1 h
  cases q; exact ⟨_, name_append ..⟩
theorem opening_some {O dec n o own e} (h : d.opening O dec a n = some (o, own, e)) : ∃ l V v, e = { d.name l with view := V, vouched := v } := by
  obtain ⟨⟨g, e'⟩, h1, q⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨l, rfl⟩ := decoded_some h1
  cases q; exact ⟨_, _, _, rfl⟩
theorem enter_locked {H E} (P : Plan Fq) (h : d.locked = true) : (d.enter H E P).locked = true := by
  unfold Lead.enter; split
  · rfl
  · split_ifs <;> exact h
  · exact h
abbrev World.dispatch' (w : World) (d : Lead) (a : Answers) := Party.dispatch w.H w.E w.O w.Ends w.dec w.assemble d a
theorem dispatch_locked (h : w.Takes d M a) (hl : d.locked = true) : (w.dispatch' d a).2.mode = .over ∨ (w.dispatch' d a).2.locked = true := by
  have hm : d.mode = .running := by by_contra n; rw [h.free n] at hl; cases hl
  have nd := h.node (.inl hm)
  have g := nd.gram
  unfold World.dispatch' Party.dispatch
  rw [hm, nd.plan]
  rw [hl] at g
  cases M <;> simp only [Plan.map]
  case sum => cases g.1
  case echo =>
    have := (object_rest (O := w.O) d a).2.2.1.trans hl
    split_ifs
    · unfold Lead.strike; dsimp only; split
      exacts [.inl rfl, .inr ((same_foldl _ (fun c x => by split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) _ _).locked.trans hl)]
    · exact .inr this
    · exact .inr this
    · unfold Lead.relay; dsimp only; split
      exacts [.inl rfl, .inr (enter_locked _ this)]
  case «show» =>
    unfold Lead.shares
    split
    · dsimp only; rw [if_pos hl]; exact .inl rfl
    obtain ⟨l, V, v, rfl⟩ := opening_some ‹_›
    dsimp only
    split
    · rw [if_pos hl]; exact .inl rfl
    · split_ifs; exacts [.inr rfl, .inl rfl, .inr rfl]
    · exact .inr (enter_locked _ (by split <;> exact hl))
    · exact .inr (enter_locked _ hl)
  case tell =>
    split
    · exact .inl rfl
    unfold Lead.signature
    cases q : d.decoded w.dec a 10 _ 0 with
    | none => exact .inl rfl
    | some p =>
      obtain ⟨l, e⟩ := decoded_some (g := p.1) (e := p.2) q
      simp only [Option.elim_some, e]
      unfold Option.elim; split
      exacts [.inr hl, .inl rfl]
  case store => unfold Lead.stored; split <;> exact .inl rfl
  all_goals exact .inl rfl
section
variable {d₁ : Lead} (n : Near d d₁) (l : d₁.locked = false)
  (er : d.mode = .running → tagOf d.plan ≠ 3 → d.log.length = 2 → ∀ x ∈ a, x.2.head? = some 11 → x.1 - 1 < d.book.lied.length →
    d₁.book.lied.getD (x.1 - 1) false = true ∨ recorded d₁ 1 x.1 = none)
include n l er
theorem grows_vote (o : ¬ d₁.Objected) : Grows d a d₁.vote.2 :=
  ⟨{ d₁ with vouched := (0, d₁.vouched.2) }, _, _, _, { n with }, rfl, l, nofun, by simp, fun _ => ⟨by simp, by simp⟩, by simp,
    fun a b => absurd ⟨n.length.trans b, a⟩ o, nofun, .inr (.inl rfl), er⟩
theorem grows_ask (v : d₁.vouched = d.vouched) (p : d₁.plan = d.plan) (m : d.mode = .running) : Grows d a d₁.askAnswers.2 :=
  ⟨d₁, _, _, _, n, rfl, l, nofun, by simp, fun _ => ⟨by simp, fun _ => ⟨p, .inl m⟩⟩, by simp, fun _ _ => rfl, nofun, .inl (by rw [v]), er⟩
theorem grows_plain (v : d₁.vouched = d.vouched) (o : ¬ d₁.Objected) (k : d.task.kind ≠ .reshare) {x : Fin 256} (hx : x = 3 ∨ x = 4) (b) :
    Grows d a (d₁.send (x :: b) [] .running).2 :=
  ⟨d₁, _, _, _, n, rfl, l, nofun, by rcases hx with rfl | rfl <;> simp, fun r => absurd r k, by rcases hx with rfl | rfl <;> simp,
    fun a b => absurd ⟨n.length.trans b, a⟩ o, nofun, .inl (by rw [v]), er⟩
end
theorem dispatch_grows (h : w.Takes d M a) (hl : d.locked = false) (h1 : d.mode ≠ .dealing) (h2 : d.mode ≠ .seeds)
    (h3 : d.mode = .votes → 3 ≤ d.log.length)
    (rs : d.task.kind = .reshare → d.mode = .running → ∃ K, d.plan = .echo (.lock K)) :
    (w.dispatch' d a).2.mode = .over ∨ (w.dispatch' d a).2.locked = true ∨ Grows d a (w.dispatch' d a).2 := by
  unfold World.dispatch' Party.dispatch
  cases hm : d.mode
  case dealing => exact absurd hm h1
  case seeds => exact absurd hm h2
  case «over» => exact .inl rfl
  case votes =>
    simp only [Lead.relay]
    split
    · exact .inl rfl
    · exact .inr (.inr ⟨_, [byte 9], _, .seeds, by exact { near_name d _ with }, rfl, hl, nofun, by decide, fun _ => ⟨by decide, by simp⟩, fun e => absurd e (by decide),
        fun _ e => by have := h3 hm; omega, fun _ => hm, .inr (.inr ⟨rfl, by rw [hm]; nofun⟩), by rw [hm]; nofun⟩)
  case answers =>
    have l3 := ((h.node (.inr hm)).first hm).2.1
    simp only [Lead.answered]
    generalize hc : List.foldl _ d d.objections = c
    have n : Near d c := hc ▸ near_fold _ (fun c x => by split; exacts [.refl c, near_missed ..]) ..
    have s : Same d c := hc ▸ same_foldl _ (fun c x => by split; exacts [Same.rfl', same_missed ..]) ..
    have v : c.vouched = d.vouched := by
      rw [← hc]; generalize d.objections = l at *; clear hc
      refine List.foldlRecOn (motive := fun c : Lead => c.vouched = d.vouched) _ _ rfl fun c e x _ => ?_
      split; · exact e
      unfold Lead.missed; split_ifs <;> exact e
    split
    · exact .inl rfl
    refine .inr (.inr ⟨_, [12], _, .running, by exact { n with }, rfl, s.locked.trans hl, nofun, by decide, fun _ => ⟨by decide, fun _ => ⟨s.plan, .inr hm⟩⟩,
      fun _ => ⟨hm, rfl, fun i hi => ?_⟩, fun _ e => by omega, nofun, .inl (by rw [v]), by rw [hm]; nofun⟩)
    rw [n.members, n.objections (by omega), List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hi), List.getElem_map,
      List.getElem_idxOf]
    exact ⟨_, List.append_assoc ..⟩
  have nd := h.node (.inl hm)
  have g := nd.gram
  have pl := nd.plan
  rw [hl] at g
  obtain ⟨on, oe⟩ := object_near (O := w.O) d a
  obtain ⟨o1, o2, o3, -⟩ := object_rest (O := w.O) d a
  cases M <;> simp only [Plan.map] at pl <;> rw [pl] <;> dsimp only
  case sum v k =>
    have nk : d.task.kind ≠ .reshare := fun r => by obtain ⟨K, e⟩ := rs r hm; rw [pl] at e; cases e
    simp only [Lead.parts]
    generalize hL : List.map _ (List.filter _ a) = L
    obtain ⟨on, oe⟩ := object_near (O := w.O) (d.name L) a
    obtain ⟨o1, o2, o3, -⟩ := object_rest (O := w.O) (d.name L) a
    have n := (near_name d L).trans on
    have er : d.mode = .running → tagOf d.plan ≠ 3 → d.log.length = 2 → ∀ x ∈ a, x.2.head? = some 11 → x.1 - 1 < d.book.lied.length →
        ((d.name L).object w.O a).book.lied.getD (x.1 - 1) false = true ∨ recorded ((d.name L).object w.O a) 1 x.1 = none :=
      fun _ _ e x hx q r => oe e x hx q (by rwa [show (d.name L).book.lied.length = _ from marks_length ..])
    generalize (d.name L).object w.O a = c at o1 o2 o3 n er
    have lc : c.locked = false := o3.trans hl
    split_ifs with c1 c2 c3 c4
    · exact .inr (.inr (grows_vote n lc er c1.2))
    · exact .inl rfl
    · exact .inr (.inr (grows_ask (d₁ := { c with sums := _, request := _ }) { n with } lc er o1 o2 hm))
    · unfold Lead.announce
      dsimp only
      split
      · exact .inr (.inr (grows_vote (d₁ := { c with sums := _, view := _ }) { n with } lc er c3))
      · exact .inr (.inr (grows_plain (x := 3) (by exact { n with }) (by exact lc) (by exact er) (by exact o1) (by exact c3) nk (.inl rfl) _))
    · exact .inr (.inr (grows_plain (x := 4) (by exact { n with }) (by exact lc) (by exact er) (by exact o1) (by exact c3) nk (.inr rfl) _))
  case echo k =>
    have lc := o3.trans hl
    have er : d.mode = .running → tagOf d.plan ≠ 3 → d.log.length = 2 → ∀ x ∈ a, x.2.head? = some 11 → x.1 - 1 < d.book.lied.length →
        (d.object w.O a).book.lied.getD (x.1 - 1) false = true ∨ recorded (d.object w.O a) 1 x.1 = none := fun _ _ => oe
    rw [if_neg (by rw [hl]; simp)]
    split_ifs with c1 c2
    · exact .inr (.inr (grows_ask on lc er o1 o2 hm))
    · exact .inr (.inr (grows_vote on lc er c1))
    simp only [Lead.relay]
    split
    · exact .inl rfl
    have t := g.1
    have ln (l) : ((d.object w.O a).name l).locked = false := lc
    cases k <;> simp [tagOf] at t
    · refine .inr (.inr ⟨_, [byte 5], _, .running, ?_, rfl, ?_, nofun, by decide, fun r => ?_, fun e => absurd e (by decide), ?_, nofun, ?_, ?_⟩) <;>
        try simp only [Plan.map, Lead.enter, ln, Bool.false_eq_true, not_false_eq_true, if_true]
      · exact { on.trans (near_name _ _) with }
      · obtain ⟨K, e⟩ := rs r hm; rw [pl] at e; cases e
      · exact fun a b => absurd ⟨on.length.trans b, a⟩ c1
      · exact .inr (.inr ⟨on.length, by rw [hm]; nofun⟩)
      · exact fun a b c x hx e r => (er a b c x hx e r).imp (marks_keep _ _) id
    · exact .inr (.inl rfl)
  case «show» v note k =>
    have er {c : Lead} : d.mode = .running → tagOf d.plan ≠ 3 → d.log.length = 2 → ∀ x ∈ a, x.2.head? = some 11 →
        x.1 - 1 < d.book.lied.length → c.book.lied.getD (x.1 - 1) false = true ∨ recorded c 1 x.1 = none := fun _ t => by
      rw [pl] at t; simp [tagOf] at t
    have no : ¬ d.Objected := fun c => c.2 (h.sorted.none c.1.le)
    unfold Lead.shares
    split
    · dsimp only; rw [if_neg (by rw [hl]; simp)]; exact .inr (.inr (grows_vote (near_name d _) hl er no))
    obtain ⟨l, V, v', rfl⟩ := opening_some ‹_›
    rename_i o _ _
    have t := (g.2 o).1
    dsimp only
    cases q : k o <;> rw [q] at t <;> simp [tagOf] at t <;> simp only [Plan.map]
    · split_ifs; exacts [.inr (.inl rfl), .inl rfl, .inr (.inl rfl)]
    · rw [if_neg (by rw [hl]; simp)]
      exact .inr (.inr (grows_vote (d₁ := { d.name l with view := V, vouched := v', set := _ }) { near_name d l with } hl er no))
  case tell => cases g.1
  case store => cases g
  all_goals exact .inl rfl
end Gyre.Party.Naming
