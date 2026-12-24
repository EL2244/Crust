import Seed.Witness.SessionMoreRun
/-! # Plays with a complaint, a restart and kept tails, and two rules that secrecy needs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {proc : F → Pr} {z : w.Draws Y} {σ₀ σ σ' : w.State} {L M : Finset F} {s : S}
  {H : (x : w.Call) → w.State → x.Reply Y × w.State}
  {rule : w.Rule} {real : Bool} {t : w.τ.Root} {φ : w.τ.Root → w.τ.Root}

theorem game_eq : game rule real z = (same Y w).host rule real z := by
  funext x σ
  cases x with
  | round π x =>
    have e : (same Y w).out z σ π x = out z σ π x := rfl
    simp only [game, Variant.host, reply, step, e]
    rcases out z σ π x with _ | ⟨m, y⟩
    · rfl
    · refine Prod.ext rfl ?_
      simp only [put]
  | _ => rfl
theorem install_from (hfix : ∀ t σ, H (.fix t) σ = game rule real z (.fix t) σ) (h : Crew w proc L M s σ₀.book)
    (e : Ended proc z σ₀ L M s σ t φ) (hc : #{j ∈ p.committee s | p.party s j ∈ σ₀.book.corrupt} ≤ p.f s) {j : F}
    (hj : j ∈ L) {k : w.Adversary Y α} {o} (hr : Runs H k { σ with fixed := (t, true) :: σ₀.fixed } o) :
    Runs H (install j k (each L fun _ => (.sid s, .show t, fun _ => none, fun _ => none))) σ o := by
  obtain rfl := e.att
  simp only [install, each, if_pos hj]
  refine Runs.ask ?_
  simp only [hfix, game, step]
  rw [if_pos (h.many.trans (card_le_card fun i hi => mem_filter.2 ⟨h.sub (h.part hi), h.sub (h.part hi),
    .inr ⟨proc i, (h.proc' i (h.part hi)).1, (h.proc' i (h.part hi)).2, e.since.log i hi _ (if_pos hi)⟩⟩))]
  simpa [e.since.book, e.since.fixed, hc] using hr
theorem exposedIn_sub (h : Team w proc M s) (X : Finset Pr) :
    w.exposedIn X (runOf' w proc M s) ⊆ {j ∈ M | proc j ∈ X} := fun j hj => by
  obtain ⟨-, x, hx, e⟩ := mem_filter.1 hj
  simp only [joinsOf] at hx
  split_ifs at hx with hM
  · exact mem_filter.2 ⟨hM, by_contra fun hn =>
      e ⟨proc j, hn, (h.proc j hM).1, (h.proc j hM).2, (Option.some.inj hx).symm⟩⟩
  · cases hx
/-- The true values after the run are the dealers' own. -/
theorem value_from (hw : w.Ok N B ε η) (h : Crew w proc L M s σ₀.book) (e : Ended proc z σ₀ L M s σ t φ)
    (h0 : ∀ π, (σ₀.mem π).joins = joinsOf w proc M → (σ₀.mem π).held = fun _ => none) (hm : σ'.mem = σ.mem) (Fl)
    (v : V) (x : F) : value σ' (runOf' w proc M s) (countedOf z (runOf' w proc M s) L, Fl) v x =
      (through (w.base.low (p.T s) L) (fun i => truePairs z (runOf' w proc M s) i 0 v) x).1 := by
  set r := runOf' w proc M s
  have hM : L ⊆ w.membersOf r := h.part.trans h.team.members.ge
  have pt := fun j hj => (h.proc' j (h.part hj)).2
  have hd : dom (p := p) r.1 (countedOf z r L) = L := by
    ext j
    rw [mem_dom]
    exact ⟨fun a => by by_contra b; simp [countedOf, b] at a, fun a => ⟨h.sub (h.part a), by simp [countedOf, a]⟩⟩
  have hr : ∀ j ∈ L, ∀ i ∈ L, (σ'.mem (proc j)).held i =
      some (hdealing z r i, some (hshare z r i (w.point (proc j))).1) := fun j hj i hi => by
    rw [hm, (e.has j hj).1.held]; exact if_pos hi
  have ht : ∀ i ∈ L, truth σ' r (countedOf z r L, Fl) i 0 = (hshare z r i 0).1 := fun i hi => by
    have hp := poly_row (z := z) hw hM h.many hi
    have ex : ∃ c, ∀ π y, (w.attempt π, (σ'.mem π).joins) = r → (σ'.mem π).held i = some (hdealing z r i, some y) →
        y = at' (p.f r.1) c (w.point π) := by
      obtain ⟨c, hc⟩ := hp
      refine ⟨c, fun π y e1 e2 => ?_⟩
      by_cases hπ : ∀ j ∈ L, π ≠ proc j
      · rw [hm, e.since.rest π hπ] at e1 e2
        rw [h0 π (congrArg Prod.snd e1)] at e2
        cases e2
      · simp only [not_forall, not_not] at hπ
        obtain ⟨j, hj, rfl⟩ := hπ
        rw [hr j hj i hi] at e2
        exact (Option.some.inj (Prod.mk.inj (Option.some.inj e2)).2).symm.trans (hc _)
    have hf : p.f r.1 + 1 ≤ #L := (hw.lt s).trans_le h.many
    simp only [truth, countedOf, if_pos hi, Option.map_some, Option.getD_some]
    rw [← through_poly hp hf 0, ← through_poly (g := at' (p.f r.1) _) ⟨_, fun _ => rfl⟩ hf 0]
    refine through_congr (fun j hj => ?_) 0
    have := family_at ex (ρ := proc j) (j := j) (if_pos (h.part hj)) (h.sub (h.part hj))
      (by rw [hm]; exact (e.has j hj).1.run) (pt j hj) (hr j hj i hi)
    rwa [pt j hj] at this
  rw [value, Frame.column, hd]
  exact congrArg Prod.fst ((through_map (w.base.low (p.T s) L)
    (LinearMap.proj (R := F) (φ := p.Pair) v) _ x).symm.trans
    (through_congr (fun i hi => by
      rw [ht i ((hw.low _ _ h.many).1 hi), hshare_zero]; rfl) x))
theorem crew_of (h : Team w proc L s) {b : w.Book} (h1 : b.corrupt = ∅) (h2 : ∀ j ∈ L, proc j ∉ b.wiped) :
    Crew w proc L L s b :=
  ⟨h.proc, h.sub, Subset.refl _, h.many, fun j hj => ⟨by simp [h1], h2 j hj⟩, fun _ a b => absurd a b⟩
/-- A row is safe if a is the one party that is corrupt or exposed, and nobody has voted in the run. -/
theorem safe_one (hw : w.Ok N B ε η) (h : Team w proc M s) (hi : Set.InjOn (p.party s) (p.committee s)) {a : F}
    (ha : a ∈ M) (h1 : 1 ≤ p.f s) {b : w.Book} (c1 : b.corrupt = {p.party s a})
    (c2 : ∀ π, π ∈ b.exposed ∨ π ∈ b.exposedTail → p.party (w.attempt π) (w.point π) = p.party s a)
    (c3 : b.votes = ∅) (v : V) (tail : Bool) : Safe b (runOf' w proc M s) v tail := by
  have key : ∀ X : Finset Pr, (∀ π ∈ X, π ∈ b.exposed ∨ π ∈ b.exposedTail) →
      w.exposedIn X (runOf' w proc M s) ⊆ {a} := fun X hX j hj => by
    obtain ⟨j1, j2⟩ := mem_filter.1 (exposedIn_sub h X hj)
    have := c2 _ (hX _ j2)
    rw [(h.proc j j1).1, (h.proc j j1).2] at this
    exact mem_singleton.2 (hi (h.sub j1) (h.sub ha) this)
  refine ⟨(card_le_card (key _ fun π hπ => by cases tail; exacts [.inl hπ, .inr hπ])).trans h1,
    (card_le_card (t := {a}) fun j hj => ?_).trans_lt (h1.trans_lt (hw.lt s))⟩
  obtain ⟨j1, j2 | j2 | j2⟩ := mem_filter.1 hj
  · exact mem_singleton.2 (hi j1 (h.sub ha) (by simpa [c1] using j2))
  · exact key _ (fun _ => .inl) j2
  · simp [c3] at j2

/-- The party a is corrupted at the start and complains of the honest dealer b. On every draw b answers, a table
becomes final with the flag true, and a test of the seed is answered. -/
theorem complaint_answered (hw : w.Ok N B ε η) (hf : AllFind w) {a b : F} (h : Team w proc (insert a L) s)
    (hL : p.T s ≤ #L) (ha : a ∉ L) (hb : b ∈ L) (h1 : 1 ≤ p.f s) (hi : Set.InjOn (p.party s) (p.committee s)) (u : U) :
    play (Y := Y) Safe real (.ask (.corrupt (p.party s a)) fun _ => noisy w proc L (insert a L) s a b (install b
        (.ask (.testSeed (runOf' w proc (insert a L) s) u) fun y => .ret y.isSome)))
      (fun c _ σ => c = true ∧ proc a ∈ σ.book.exposed ∧ (∃ t, (t, true) ∈ σ.fixed) ∧
        ∃ x y, (proc b, x, .answer y) ∈ σ.log ∧ (y a).isSome) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun z => ?_).trans share_true
  have aM := mem_insert_self a L
  let σ₀ : w.State := { book := Book.move {} (.corrupt (p.party s a)) }
  have ex : proc a ∈ σ₀.book.exposed := by simp [σ₀, Book.move, (h.proc a aM).1, (h.proc a aM).2]
  have hc : Crew w proc L (insert a L) s σ₀.book := ⟨h.proc, h.sub, subset_insert _ _, hL, fun j hj =>
    ⟨fun e => ha (hi (h.sub (mem_insert_of_mem hj)) (h.sub aM) (by simpa [σ₀, Book.move] using e) ▸ hj),
      by simp [σ₀, Book.move]⟩, fun j hj hj' => by
    obtain rfl := (mem_insert.1 hj).resolve_right hj'
    exact ⟨by simp [σ₀, Book.move], ex⟩⟩
  obtain ⟨σ, t, e, ⟨y, y1, y2⟩, hr⟩ := noisy_runs (α := Bool) (hosts_game (z := z) Safe real) hw hf hc
    (fun _ _ => rfl) rfl aM ha hb h1
  obtain ⟨Fl, hD⟩ := e.record
  refine ⟨(_, _), Runs.ask (hr _ _ (install_from (fun _ _ => rfl) hc e ((card_le_card (t := {a}) fun j hj =>
    mem_singleton.2 (hi (mem_filter.1 hj).1 (h.sub aM) (by simpa [σ₀, Book.move] using (mem_filter.1 hj).2))).trans h1)
    hb (Runs.ask (Runs.ret ..)))), iff_true_intro ?_⟩
  have hs := safe_one hw h hi aM h1
    (b := { σ₀.book with seedTests := {(runOf' w proc (insert a L) s, u)} }) (by simp [σ₀, Book.move])
    (fun π hπ => by simpa [σ₀, Book.move] using hπ) rfl (p.row u) false
  simp only [game, step, reply, hD, e.since.book, test_step (b := σ₀.book) rfl rfl, if_pos hs]
  exact ⟨by simp, ex, ⟨t, by simp⟩, _, y, y1, y2⟩

variable {proc' : F → Pr}
theorem joins_ne (h : Team w proc L s) (hn : ∀ i ∈ L, ∀ j ∈ L, proc' i ≠ proc j) (h0 : 0 < p.T s) :
    joinsOf w proc' L ≠ joinsOf w proc L := fun e => by
  obtain ⟨j, hj⟩ := card_pos.1 (h0.trans_le h.many)
  have := congrFun e j
  simp only [joinsOf, if_pos hj, Option.some.injEq] at this
  exact hn j hj j hj (Sum.inl.inj (Prod.ext_iff.1 this).2)
/-- After a run that ended in σ, new processes of the same parties run the session again, beside any votes. -/
theorem again (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc L s) (h' : Team w proc' L s)
    (hn : ∀ i ∈ L, ∀ j ∈ L, proc' i ≠ proc j) (e : Ended proc z {} L L s σ t) (b : w.Book) (h1 : b.corrupt = ∅)
    (h2 : b.wiped = ∅) (fx) : ∃ σ' t', Ended proc' z { σ with book := b, fixed := fx } L L s σ' t' ∧
      (∀ π, (σ.mem π).joins = joinsOf w proc' L → (σ.mem π).held = fun _ => none) ∧
      ∀ (k : Held w → w.Adversary Y α) o,
        Runs (game rule real z) (k (each L fun _ => (.sid s, .show t', fun _ => none, fun _ => none))) σ' o →
        Runs (game rule real z) (quiet w proc' L L s k) { σ with book := b, fixed := fx } o := by
  have ne := joins_ne h hn ((Nat.zero_le _).trans_lt (hw.lt s))
  obtain ⟨σ', t', e', hr⟩ := quiet_runs (α := α) (σ₀ := { σ with book := b, fixed := fx })
    (hosts_game (z := z) rule real) hw hf (crew_of h' h1 (by simp [h2]))
    (fun j hj => e.since.rest _ fun i hi => hn j hj i hi) (e.since.only _ ne)
  refine ⟨σ', t', e', fun π hπ => ?_, hr⟩
  by_cases c : ∀ j ∈ L, π ≠ proc j
  · rw [e.since.rest π c]
  · simp only [not_forall, not_not] at c
    obtain ⟨j, hj, rfl⟩ := c
    exact absurd (hπ.symm.trans (congrArg Prod.snd (e.has j hj).1.run)) ne
/-- All parties run the session, restart with new processes and run it again. On every draw both tables become final
with the flag true, and they belong to two runs of one attempt. -/
theorem restart_ends (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc L s) (h' : Team w proc' L s)
    (hn : ∀ i ∈ L, ∀ j ∈ L, proc' i ≠ proc j) {j : F} (hj : j ∈ L) :
    play (Y := Y) rule real (quiet w proc L L s (install j (quiet w proc' L L s (install j (.ret ())))))
      (fun _ _ σ => ∃ t t', (t, true) ∈ σ.fixed ∧ (t', true) ∈ σ.fixed ∧ t.s = t'.s ∧
        t.run = runOf' w proc L s ∧ t'.run = runOf' w proc' L s ∧ t.run ≠ t'.run) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun z => ?_).trans share_true
  have hc := crew_of (b := {}) h rfl (by simp)
  obtain ⟨σ, t, e, r1⟩ := quiet_runs (α := Unit) (σ₀ := {}) (hosts_game (z := z) rule real) hw hf hc
    (fun _ _ => rfl) rfl
  obtain ⟨σ', t', e', -, r2⟩ := again (α := Unit) (rule := rule) (real := real) hw hf h h' hn e σ.book
    (by rw [e.since.book]) (by rw [e.since.book]) [(t, true)]
  refine ⟨(_, _), r1 _ _ (install_from (fun _ _ => rfl) hc e (by simp) hj (r2 _ _ (install_from (fun _ _ => rfl)
    (crew_of h' (by simp [e.since.book]) (by simp [e.since.book])) e' (by simp [e.since.book]) hj (Runs.ret ..)))),
    iff_true_intro ⟨t, t', by simp, by simp, e.att.trans e'.att.symm, e.run, e'.run, fun c => ?_⟩⟩
  rw [e.run, e'.run] at c
  exact joins_ne h hn ((Nat.zero_le _).trans_lt (hw.lt s)) (congrArg Prod.snd c).symm

/-- After the session the process of a erases all but its tails, and a is corrupted. On every draw the adversary gets
the kept tails and not the memory, and a test of a tail is answered. -/
theorem tails_kept (hw : w.Ok N B ε η) (hf : AllFind w) (h : Team w proc L s) {a : F} (ha : a ∈ L) (h1 : 1 ≤ p.f s)
    (hi : Set.InjOn (p.party s) (p.committee s)) (v : V) :
    play (Y := Y) Safe real (quiet w proc L L s fun _ => .ask (.erase (proc a) false) fun _ =>
        .ask (.corrupt (p.party s a)) fun _ => .ask (.carry (proc a)) fun c => .ask (.memory (proc a)) fun m =>
        .ask (.testTail (runOf' w proc L s) v) fun y => .ret (c.isSome && m.isNone && y.isSome))
      (fun c _ _ => c = true) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun z => ?_).trans share_true
  obtain ⟨σ, t, e, r1⟩ := quiet_runs (α := Bool) (σ₀ := {}) (hosts_game (z := z) Safe real) hw hf
    (crew_of (b := {}) h rfl (by simp)) (fun _ _ => rfl) rfl
  obtain ⟨Fl, hD⟩ := e.record
  refine ⟨(_, _), r1 _ _ (Runs.ask (Runs.ask (Runs.ask (Runs.ask (Runs.ask (Runs.ret ..)))))), iff_true_intro ?_⟩
  let b : w.Book := (Book.move {} (.erase (proc a) false)).move (.corrupt (p.party s a))
  have s1 : (Book.step Safe ({} : w.Book) (.erase (proc a) false)).step Safe (.corrupt (p.party s a)) = b := by
    rw [step_free (x := .erase (proc a) false) rfl rfl]; exact step_free rfl rfl
  have s3 : b.step Safe (.carry (proc a)) = b := step_free rfl rfl
  have s4 : b.step Safe (.memory (proc a)) = b := step_free rfl rfl
  have hs := safe_one hw h hi ha h1 (b := b.move (.testTail (runOf' w proc L s) v)) (by simp [b, Book.move])
    (fun π hπ => by simp [b, Book.move] at hπ; tauto) (by simp [b, Book.move]) v true
  have s5 : b.step Safe (.testTail (runOf' w proc L s) v) = b.move (.testTail (runOf' w proc L s) v) :=
    if_pos ⟨by simp [b, Book.move], fun y hy => by
      obtain rfl : y = (runOf' w proc L s, v) := by simpa [b, Book.move] using hy
      exact hs⟩
  simp only [game, step, reply, hD, e.since.book, s1, s3, s4, s5]
  simp [b, Book.move, (h.proc a ha).1, (h.proc a ha).2, carry, (e.has a ha).2, (e.has a ha).1.whole]
end Seed.Witness.Session
