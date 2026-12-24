import ExactSeeds.SlotBatch.Proof.Joined.StartLaw
/-! # A start reads no value, and what it keeps of the world with true values -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Start
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (put)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

/-- A record without the carried values that have not shown. -/
def thin (B : J.E.Record) : J.E.Record := if B.spoiled then B else { B with car := 0 }
theorem thin_car (B : J.E.Record) : ∃ c, thin B = { B with car := c } := by
  unfold thin; split_ifs
  exacts [⟨B.car, rfl⟩, ⟨0, rfl⟩]
theorem thin_priv {B B' : J.E.Record} (e : thin B' = thin B) (j : J.E.H) :
    B'.x = B.x ∧ B'.priv = B.priv ∧
      thin { B' with priv := update B'.priv j (some ()) } = thin { B with priv := update B.priv j (some ()) } := by
  obtain ⟨c, hc⟩ := thin_car B
  obtain ⟨c', hc'⟩ := thin_car B'
  have e' := hc'.symm.trans (e.trans hc)
  have hp : B'.priv = B.priv := (congrArg SeedEngine.Setting.Record.priv e' :)
  refine ⟨(congrArg SeedEngine.Setting.Record.x e' :), hp, ?_⟩
  have key (Z : J.E.Record) : thin { Z with priv := update Z.priv j (some ()) } =
      { thin Z with priv := update Z.priv j (some ()) } := by
    unfold thin; split_ifs <;> rfl
  rw [key, key, e, hp]

section Hollow
variable {s s' : J.E.Func} (e : hollow s' = hollow s)
include e
theorem hollow_record (x : J.E.Name) (y : J.E.Request) (rid : J.E.Dg) : thin (recordAt s' x y rid) = thin (recordAt s x y rid) := by
  have r : (s'.records rid).map thin = (s.records rid).map thin := congrFun (congrArg SeedEngine.Setting.Func.records e) rid
  have st : s'.store = s.store := (congrArg SeedEngine.Setting.Func.store e :)
  unfold recordAt
  cases h1 : s'.records rid <;> cases h2 : s.records rid <;> rw [h1, h2] at r
  · simp only [Option.getD_none, thin, if_false, st]
  · cases r
  · cases r
  · exact Option.some.inj r
theorem hollow_takes (j : J.E.H) (y : J.E.Request) : Takes s' j y ↔ Takes s j y := by
  have h1 : s'.salt = s.salt := (congrArg SeedEngine.Setting.Func.salt e :)
  have h2 : s'.holds = s.holds := (congrArg SeedEngine.Setting.Func.holds e :)
  have h3 : s'.stood = s.stood := (congrArg SeedEngine.Setting.Func.stood e :)
  have h4 (g k o) : ((s'.made g).bind (· k o)).bind (·.1) = ((s.made g).bind (· k o)).bind (·.1) := by
    have key (z : J.E.Func) : ((z.made g).bind (· k o)).bind (·.1) = (((hollow z).made g).bind (· k o)).bind (·.1) := by
      simp only [hollow]
      cases z.made g with
      | none => rfl
      | some f => simp only [Option.map_some, Option.bind_some]; cases f k o <;> rfl
    rw [key s', key s, e]
  simp only [Takes, h1, h2, h3, h4]
theorem hollow_free (j : J.E.H) (x : J.E.Name) (y : J.E.Request) (rid : J.E.Dg) : Free s' j x y rid ↔ Free s j x y rid := by
  obtain ⟨h1, h2, -⟩ := thin_priv (hollow_record e x y rid) j
  simp only [Free, h1, h2]
theorem hollow_entered (j : J.E.H) (x : J.E.Name) (y : J.E.Request) (rid : J.E.Dg) :
    hollow (entered s' j x y rid) = hollow (entered s j x y rid) := by
  have key (z : J.E.Func) : hollow (entered z j x y rid) = { hollow z with
      salt := update (hollow z).salt j none
      records := update (hollow z).records rid
        (some (thin { recordAt z x y rid with priv := update (recordAt z x y rid).priv j (some ()) }))
      stand := put (hollow z).stand j ((hollow z).count j) (.joined rid) } := by
    simp only [hollow, entered]
    congr 1
    · funext i n
      by_cases hi : i = j
      · subst hi
        by_cases hn : n = z.count i
        · subst hn; simp only [put, update_self]
        · simp only [put, update_self, update_of_ne hn]
      · simp only [put, update_of_ne hi]
    · funext r
      by_cases hr : r = rid
      · subst hr; simp only [update_self, Option.map_some]; rfl
      · simp only [update_of_ne hr]
  rw [key, key, e, (thin_priv (hollow_record e x y rid) j).2.2]
end Hollow

section After
variable {d : J.Desk h} {j : J.E.H} {x : J.E.Name} {y : J.E.Request} {rid : J.E.Dg} (f : Free d.state.1 j x y rid)
include f
theorem after_state : (deskAfter d j x y rid).state = (entered d.state.1 j x y rid, d.state.2) := by
  simp only [deskAfter, if_pos f]
/-- Each record stays, and only the one under the name gets a private value. -/
theorem after_old {r : J.E.Dg} {B : J.E.Record} (e : d.state.1.records r = some B) :
    (deskAfter d j x y rid).state.1.records r = some { B with priv := if r = rid then update B.priv j (some ()) else B.priv } := by
  rw [after_state f]
  by_cases hr : r = rid
  · subst hr; simp only [entered, update_self, recordAt, e, Option.getD_some, if_true]
  · simp only [entered, update_of_ne hr, e, if_neg hr]
/-- The new record. -/
def newRecord (s : J.E.Func) (j : J.E.H) (x : J.E.Name) (y : J.E.Request) : J.E.Record :=
  ⟨x, y, carIn s y, s.store.at none, update (fun _ => none) j (some ()), 0, 0, fun _ _ => none, fun _ _ => none,
    fun _ => none, False, none⟩
theorem after_new {r : J.E.Dg} {B' : J.E.Record} (e : (deskAfter d j x y rid).state.1.records r = some B') :
    (∃ B, d.state.1.records r = some B ∧ B' = { B with priv := if r = rid then update B.priv j (some ()) else B.priv }) ∨
      (r = rid ∧ d.state.1.records rid = none ∧ B' = newRecord d.state.1 j x y) := by
  cases hB : d.state.1.records r with
  | some B => exact Or.inl ⟨B, rfl, Option.some.inj (e.symm.trans (after_old f hB))⟩
  | none =>
    rw [after_state f] at e
    by_cases hr : r = rid
    · subst hr
      simp only [entered, update_self, recordAt, hB, Option.getD_none] at e
      exact Or.inr ⟨rfl, hB, (Option.some.inj e).symm⟩
    · simp only [entered, update_of_ne hr, hB] at e; cases e
theorem after_here : ∃ B, (deskAfter d j x y rid).state.1.records rid = some B ∧ B.x = x ∧ B.priv j ≠ none := by
  rw [after_state f]
  exact ⟨{ recordAt d.state.1 x y rid with priv := update (recordAt d.state.1 x y rid).priv j (some ()) },
    by simp only [entered, update_self], f.1, by simp⟩
theorem after_passed {l : J.E.H} {r : J.E.Dg} {o : J.E.Result} (p : PassedOn d l r o) : PassedOn (deskAfter d j x y rid) l r o := by
  obtain ⟨B, held, z, h1, h2, h3, h4⟩ := p
  exact ⟨_, held, z, after_old f h1, h2, h3, h4⟩
theorem after_stand {l : J.E.H} {n : ℕ} (k : ¬ (l = j ∧ n = d.state.1.count j)) :
    (deskAfter d j x y rid).state.1.stand l n = d.state.1.stand l n := by
  rw [after_state f]
  by_cases hl : l = j
  · subst hl; simp only [entered, put, update_self, update_of_ne fun e => k ⟨rfl, e⟩]
  · simp only [entered, put, update_of_ne hl]
theorem after_runs {l : J.E.H} {n : ℕ} {r : J.E.Dg} (k : ¬ (l = j ∧ n = d.state.1.count j)) (p : RunsOn d l n r) :
    RunsOn (deskAfter d j x y rid) l n r := by
  unfold RunsOn at p ⊢
  rw [after_stand f k]
  cases hs : d.state.1.stand l n <;> rw [hs] at p <;> first | exact after_passed f p | exact p
theorem after_joined : (deskAfter d j x y rid).state.1.stand j (d.state.1.count j) = .joined rid := by
  rw [after_state f]; simp only [entered, put, update_self]
theorem after_count : (deskAfter d j x y rid).state.1.count = d.state.1.count := by rw [after_state f]; rfl
theorem after_known : (deskAfter d j x y rid).state.1.known = d.state.1.known := by rw [after_state f]; rfl
end After

/-- If the tests pass and the holder may not join under the name, the name met an old one. -/
theorem clash_of_not_free {w : J.Inner h} {φ : Flags J} (t : Tidy w φ) {j : J.E.H} {x : J.E.Name} {y : J.E.Request}
    (ht : Taken w j x y) {rid : J.E.Dg} (hr : rid ∈ (nameLaw w.desk.table x).support) (f : ¬ Free w.desk.state.1 j x y rid) :
    (marksAfter φ j x w.desk (deskAfter w.desk j x y rid)).clash := by
  cases hB : w.desk.state.1.records rid with
  | none => exact absurd ⟨by simp [recordAt, hB], by simp [recordAt, hB]⟩ f
  | some B =>
    obtain ⟨h1, h2, -⟩ := t.named rid B hB
    cases hT : w.desk.table (.name x) with
    | none => exact Or.inr (Or.inl ⟨.name x, rid, rid, hT, by simp only [deskAfter, update_self], rfl, Or.inl (Or.inl ⟨_, _, h1, Or.inl rfl⟩)⟩)
    | some r =>
      have er : rid = r := by simpa [nameLaw, hT] using hr
      subst er
      have ex : B.x = x := t.names _ _ _ h1 hT
      refine absurd ⟨by simpa [recordAt, hB] using ex, ?_⟩ f
      simp only [recordAt, hB, Option.getD_some]
      by_contra hp
      have hy : B.req = y := Option.some.inj (h2.symm.trans (ex ▸ ht.1))
      exact ((t.salts j).2 rid B hB hp).2.2.2 (hy ▸ ht.2.2.1)
/-- A record for the input of a start that passes the tests lacks this holder, so not all have joined. -/
theorem not_joined {w : J.Inner h} {φ : Flags J} (t : Tidy w φ) {j : J.E.H} {x : J.E.Name} {y : J.E.Request}
    (ht : Taken w j x y) {rid : J.E.Dg} {B : J.E.Record} (hB : w.desk.state.1.records rid = some B) (ex : B.x = x) :
    B.priv j = none ∧ ¬ B.Joined := by
  have hy : B.req = y := Option.some.inj ((t.named rid B hB).2.1.symm.trans (ex ▸ ht.1))
  have hp : B.priv j = none := by
    by_contra hp
    exact ((t.salts j).2 rid B hB hp).2.2.2 (hy ▸ ht.2.2.1)
  refine ⟨hp, fun k => ?_⟩
  have := k j (hy ▸ ht.2.1) ((t.salts j).1 _ ht.2.2.1).2.1
  rw [hp] at this; cases this
end ExactSeeds.SlotBatch.Joined.Proof.Start
