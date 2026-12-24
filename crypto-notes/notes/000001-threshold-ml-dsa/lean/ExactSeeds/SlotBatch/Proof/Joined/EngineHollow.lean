import ExactSeeds.SlotBatch.Proof.Joined.EngineGone
/-! # States that agree up to values and points -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Backs
open Classical Finset Function Setup
open Common hiding law
open SlotRuns (Engine)
open SeedEngine.Setting (put)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {s s' : J.E.Func}
def holRecord (B : J.E.Record) : J.E.Record := if B.spoiled then B else { B with car := 0 }
def holStand : J.E.Stand → J.E.Stand | .passed out => .passed (hollowOut out) | y => y
def holMade (f : (k : J.E.S) → J.E.Out k → Option (Option J.E.Address × (J.E.kind k).P)) :
    (k : J.E.S) → J.E.Out k → Option (Option J.E.Address × (J.E.kind k).P) := fun k x => (f k x).map fun y => (y.1, 0)
theorem hollow_eq (s : J.E.Func) : hollow s = { s with
    records := fun rid => (s.records rid).map holRecord, made := fun g => (s.made g).map holMade
    stand := fun i n => holStand (s.stand i n) } := by
  unfold hollow; congr 1
theorem hollow_records (e : hollow s' = hollow s) (rid) : (s'.records rid).map holRecord = (s.records rid).map holRecord := by
  rw [hollow_eq, hollow_eq] at e; exact congrArg (·.records rid) e
theorem hollow_stand (e : hollow s' = hollow s) (i n) : holStand (s'.stand i n) = holStand (s.stand i n) := by
  rw [hollow_eq, hollow_eq] at e; exact congrArg (·.stand i n) e
theorem hollow_made (e : hollow s' = hollow s) (g) : s'.made g = none ↔ s.made g = none := by
  rw [hollow_eq, hollow_eq] at e
  have : (s'.made g).map holMade = (s.made g).map holMade := congrArg (·.made g) e
  rw [← Option.map_eq_none_iff (f := holMade), this, Option.map_eq_none_iff]
theorem holRecord_eq {B B' : J.E.Record} (e : holRecord B' = holRecord B) : ∃ car, B' = { B with car := car } ∧ (B.spoiled → car = B.car) := by
  unfold holRecord at e
  have sp : B'.spoiled = B.spoiled := by
    have := congrArg (·.spoiled) e
    split_ifs at this <;> exact this
  by_cases q : B.spoiled
  · rw [if_pos q, if_pos (sp ▸ q)] at e; exact ⟨B.car, e, fun _ => rfl⟩
  · rw [if_neg q, if_neg (sp ▸ q)] at e
    exact ⟨B'.car, congrArg (fun X : J.E.Record => { X with car := B'.car }) e, fun z => (q z).elim⟩
/-- The records of a name on the two sides. -/
theorem hollow_cases (e : hollow s' = hollow s) (rid) : (s.records rid = none ∧ s'.records rid = none) ∨
    ∃ B car, s.records rid = some B ∧ s'.records rid = some { B with car := car } ∧ (B.spoiled → car = B.car) := by
  have := hollow_records e rid
  cases h : s.records rid <;> cases h' : s'.records rid <;> rw [h, h'] at this
  · exact .inl ⟨rfl, rfl⟩
  · cases this
  · cases this
  · obtain ⟨car, rfl, c⟩ := holRecord_eq (Option.some.inj this)
    exact .inr ⟨_, car, rfl, rfl, c⟩
/-- The state of a run on the two sides. -/
theorem stand_cases (e : hollow s' = hollow s) (i n) : (s'.stand i n = s.stand i n ∧ ∀ o, s.stand i n ≠ .passed o) ∨
    ∃ o o', s.stand i n = .passed o ∧ s'.stand i n = .passed o' ∧ hollowOut o' = hollowOut o := by
  have := hollow_stand e i n
  cases h : s.stand i n <;> cases h' : s'.stand i n <;> rw [h, h'] at this <;> simp_all [holStand]
theorem hollow_put (s : J.E.Func) (i n y) :
    hollow { s with stand := put s.stand i n y } = { hollow s with stand := put (hollow s).stand i n (holStand y) } := by
  rw [hollow_eq, hollow_eq]
  congr 1
  funext j m
  by_cases p : j = i
  · subst p
    by_cases q : m = n
    · subst q; simp only [put, update_self]
    · simp only [put, update_self, update_of_ne q]
  · simp only [put, update_of_ne p]
theorem hollow_note (s : J.E.Func) (rid B) : hollow (s.note rid B) = (hollow s).note rid (holRecord B) := by
  rw [hollow_eq, hollow_eq]
  unfold SeedEngine.Setting.Func.note
  congr 1
  funext r
  by_cases p : r = rid
  · subst p; simp only [update_self, Option.map_some]
  · simp only [update_of_ne p]
theorem hollow_make (s : J.E.Func) (g f) :
    hollow { s with made := update s.made g (some f) } = { hollow s with made := update (hollow s).made g (some (holMade f)) } := by
  rw [hollow_eq, hollow_eq]
  congr 1
  funext r
  by_cases p : r = g
  · subst p; simp only [update_self, Option.map_some]
  · simp only [update_of_ne p]
theorem bare_hollow (s : J.E.Func) : Prep.bare (hollow s) = Prep.bare s := by
  rw [hollow_eq]
  unfold Prep.bare
  congr 1
  · funext i n; dsimp only; cases s.stand i n <;> rfl
  · funext rid
    simp only [Option.map_map]
    congr 1
    funext B
    simp only [comp, holRecord]
    split_ifs <;> rfl
  · funext g; simp only [Option.map_map]; rfl
end ExactSeeds.SlotBatch.Joined.Proof.Backs
