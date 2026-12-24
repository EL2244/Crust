import Refine.SeedEngine.Proof.After.Equal
/-! # The tests on firm parts and on seals of a later plan -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem prefix_iff {α β : Type} (f : α → β) {a b : List α} (h : a.length ≤ b.length) :
    (∀ j, 0 ≤ j → j < a.length → (b[j]?).map f = (a[j]?).map f) ↔ a.map f <+: b.map f := by
  rw [List.prefix_iff_eq_take]
  refine ⟨fun c => List.ext_getElem? fun j => ?_, fun c j _ hj => ?_⟩
  · by_cases hj : j < a.length
    · rw [List.getElem?_take, if_pos (by simpa using hj), List.getElem?_map, List.getElem?_map, c j (Nat.zero_le _) hj]
    · rw [List.getElem?_eq_none (by simpa using hj), List.getElem?_eq_none (by simp; omega)]
  · have := congrArg (·[j]?) c
    simp only [List.getElem?_take, List.length_map, hj, if_true, List.getElem?_map] at this
    exact this.symm

theorem drop_iff {α : Type} (p : α → Prop) (l : List α) (a : ℕ) :
    (∀ j, a ≤ j → j < l.length → ∀ x ∈ l[j]?, p x) ↔ ∀ x ∈ l.drop a, p x := by
  refine ⟨fun c x hx => ?_, fun c j h1 h2 x hx => c x ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have : a + i < l.length := by simp at hi; omega
    exact c (a + i) (by omega) this _ (by simp [this])
  · refine List.mem_of_getElem? (i := j - a) ?_
    rw [List.getElem?_drop, Nat.add_sub_cancel' h1]; exact hx

theorem ite_spec {α : Type} {c : Prop} {inst : Decidable c} {a b : Result α} {post : α → Prop} (h1 : c → a ⦃ post ⦄) (h2 : ¬ c → b ⦃ post ⦄) :
    (@ite _ c inst a b) ⦃ post ⦄ := by
  split
  exacts [h1 ‹_›, h2 ‹_›]
theorem test_is : Tests firm.Test.Insts.CoreCmpPartialEqTest := fun a b => by
  have last : Tests firm.Last.Insts.CoreCmpPartialEqLast := fun a b => by
    have place (a b : Place) : Place.Insts.CoreCmpPartialEqPlace.eq a b = ok (is (a = b)) := place_is a b
    cases a; cases b
    simp only [firm.Last.Insts.CoreCmpPartialEqLast.eq, wire_eq, place, bind_tc_ok, is_true, ite_is, firm.Last.mk.injEq]
  have wires : Tests (core.option.Option.Insts.CoreCmpPartialEqOption Wire.Insts.CoreCmpPartialEqWire) := option_is wire_is
  cases a; cases b
  simp only [firm.Test.Insts.CoreCmpPartialEqTest.eq, ring_eq, vec_is usize_is, vec_is place_is, vec_is last, vec_is wires, bind_tc_ok, is_true,
    ite_is, firm.Test.mk.injEq]
  exact is_iff (by tauto)
theorem same_tally_eq (a b : firm.Tallied) : firm.same_tally a b = ok (is ({ a with rule := 0#u64 } = { b with rule := 0#u64 })) := by
  simp only [firm.same_tally, vec_is test_is, pair_is usize_is usize_is, bind_tc_ok, decide_is, is_and, firm.Tallied.mk.injEq]
  exact is_iff (by tauto)
theorem tests_from_spec (l : Slice firm.Test) (d : Usize) : firm.weighed_from l d ⦃ b => (b = true ↔ ∀ f ∈ l.val, d.val ≤ f.weighed.val) ⦄ := by
  unfold firm.weighed_from firm.weighed_from_loop
  refine spec_mono (all_loop _ (fun j => ∀ f ∈ l.val[j]?, d.val ≤ f.weighed.val) _ _ _ (by simp) ?_ ?_) fun b hb => by
    rw [hb, ← List.drop_zero (l := l.val), ← drop_iff]; simp
  · intro i it it' x _ hi e
    have hi : i.val < l.val.length := by simpa using hi
    simp only [firm.weighed_from_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    exact ⟨_, rfl, by simp [hi, ha]⟩
  · intro it it' x e; simp [firm.weighed_from_loop.body, e]
theorem extends_tallies_spec (new old : Slice firm.Tallied) (d : Usize) : firm.extends_tallies new old d ⦃ b => (b = true ↔
    (old.val.map (fun c => { c with rule := 0#u64 }) <+: new.val.map fun c => { c with rule := 0#u64 }) ∧
      ∀ c ∈ new.val.drop old.val.length, ∀ t ∈ c.tests.val, d.val ≤ t.weighed.val) ⦄ := by
  unfold firm.extends_tallies
  dsimp only
  split <;> rename_i c
  · have c : new.val.length < old.val.length := by simpa using c
    exact (spec_ok _).2 ⟨nofun, fun e => by have := e.1.length_le; simp at this; omega⟩
  have h : old.val.length ≤ new.val.length := by simpa using c
  unfold firm.extends_tallies_loop0 firm.extends_tallies_loop1
  refine spec_bind (all_loop _ (fun j => (new.val[j]?).map (fun l : firm.Tallied => ({ l with rule := 0#u64 } : firm.Tallied)) =
    (old.val[j]?).map fun l : firm.Tallied => { l with rule := 0#u64 }) _ _ _ (by simp) ?_ ?_) fun g hg =>
    spec_mono (all_loop _ (fun j => ∀ c ∈ new.val[j]?, ∀ t ∈ c.tests.val, d.val ≤ t.weighed.val) _ _ _ (by simpa using h) ?_ ?_) fun b hb => by
      rw [hb, hg, ← drop_iff, ← prefix_iff _ h]; simp
  · intro i it it' x _ hi e
    have hi : i.val < old.val.length := by simpa using hi
    simp only [firm.extends_tallies_loop0.body, e, bind_tc_ok, same_tally_eq]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega), ha, hb]
    simp only [Bool.and_eq_true, is_true, Option.map_some, Option.some.injEq]
  · intro it it' x e; simp [firm.extends_tallies_loop0.body, e]
  · intro i it it' x _ hi e
    have hi : i.val < new.val.length := by simpa using hi
    simp only [firm.extends_tallies_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step with tests_from_spec as ⟨b, hb⟩
    exact ⟨_, rfl, by simp [hi, ha, hb, alloc.vec.Vec.deref]⟩
  · intro it it' x e; simp [firm.extends_tallies_loop1.body, e]
theorem tallies_spec (P : Plan) : firm.Plan.tallies P ⦃ l => l.val = tallies P ⦄ := by
  unfold firm.Plan.tallies tallies
  cases P.firm
  · exact empty_spec _
  · simp
theorem is_bare_eq (P : Plan) (p : Usize) : firm.Plan.is_bare P p = ok (is (IsBare P p.val)) := by
  unfold firm.Plan.is_bare IsBare
  cases P.firm with
  | none => simp [is]
  | some F =>
    dsimp only
    rw [contains_eq _ (fun x y => by simp [Place.Insts.CoreCmpPartialEqPlace.eq]), decide_is, deref_val]
    simp only [nats, List.mem_map, Option.mem_def, Option.some.injEq, exists_eq_left']
    exact is_iff ⟨fun x => ⟨p, x, rfl⟩, fun ⟨q, x, e⟩ => UScalar.eq_of_val_eq e ▸ x⟩
theorem same_bare_spec (new old : Plan) (n : Usize) :
    firm.Plan.same_bare new old n ⦃ b => (b = true ↔ ∀ p < n.val, IsBare new p ↔ IsBare old p) ⦄ := by
  unfold firm.Plan.same_bare firm.Plan.same_bare_loop
  refine spec_mono (all_loop _ (fun p => IsBare new p ↔ IsBare old p) _ _ _ (by simp) ?_ ?_) fun b hb => by simpa using hb
  · intro i it it' x _ hi e
    simp only [firm.Plan.same_bare_loop.body, e, bind_tc_ok, is_bare_eq]
    exact (spec_ok _).2 ⟨_, rfl, by by_cases a : IsBare new i.val <;> by_cases b : IsBare old i.val <;> simp [is, a, b]⟩
  · intro it it' x e; simp [firm.Plan.same_bare_loop.body, e]
theorem extends_firm_spec (new old : Plan) (d : Usize) :
    firm.Plan.extends_firm new old d ⦃ b => (b = true ↔ ExtendsFirm new old d.val) ⦄ := by
  have audit (P : Plan) : firm.Plan.is_audit P = ok (P.firm.elim false (·.audit)) := by
    unfold firm.Plan.is_audit
    cases P.firm with
    | none => rfl
    | some F => dsimp only; cases e : F.audit <;> simp [e]
  unfold firm.Plan.extends_firm
  simp only [firm.Plan.is_firm, audit, bind_tc_ok]
  refine spec_bind (Pₘ := fun g : Bool => g = true ↔ new.firm.map (·.audit) = old.firm.map (·.audit) ∧ bareTallies old <+: bareTallies new ∧
    ∀ c ∈ (tallies new).drop (tallies old).length, ∀ t ∈ c.tests.val, d.val ≤ t.weighed.val) ?_ fun g hg => ?_
  · have k : (decide (core.option.Option.is_some new.firm = core.option.Option.is_some old.firm) &&
        decide (new.firm.elim false (·.audit) = old.firm.elim false (·.audit))) = true ↔ new.firm.map (·.audit) = old.firm.map (·.audit) := by
      cases new.firm <;> cases old.firm <;> simp
      exact decide_eq_true_iff
    refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨nofun, fun e => absurd (k.2 e.1) c⟩
    refine spec_bind (tallies_spec new) fun a ha => spec_bind (tallies_spec old) fun b hb => spec_mono (extends_tallies_spec a b d) fun x hx => ?_
    rw [hx, ha, hb, bareTallies, bareTallies]
    simp [k.1 c]
  refine spec_bind (same_bare_spec new old _) fun b hb => ?_
  have all (f : Prop) (e : f ↔ ∀ a ∈ new.firm, ∀ b ∈ old.firm, a.span = b.span ∧ (a.wide = b.wide ∨ b.wide.val = 0) ∧
      (a.appended = b.appended ∨ b.appended.2.val = 0 ∧ d.val < a.appended.1.val)) : (g = true ∧ b = true) ∧ f ↔ ExtendsFirm new old d.val := by
    rw [hg, hb, e]
    exact ⟨fun c => ⟨c.1.1.1, c.1.1.2, by simpa using c.1.2, c.2⟩, fun c => ⟨⟨⟨c.kind, c.tallies⟩, by simpa using c.bare⟩, c.fixed⟩⟩
  split
  · exact (spec_ok _).2 (by simpa using all True (by simp [*]))
  split
  · exact (spec_ok _).2 (by simpa using all True (by simp [*]))
  rename_i a ea _ c ec
  refine spec_bind (Pₘ := fun x : Bool => x = true ↔ a.span = c.span ∧ (a.wide = c.wide ∨ c.wide.val = 0) ∧
    (a.appended = c.appended ∨ c.appended.2.val = 0 ∧ d.val < a.appended.1.val)) ?_ fun x hx => (spec_ok _).2 ?_
  · simp only [firm.extends_sizes, pair_is usize_is usize_is, bind_tc_ok]
    generalize a.appended = u, c.appended = v
    obtain ⟨u1, u2⟩ := u
    obtain ⟨v1, v2⟩ := v
    refine (spec_ok _).2 ?_
    simp [and_assoc, UScalar.eq_equiv (x := c.wide) (y := 0#usize), UScalar.eq_equiv (x := v2) (y := 0#usize)]
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact all _ (by simp [ea, ec, hx])
theorem extends_seals_spec (new old : Plan) : sealed.Plan.extends_seals new old ⦃ b => (b = true ↔ ExtendsSeals new old) ⦄ := by
  unfold sealed.Plan.extends_seals ExtendsSeals
  cases new.seals <;> cases old.seals <;> try simp
  rename_i a c
  refine spec_bind (Pₘ := fun g : Bool => g = true ↔ a.guards = c.guards ∧ a.lean = c.lean) (by split <;> simp [*]) fun g hg => ?_
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ c.forced.val <+: a.forced.val) ?_ fun b hb => ?_
  · unfold core.slice.Slice.starts_with
    rw [core.cmp.listEq_lawful _ (fun x y => by simp [core.cmp.impls.PartialEqUsize.eq]), deref_val, deref_val, List.prefix_iff_eq_take]
    split
    · simp
    · exact (spec_ok _).2 ⟨nofun, fun e => by have := congrArg List.length e; simp at this; omega⟩
  unfold sealed.Plan.extends_seals_loop
  refine span_loop stepsSize _ (fun k (x : Bool) => x = true ↔ (g && b) = true ∧
    ∀ j, c.forced.val.length ≤ j → j < k → ∀ p ∈ a.forced.val[j]?, old.steps.val.length ≤ p.val) _ _ _ _ (by simp; omega) ?_ ?_
  · intro i it it' x h1 hi e I
    have hi : i.val < a.forced.val.length := by simpa using hi
    have h1 : c.forced.val.length ≤ i.val := by simpa using h1
    simp only [sealed.Plan.extends_seals_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    refine .inl ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true (a := x), I, Nat.lt_succ_iff_lt_or_eq, and_assoc]
    refine and_congr_right fun _ => ⟨fun z j a b => b.elim (z.1 j a) fun q => by simpa [q, hi, hp] using z.2, fun z =>
      ⟨fun j a b => z j a (.inl b), by simpa [hi, hp] using z i h1 (.inr rfl)⟩⟩
  · intro it it' x e I
    simp only [sealed.Plan.extends_seals_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [I, Bool.and_eq_true, hg, hb, and_assoc, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun z => ?_
    have := drop_iff (fun p : Usize => old.steps.val.length ≤ p.val) a.forced.val c.forced.val.length
    simpa [max_eq_right z.length_le] using this

end Refine.SeedEngine.Batch.Proof.After
