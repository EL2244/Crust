import Refine.Frazil.Proof.Chained.Frame
import Refine.Frazil.Statement.Chained
import Refine.SeedEngine.Proof.Name
/-! # A run counts its rounds -/
namespace Refine.Frazil.Chained
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open seed_engine.run (Run)
section
variable [X : seed_engine.Ext] {a x : Run}
abbrev Out (α : Type) := core.result.Result α Abort
theorem Stays.refl (x : Run) : Stays x x := ⟨rfl, rfl, rfl, rfl, rfl, id⟩
omit X in
theorem Stays.same (h : Stays a x) (f : a.firm = none) : Same a x := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, (h.2.2.2.2.2 f).trans f.symm⟩
omit X in
theorem Same.refl (x : Run) : Same x x := ⟨rfl, rfl, rfl, rfl, rfl⟩
omit X in
theorem Same.trans {y : Run} (h : Same a x) (h' : Same x y) : Same a y :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1, h'.2.2.2.2.trans h.2.2.2.2⟩
omit X in
theorem Same.plain (h : Same a x) (f : a.firm = none) : x.firm = none := h.2.2.2.2.trans f
/-- A refusal is handed on. -/
theorem passed_on {α : Type} (r) : If (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) r) fun y => ∃ e, y = .Err e := by
  unfold core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
  split
  · rename_i x; cases x
  · exact If.skip fun _ => If.done ⟨_, rfl⟩
theorem ends_if {α : Type} (y : Out α) {Q : Out α × Run → Prop} (h : ∀ u, y = .Ok u → Q (y, x))
    (h' : ∀ e z, y = .Err e → Stays x z → z.stage = .Stopped → Q (y, z)) : If (Run.ends x y) Q := by
  unfold Run.ends
  cases y with
  | Ok u => exact If.first (If.done (h u rfl))
  | Err e =>
    refine If.first (If.next (P := fun z => Stays x z ∧ z.stage = .Stopped) ?_ fun z t => If.done (h' e z rfl t.1 t.2))
    refine If.intro fun z q => ⟨(stop_stays (.refl x)).out q, If.out (P := fun z => z.stage = .Stopped) ?_ q⟩
    unfold Run.stop
    iterate 8 refine If.skip fun _ => ?_
    exact (stop_firm_shape _).mono fun _ ⟨_, e, _⟩ => by rw [e]
theorem taken_if (f : x.firm = none) (b) : If (Run.taken x b) fun r => Same x r.2 ∧ (r.1 = .Ok () → r.2.done.val = x.done.val + 1) := by
  have h := Stays.refl x
  unfold Run.taken
  refine If.bind fun r e => ?_
  have hr : r.val = x.done.val + 1 := by
    have := @UScalar.add_equiv _ x.done 1#usize
    rw [e] at this; exact this.2.1
  refine If.skip fun _ => ?_
  split
  · exact If.done ⟨.refl x, nofun⟩
  refine If.skip fun _ => If.skip fun _ => ?_
  split
  swap
  · refine If.next (passed_on _) ?_
    rintro _ ⟨_, rfl⟩
    exact If.done ⟨.refl x, nofun⟩
  refine If.skip fun _ => If.next (take_places_stays h ..) ?_
  rintro ⟨_, y, _⟩ hy
  refine If.skip fun _ => ?_
  split
  swap
  · refine If.next (passed_on _) ?_
    rintro _ ⟨_, rfl⟩
    exact If.done ⟨hy.same f, nofun⟩
  refine If.skip fun ⟨g, _⟩ => If.skip fun _ => If.skip fun _ => If.skip fun _ => If.skip fun _ => If.next (P := fun o => o.1 = y.plan.link) ?_ ?_
  · split
    · rename_i e; exact If.done e.symm
    · rename_i l e
      refine If.next (P := fun o => o.1 = l) ?_ ?_
      · repeat' first | exact If.done rfl | refine If.skip fun _ => ?_ | split
      · rintro ⟨_, _⟩ rfl; exact If.done e.symm
  rintro ⟨_, o⟩ rfl
  have s : Stays { x with done := r } { y with plan := { y.plan with link := y.plan.link }, g := g, done := r, link := o } :=
    ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, rfl, hy.2.2.2.2.2⟩
  refine If.next (judged_stays s ..) ?_
  rintro ⟨_, z⟩ hz
  refine If.skip fun _ => ?_
  split
  swap
  · refine If.next (passed_on _) ?_
    rintro _ ⟨_, rfl⟩
    exact If.done ⟨hz.same f, nofun⟩
  refine If.next (fold_stays hz ..) ?_
  rintro ⟨_, u, _⟩ hu
  refine If.next (taken_plan ..) ?_
  rintro ⟨_, _, _, _⟩ rfl
  have : Same x u ∧ u.done.val = x.done.val + 1 := ⟨hu.same f, (congrArg (·.val) hu.2.2.2.2.1).trans hr⟩
  dsimp only [Std.uncurry]
  split <;> exact If.done ⟨this.1, fun _ => this.2⟩
theorem take_if (f : x.firm = none) (k b) : If (Run.take x k b) fun r => Same x r.2 ∧ match r.1 with
    | .Ok _ => r.2.stage = .Ready ∧ (x.stage = .Joined ∧ r.2.done = x.done ∨ x.stage = .Sent ∧ r.2.done.val = x.done.val + 1)
    | .Err _ => r.2.stage = .Stopped := by
  unfold Run.take
  refine If.plain f ?_
  refine If.skip fun _ => If.next (P := fun y => Same x y.1 ∧ (y.2 = .Ok () →
    x.stage = .Joined ∧ y.1.done = x.done ∨ x.stage = .Sent ∧ y.1.done.val = x.done.val + 1)) ?_ ?_
  · have no : If (ok (x, (.Err .Order : Out Unit))) fun y => Same x y.1 ∧ (y.2 = .Ok () →
      x.stage = .Joined ∧ y.1.done = x.done ∨ x.stage = .Sent ∧ y.1.done.val = x.done.val + 1) := If.done ⟨.refl x, nofun⟩
    split
    swap
    · exact no
    split
    · rename_i e
      exact If.next (joined_stays (.refl x) ..) fun ⟨_, _⟩ t => If.done ⟨t.same f, fun _ => .inl ⟨e, t.2.2.2.2.1⟩⟩
    · exact no
    · exact no
    · rename_i e
      exact If.next (taken_if f _) fun ⟨_, _⟩ t => If.done ⟨t.1, fun c => .inr ⟨e, t.2 c⟩⟩
    all_goals exact no
  rintro ⟨y, o⟩ ⟨s, t⟩
  refine ends_if _ ?_ ?_
  · rintro _ rfl; exact ⟨s, rfl, t rfl⟩
  · rintro _ z rfl u v; exact ⟨s.trans (u.same (s.plain f)), v⟩
theorem next_if (h : Stays a x) (k) : If (Run.next x k) fun r => Stays a r.2 ∧
    ((∃ u, r.1 = .Ok u) → r.2.stage = if a.done.val = rounds a then .Verdict else .Sent) := by
  have e (i : Usize) (e : program.Plan.impl.rounds x.plan = ok i) : x.done = i ↔ a.done.val = rounds a := by
    obtain rfl := ok_eq e
    rw [rounds, ← h.1, ← h.2.2.2.2.1]
    exact ⟨fun c => by rw [c]; simp, fun c => UScalar.eq_of_val_eq (by simpa using c)⟩
  unfold Run.next
  refine If.bind fun i hi => ?_
  split
  · rename_i c
    exact If.next (verdict_stays h _) fun ⟨_, _⟩ t => If.done ⟨t, fun _ => (if_pos ((e i hi).1 c)).symm⟩
  · rename_i c
    refine If.next (round_stays h _) fun ⟨_, _⟩ t => If.skip fun _ => ?_
    split
    · exact If.done ⟨t, fun _ => (if_neg fun d => c ((e i hi).2 d)).symm⟩
    · refine If.next (passed_on _) ?_
      rintro _ ⟨_, rfl⟩
      exact If.done ⟨t, nofun⟩
theorem branch_ok {α : Type} {y : Out α} {u} (e : core.result.Result.Insts.CoreOpsTry.branch y = ok (.Continue u)) : y = .Ok u := by
  cases y <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch]
theorem send_if (f : x.firm = none) (k) : If (Run.send x k) fun r => Same x r.2 ∧ r.2.done = x.done ∧ match r.1 with
    | .Ok _ => r.2.stage = if x.done.val = rounds x then .Verdict else .Sent
    | .Err _ => r.2.stage = .Stopped := by
  unfold Run.send
  refine If.plain f ?_
  refine If.next (P := fun y => Stays x y.2 ∧ ((∃ u, y.1 = .Ok u) → y.2.stage = if x.done.val = rounds x then .Verdict else .Sent)) ?_ ?_
  · unfold Run.message
    refine If.next (prepared_stays (.refl x) _) fun ⟨_, y⟩ t => If.skip fun _ => ?_
    split
    · refine If.next (next_if t _) fun ⟨_, z⟩ u => If.bind fun _ e => ?_
      split
      · exact If.skip fun _ => If.skip fun _ => If.skip fun _ => If.done ⟨u.1, fun _ => u.2 ⟨_, branch_ok e⟩⟩
      · refine If.next (passed_on _) ?_
        rintro _ ⟨_, rfl⟩
        exact If.done ⟨u.1, nofun⟩
    · refine If.next (passed_on _) ?_
      rintro _ ⟨_, rfl⟩
      exact If.done ⟨t, nofun⟩
  rintro ⟨o, y⟩ ⟨s, t⟩
  refine ends_if _ ?_ ?_
  · rintro _ rfl; exact ⟨s.same f, s.2.2.2.2.1, t ⟨_, rfl⟩⟩
  · rintro _ z rfl u v
    exact ⟨(s.same f).trans (u.same (s.2.2.2.2.2 f)), u.2.2.2.2.1.trans s.2.2.2.2.1, v⟩
theorem finish_if (f : x.firm = none) (b) : If (Run.finish x b) fun r => Same x r.2 ∧ r.2.done = x.done ∧ match r.1 with
    | .Ok g => x.stage = .Verdict ∧ r.2.stage = .Passed ∧ g = x.g
    | .Err _ => r.2.stage = .Stopped := by
  unfold Run.finish
  refine If.plain f ?_
  refine If.next (P := fun y => ∀ g, y = .Ok g → x.stage = .Verdict ∧ g = x.g) ?_ fun y t => If.skip fun _ => If.skip fun _ => ends_if _ ?_ ?_
  · unfold Run.passes
    refine If.bind fun c e => ?_
    split
    · exact If.done nofun
    have s : x.stage = .Verdict := by
      rename_i n
      by_contra d
      refine n (ok_eq (e.symm.trans ?_))
      revert d
      cases x.stage <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, run.Stage.Insts.CoreCmpPartialEqStage.eq,
        read_discriminant, run.Stage.read_discriminant]
    dsimp only
    split
    · exact If.done nofun
    refine If.skip fun _ => If.skip fun _ => If.skip fun _ => ?_
    split
    · refine If.skip fun _ => ?_
      split
      · exact If.done fun g e => ⟨s, by cases e; rfl⟩
      · exact If.done nofun
    · exact (passed_on _).mono (by rintro _ ⟨_, rfl⟩; nofun)
  · rintro g rfl; exact ⟨.refl x, rfl, (t g rfl).1, rfl, (t g rfl).2⟩
  · rintro _ z rfl u v; exact ⟨u.same f, u.2.2.2.2.1, v⟩
theorem start_if (k s q b G) : If (Run.start k s q b G) fun y => ∀ r out, y = .Ok (r, out) →
    r.plan = G ∧ r.me = k.me ∧ r.stage = .Joined ∧ r.done.val = 0 ∧ r.firm = none ∧ name.Request.name q b = ok r.rid := by
  have empty (i st kept w) : If (Run.empty k i G st kept w) fun r => r.plan = G ∧ r.me = k.me ∧ r.stage = .Joined ∧ r.done.val = 0 ∧ r.firm = none ∧ r.rid = i := by
    unfold Run.empty
    exact If.skip fun _ => If.skip fun _ => If.skip fun _ => If.skip fun _ => If.done ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold Run.start Run.begin
  refine If.skip fun _ => If.skip fun _ => ?_
  split
  all_goals
    refine If.skip fun _ => If.skip fun _ => ?_
    split
    swap
    · exact (passed_on _).mono (by rintro _ ⟨_, rfl⟩ _ _ e; cases e)
    iterate 3 refine If.skip fun _ => ?_
    split
    · exact If.done fun _ _ e => by cases e
    refine If.skip fun _ => ?_
    split
    swap
    · exact If.done fun _ _ e => by cases e
    split
    swap
    · exact If.done fun _ _ e => by cases e
    refine If.bind fun _ named => ?_
    iterate 6 refine If.skip fun _ => ?_
    refine If.skip fun ⟨_, _⟩ => ?_
    iterate 7 refine If.skip fun _ => ?_
    refine If.skip fun ⟨_, _, _⟩ => ?_
    iterate 4 refine If.skip fun _ => ?_
    exact If.next (empty ..) fun _ t => If.done (by rintro _ _ ⟨⟩; exact ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2 ▸ named⟩)
end
theorem counts_holds [X : frazil.Ext] : Counts := fun k b => ⟨fun s q G r out e =>
  let ⟨a1, a2, a3, a4, a6, a5⟩ := (start_if k s q b G).out e r out rfl
  ⟨a1, a2, a3, a4, a6, fun W h h' => (If.of ((Refine.SeedEngine.Proof.requests_holds W).1 q b h h').2).out a5⟩, fun _ f =>
  ⟨fun _ _ e => (take_if f k b).out e, fun _ _ e => (send_if f k).out e, fun _ _ e => (finish_if f b).out e⟩⟩

end Refine.Frazil.Chained
