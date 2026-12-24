import Refine.LargeEngine.Proof.Program.Forms
/-! # Gates, places by values and lifts -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {c : Program} [W : Fact Words64]

omit W in
theorem runs_lt {f : Form} {k n : ℕ} (h : starSize f k < n) : ∀ x ∈ f.star, x.period.val < 2 ^ 10 → x.runs.val < n := by
  intro x hx _
  have e : f.star = some x := hx
  simp only [starSize, e, Option.map_some, Option.getD_some] at h
  have := Nat.le_mul_of_pos_left x.runs.val (show 0 < k + 1 by omega)
  omega
omit W in
theorem plan_eta (P : Plan) : (⟨P.terms, P.nodes, P.steps, P.pools, P.last, P.tests, P.groups, P.values⟩ : Plan) = P := rfl
omit W in
theorem le_cost (a b : ℕ) : a ≤ (a + 2) * (b + 1) := by nlinarith

theorem keep_eq (hs : Sane c.plan) (f : Form) (h : mass c.plan + (Call.keep f).cost c.plan < 2 ^ 40) : Program.keep c f = ok (keep f c) := by
  simp only [Call.cost] at h
  have h1 : f.products.val.length ≤ (f.products.val.length + 4) * (formCount c.plan f + 1) := by nlinarith
  have h2 := formCount_le c.plan f; have h3 := formRound_le hs f; have h4 := last_le c.plan; have h5 := steps_le c.plan
  have v1 := word_val (n := formCount c.plan f) (by omega)
  have v2 := word_val (n := formRound c.plan f) (by omega)
  unfold Program.keep
  rw [read_eq (by omega) hs f false (by omega) (runs_lt (k := formCount c.plan f) (by omega))]
  simp only [bind_tc_ok, unc', need_eq, ruled_ruled, ruled_plan]
  refine bind_eq (c.plan.values, if c.plan.values then .Source (formRing c.plan f) .Lanes else .Gate (formRing c.plan f))
    (by split <;> simp_all) ?_
  simp only [keep, bind_run, plan_run, plan_eta]
  generalize hc : (if c.plan.values then Code.Source (formRing c.plan f) .Lanes else .Gate (formRing c.plan f)) = code
  have m1 := mass_withWords (P := c.plan) code (formCount c.plan f) (by omega) (by omega)
  have m2 := mass_withNode (P := withWords c.plan code (formCount c.plan f)) ⟨formRing c.plan f, word (formCount c.plan f), .Lanes,
    .Kept (word c.plan.steps.val.length), word (formRound c.plan f)⟩ (by omega)
  simp only [v1, named] at m2
  rw [words_eq (by exact lt_trans (show mass c.plan < 2 ^ 40 by omega) (by norm_num)) _ _ (by omega), bind_tc_ok]
  simp only [takeWords_run, v1, len_eq, withWords_steps]
  rw [node_eq (by simp; omega), bind_tc_ok]
  simp only [addNode_run, v1, v2]
  rw [step_eq (by simp; omega), bind_tc_ok]
  simp only [rule_run, pure_run, takeWords_run, addNode_run, ruled_plan, v1, v2]
  simp [ruled, rule, Option.isNone_iff_eq_none]
  subst hc; rfl

theorem single_eq' (h : mass c.plan < 2 ^ 50) (hs : Sane c.plan) (f : Form) (t : To) (ht : t = .Load ∨ t = .Level) :
    Program.single c f t = ok (((placed c.plan f t).1.1, word (placed c.plan f t).1.2.1, word (placed c.plan f t).1.2.2),
      ruled c (placed c.plan f t).2) := by
  have e : f.linear = f.linear.toList.head? := by cases f.linear <;> rfl
  have h1 : (firstOf c.plan f.linear.toList).ready.val ≤ c.plan.last.val := ready_le hs.ready _
  have h4 := last_le c.plan
  have v := word_val (n := max (firstOf c.plan f.linear.toList).ready.val (1#usize).val) (by simp; omega)
  unfold Program.single
  rw [e, at_head, ← e]
  simp only [bind_tc_ok, unc', ringEq, toEq, empty_eq, shapeEq, placed, if_pos ht]
  refine bind_eq (ruled c (∃ w ∈ f.linear, Open c.plan w),
    if (firstOf c.plan f.linear.toList).ring = .Q ∨ t = .Level then Shape.OnePlain else .OneLanes) (by split_ifs <;> simp_all) ?_
  refine bind_eq (decide (f.products.val = [] ∧ f.star = none ∧ (firstOf c.plan f.linear.toList).shape =
    if (firstOf c.plan f.linear.toList).ring = .Q ∨ t = .Level then .OnePlain else .OneLanes)) (by
      by_cases a : f.products.val = [] <;> by_cases b : f.star = none <;> simp [a, b, Option.isNone_iff_eq_none]) ?_
  simp only [need_eq, bind_tc_ok, max_eq, ruled_ruled]
  rw [add_eq _ _ (by rw [v]; simp; omega), bind_tc_ok, v, word_of_val]
  simp only [decide_eq_true_eq]; rfl
omit W in
theorem placed_le (hs : Sane c.plan) (f : Form) (t : To) :
    (placed c.plan f t).1.2.1 ≤ mass c.plan + 1 ∧ (placed c.plan f t).1.2.2 ≤ c.plan.last.val + 1 := by
  unfold placed
  split
  · have h1 : (firstOf c.plan f.linear.toList).ready.val ≤ c.plan.last.val := ready_le hs.ready _
    have := hs.last
    exact ⟨count_le .., by dsimp only; omega⟩
  · exact ⟨formCount_le .., formRound_le hs f⟩

theorem keepValues_eq (hs : Sane c.plan) (f : Form) (t : To) (h : mass c.plan + (Call.keepValues f t).cost c.plan < 2 ^ 38) :
    Program.keep_values c f t = ok (keepValues f t c) := by
  simp only [Call.cost] at h
  have h1 := le_cost f.products.val.length (placed c.plan f t).1.2.1
  obtain ⟨h2, h3⟩ := placed_le hs f t
  have h4 := last_le c.plan; have h5 := steps_le c.plan
  unfold Program.keep_values
  simp only [toEq, bind_tc_ok]
  refine bind_eq (decide (t = .Load ∨ t = .Level)) (by split <;> simp_all) ?_
  refine bind_eq (ruled c (placed c.plan f t).2, (placed c.plan f t).1.1, word (placed c.plan f t).1.2.1, word (placed c.plan f t).1.2.2) ?_ ?_
  · by_cases ht : t = .Load ∨ t = .Level
    · simp only [ht, decide_true, if_true, single_eq' (show mass c.plan < _ by omega) hs f t ht, bind_tc_ok, unc']
    · simp only [ht, decide_false, Bool.false_eq_true, if_false, same_eq, bind_tc_ok]
      rw [read_eq (by omega) hs f _ (by omega) (runs_lt (k := (placed c.plan f t).1.2.1) (by omega))]
      simp [unc', placed, ht]
  simp only [keepValues, bind_run, plan_run]
  generalize placed c.plan f t = x at *
  obtain ⟨⟨ρ, k, r⟩, good⟩ := x
  dsimp only at *
  have v1 := word_val (n := k) (by omega)
  have v2 := word_val (n := r) (by omega)
  simp only [unc', takes_eq, need_eq, bind_tc_ok, ruled_plan, gives_eq t hs.terms ρ (word k) (by omega), v1, wide_eq, wider_eq, ruled_ruled]
  generalize gives t c.plan.terms.slots.val ρ k = y at *
  have v3 := word_val (n := y.2) (by omega)
  refine bind_eq (heldIn t ρ) (by unfold heldIn; split <;> simp_all; cases wider ρ <;> rfl) ?_
  have m1 := mass_withWords (P := c.plan) (.Source (heldIn t ρ) y.1) y.2 (by omega) (by omega)
  have m2 := mass_withNode (P := withWords c.plan (.Source (heldIn t ρ) y.1) y.2) ⟨heldIn t ρ, word y.2, y.1,
    .Kept (word c.plan.steps.val.length), word r⟩ (by omega)
  simp only [v3, named] at m2
  rw [words_eq (by simp; omega) _ _ (by omega), bind_tc_ok]
  simp only [takeWords_run, v3, len_eq, withWords_steps, ruled_plan]
  rw [node_eq (by simp; omega), bind_tc_ok]
  simp only [v3, v2, rule_run, takeWords_run, ruled_plan, decide_eq_true_eq, bind_run]
  generalize hc : addNode (heldIn t ρ) y.2 y.1 (.Kept (word c.plan.steps.val.length)) r _ = z
  have m3 : mass z.2.plan < 2 ^ 40 := by rw [← hc, addNode_run]; simp only [ruled_plan]; omega
  by_cases w : Widens t
  · have := count_le z.2.plan z.1.val
    have m4 : mass (cast z.1 z.2).2.plan < 2 ^ 50 := by
      simp only [cast, bind_run, plan_run, rule_run, addNode_run, ruled_plan, word_of_val]
      rw [mass_withNode _ (by omega)]; simp only [named]; omega
    simp only [w, if_true, cast_eq (show mass z.2.plan < _ by omega), bind_tc_ok]
    rw [step_eq (by omega), bind_tc_ok, v1, v2]; rfl
  · simp only [w, if_false, bind_tc_ok]
    rw [step_eq (by omega), bind_tc_ok, v1, v2]; rfl

theorem takeWords_mass (code : Code) (k : ℕ) (h : mass c.plan < 2 ^ 60) (hk : k < 2 ^ 60) :
    mass (takeWords code k c).2.plan ≤ mass c.plan + (k + 1) := mass_withWords code k h hk
theorem addNode_mass (ρ k s op r) (h : mass c.plan < 2 ^ 60) (hk : k < 2 ^ 60) :
    mass (addNode ρ k s op r c).2.plan = mass c.plan + (k + named op + 1) := by
  rw [addNode_run, ruled_plan, mass_withNode _ h, word_val (by omega)]
theorem addStep_mass (r kind ρ k f out) (h : mass c.plan < 2 ^ 60) (hk : k < 2 ^ 60) (hr : r ≤ c.plan.last.val + 1) :
    mass (addStep r kind ρ k f out c).2.plan ≤ mass c.plan + ((f.products.val.length + 2) * (k + 1) + starSize f k) + 1 := by
  have := mass_withStep (P := c.plan) r ⟨word r, kind, ρ, word k, f, out⟩ h hr
  have s : starred f k ≤ starSize f k := by
    unfold starred starSize; cases f.star with
    | none => rfl
    | some x => simp only [Option.map_some, Option.getD_some]; nlinarith
  simp only [word_val (show k < 2 ^ 64 by omega)] at this
  rw [addStep_run]; dsimp only; omega
/-- The vector a - b. -/
abbrev less (a b : Wire) : Op := .Sum (vec [(a, 1#u64), (b, core.num.U64.MAX)]) 0#u64
theorem named_less (a b : Wire) : named (less a b) = 2 := by rw [named, vec_val (by simp)]; rfl
theorem loose_eq (ρ : Ring) (m : Usize) : loose ρ m = ok (word (min (bitsOf ρ - m.val) 63)) := by
  have vb : (word (bitsOf ρ)).val = bitsOf ρ := word_val (by cases ρ <;> simp [bitsOf])
  unfold loose
  simp only [bits_eq, Std.lift, bind_tc_ok]
  refine eq_ok ?_
  step as ⟨y, hy⟩
  have s : (core.num.Usize.saturating_sub (word (bitsOf ρ)) m).val = bitsOf ρ - m.val := by
    rw [core.num.Usize.saturating_sub, UScalar.saturating_sub, vb, max_eq_right (Nat.zero_le _)]
    exact word_val (by cases ρ <;> simp [bitsOf] <;> omega)
  exact word_eq (by rw [hy]; simp [s])
theorem weighed_eq (h : mass c.plan < 2 ^ 50) (x : Lifted) (a : U64) (hx : x.loose.val < 64) : Program.weighed c x a = ok (weighed x a c) := by
  have p : 2 ^ x.loose.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hx
  have p0 : 0 < 2 ^ x.loose.val := by positivity
  obtain ⟨i, e1, hi, -⟩ := spec_imp_exists (U64.ShiftLeft_spec 1#u64 x.loose (by simpa using hx))
  have hi : i.val = 2 ^ x.loose.val := by rw [hi]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]; omega
  obtain ⟨j, e2, hj⟩ := spec_imp_exists (U64.sub_spec (x := i) (y := 1#u64) (by simp; omega))
  have hj : j.val = 2 ^ x.loose.val - 1 := by have := hj.1; simp at this; omega
  have e : (a &&& j = 0#u64) ↔ 2 ^ x.loose.val ∣ a.val := by
    rw [UScalar.eq_equiv, UScalar.val_and, hj, Nat.and_two_pow_sub_one_eq_mod, Nat.dvd_iff_mod_eq_zero]; rfl
  unfold Program.weighed
  simp only [e1, e2, Std.lift, bind_tc_ok, need_eq, decide_eq_true_eq, e, unc']
  rw [sum_eq (by simpa using h), bind_tc_ok]; rfl
/-- The words of the zero of a lift, and the call in stages. -/
def zeroWords (P : Plan) (ρ : Ring) (k : ℕ) : Makes (Option Words) := if P.values then pure none else some <$> takeWords (.Zero ρ false) k
omit W in
theorem lift_run (ρ m f k) (c : Program) : ∃ r code d x1 x2 x3 x4 x5 x6 x7 x8, r = (f.map (formRound c.plan)).getD 2 ∧
    code = (if f.isSome ∧ ¬ c.plan.values then Code.Lift ρ else .Source ρ .Lanes) ∧ d = ruled c ((ρ = .Small ∨ ρ = .Wide) ∧ 1 ≤ m.val ∧
      m.val ≤ bitsOf ρ ∧ ∀ g ∈ f, Reads c.plan g False ∧ formRing c.plan g = .Bit ∧ formCount c.plan g = k ∧ g.star = none) ∧
    takeWords code k d = x1 ∧ addNode ρ k .Lanes (.Drawn x1.1) 1 x1.2 = x2 ∧ zeroWords c.plan ρ k x2.2 = x3 ∧
    addNode ρ k .Lanes (.Root (word c.plan.steps.val.length)) r x3.2 = x4 ∧ addNode ρ k .Lanes (.Iota (word c.plan.steps.val.length)) r x4.2 = x5 ∧
    (addStep r (.Lift m x2.1 f.isSome x1.1 x3.1 x5.1) ρ k (f.getD noForm) x4.1 x5.2).2 = x6 ∧
    addNode ρ k .Lanes (less x2.1 x4.1) r x6 = x7 ∧ addNode .Bit k .Lanes (.Parity x7.1) r x7.2 = x8 ∧
    lift ρ m f k c = (⟨x8.1, (x5.1, x7.1), word (min (bitsOf ρ - m.val) 63)⟩, x8.2) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lift_eq (hs : Sane c.plan) (ρ : Ring) (m : Usize) (f : Option Form) (k : Usize)
    (h : mass c.plan + (Call.lift ρ m f k.val).cost c.plan < 2 ^ 38) : Program.lift c ρ m f k = ok (lift ρ m f k.val c) := by
  simp only [Call.cost] at h
  have h1 : (f.getD noForm).products.val.length ≤ ((f.getD noForm).products.val.length + 9) * (k.val + 1) := by nlinarith
  have h2 : 9 * (k.val + 1) ≤ ((f.getD noForm).products.val.length + 9) * (k.val + 1) := Nat.mul_le_mul_right _ (by omega)
  have h3 : (f.map (formRound c.plan)).getD 2 ≤ c.plan.last.val + 1 := by
    cases f with
    | none => have := hs.last; simp; omega
    | some g => exact formRound_le hs g
  have h4 := last_le c.plan; have h5 := steps_le c.plan
  have vb : (word (bitsOf ρ)).val = bitsOf ρ := word_val (by cases ρ <;> simp [bitsOf])
  obtain ⟨r, code, d, x1, x2, x3, x4, x5, x6, x7, x8, hr, hc, hd, e1, e2, e3, e4, e5, e6, e7, e8, e⟩ := lift_run ρ m f k.val c
  rw [e]
  unfold Program.lift
  simp only [ringEq, bits_eq, bind_tc_ok]
  refine bind_eq (decide ((ρ = .Small ∨ ρ = .Wide) ∧ 1 ≤ m.val ∧ m.val ≤ bitsOf ρ)) (by
    simp only [UScalar.le_equiv, ge_iff_le, vb]; split_ifs <;> simp_all) ?_
  simp only [need_eq, bind_tc_ok, ruled_plan, len_eq]
  refine bind_eq (d, f, word r) ?_ ?_
  · rw [hd, hr]
    clear hd hr hc e e6
    cases f with
    | none => simp
    | some g =>
      have := formCount_le c.plan g
      have v := word_val (n := formCount c.plan g) (by omega)
      simp only [Option.getD_some] at h h1 ⊢
      rw [read_eq (c := ruled c _) (by simp; omega) hs g false (by omega) (runs_lt (k := k.val) (by omega))]
      simp only [bind_tc_ok, unc', ringEq, ruled_plan, ruled_ruled]
      refine bind_eq (ruled c (decide ((ρ = .Small ∨ ρ = .Wide) ∧ 1 ≤ m.val ∧ m.val ≤ bitsOf ρ) = true ∧ Reads c.plan g (false = true)), g,
        decide (formRing c.plan g = .Bit ∧ formCount c.plan g = k.val ∧ g.star = none)) (by
          simp only [UScalar.eq_equiv, v]; split_ifs <;> simp_all; cases g.star <;> simp) ?_
      simp [need_eq, ruled_ruled, and_assoc]
  have ed : d.plan = c.plan := by rw [hd]; rfl
  rw [← hr] at h3
  simp only [unc', ed]
  refine bind_eq (d, code) (by
    obtain ⟨P, b⟩ := d; obtain rfl : P = c.plan := ed
    rw [hc]; clear hd hr hc e e6 h h1 h2
    cases f <;> cases hv : c.plan.values <;> simp [hv] <;> rw [← hv]) ?_
  have v := word_val (n := r) (by omega)
  have m1 := takeWords_mass (c := d) code k.val (by rw [ed]; omega) (by omega)
  have t1 : x1.2.plan.values = c.plan.values ∧ x1.2.plan.last = c.plan.last := by rw [← ed, ← e1]; exact ⟨rfl, rfl⟩
  rw [ed, e1] at m1
  have m2 := addNode_mass (c := x1.2) ρ k.val .Lanes (.Drawn x1.1) 1 (by omega) (by omega)
  have t2 : x2.2.plan.values = c.plan.values ∧ x2.2.plan.last = c.plan.last := by rw [← e2]; exact t1
  simp only [e2, named] at m2
  have m3 : mass x3.2.plan ≤ mass x2.2.plan + (k.val + 1) ∧ x3.2.plan.last = c.plan.last := by
    rw [← e3]; unfold zeroWords; split
    · exact ⟨Nat.le_add_right .., t2.2⟩
    · exact ⟨takeWords_mass _ _ (by omega) (by omega), t2.2⟩
  have m4 := addNode_mass (c := x3.2) ρ k.val .Lanes (.Root (word c.plan.steps.val.length)) r (by omega) (by omega)
  have t4 : x4.2.plan.last = c.plan.last := by rw [← e4]; exact m3.2
  simp only [e4, named] at m4
  have m5 := addNode_mass (c := x4.2) ρ k.val .Lanes (.Iota (word c.plan.steps.val.length)) r (by omega) (by omega)
  have t5 : x5.2.plan.last = c.plan.last := by rw [← e5]; exact t4
  simp only [e5, named] at m5
  have m6 := addStep_mass (c := x5.2) r (.Lift m x2.1 f.isSome x1.1 x3.1 x5.1) ρ k.val (f.getD noForm) x4.1 (by omega) (by omega) (by rw [t5]; omega)
  rw [e6] at m6
  have h6 : ((f.getD noForm).products.val.length + 9) * (k.val + 1) = ((f.getD noForm).products.val.length + 2) * (k.val + 1) + 7 * (k.val + 1) := by ring
  have m7 := addNode_mass (c := x6) ρ k.val .Lanes (less x2.1 x4.1) r (by omega) (by omega)
  rw [e7, named_less] at m7
  rw [words_eq (by rw [ed]; omega) _ _ (by omega), bind_tc_ok, e1, node_eq (by omega), bind_tc_ok, show (1#usize).val = 1 from rfl, e2]
  refine bind_eq (x3.2, x3.1) (by
    rw [← e3, t2.1]; unfold zeroWords; split
    · rfl
    · rw [words_eq (by omega) _ _ (by omega), bind_tc_ok]; rfl) ?_
  dsimp only
  rw [node_eq (by omega), bind_tc_ok, v, e4, node_eq (by omega), bind_tc_ok, v, e5]
  refine bind_eq (f.getD noForm) (by
    clear * -; cases f <;> simp [core.option.Option.unwrap_or_default, Form.Insts.CoreDefaultDefault.default, noForm,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default]) ?_
  rw [step_eq (by omega), bind_tc_ok, v]
  refine bind_eq x7 (by
    rw [← e7, show core.option.Option.is_some f = f.isSome from rfl, e6]
    unfold Program.less
    simp only [Std.lift, bind_tc_ok, unc', toVec_eq (BuiltinClone _) fun _ => rfl]
    rw [node_eq (by omega), v]; rfl) ?_
  rw [node_eq (by omega), bind_tc_ok, v, e8, loose_eq, bind_tc_ok]

end Refine.LargeEngine.Build
