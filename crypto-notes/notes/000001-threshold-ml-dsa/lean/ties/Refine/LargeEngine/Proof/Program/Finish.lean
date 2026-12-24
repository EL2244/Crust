import Refine.LargeEngine.Proof.Program.Tests
/-! # The end of a program -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {c : Program} {P : Plan} {ρ : Ring}

/-- After the test of the ring ρ. -/
structure Tested (ρ : Ring) (c d : Program) : Prop where
  test : ∃ T e, Adds ρ c e (2 ^ 15) ∧ d.plan = { e.plan with tests := snoc e.plan.tests T } ∧ T.ring = ρ ∧ TestOk e.plan T ∧
    ((T.rows.map (·.x0)).getD T.form).val = c.plan.nodes.val.length
theorem addTest_run (T : Test) (c : Program) : addTest T c = ((), { c with plan.tests := snoc c.plan.tests T }) := rfl
theorem Adds.mono {c d : Program} {m n} (a : Adds ρ c d m) (h : m ≤ n) : Adds ρ c d n := ⟨a.shaped, a.grows, a.same, a.mass.trans (by omega), a.new⟩
theorem any_loop_eq (l : alloc.vec.Vec Node) (ρ : Ring) : Program.uses_loop ⟨0#usize, l.len⟩ l ρ false = ok (decide (∃ x ∈ l.val, x.ring = ρ)) := by
  refine eq_ok (index_loop _ (fun i s => s = decide (∃ x ∈ l.val.take i, x.ring = ρ)) _ _ _ _ (by simp) (by simp) ?_ ?_)
  · rintro i it it' _ hi e rfl
    have hi : i.val < l.val.length := by simpa using hi
    simp only [Program.uses_loop.body, step_next e, bind_tc_ok, unc, idx _ _ hi, ringEq, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [take_snoc _ hi, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  · rintro it it' _ e rfl
    simp [Program.uses_loop.body, step_next e, unc]
theorem uses_eq (c : Program) (ρ : Ring) : Program.uses c ρ = ok (decide (∃ x ∈ c.plan.nodes.val, x.ring = ρ)) := any_loop_eq ..
theorem masks_only_eq (hs : Shaped c.plan) : Program.masks_only c = ok (decide (MasksOnly c.plan)) := by
  have l0 : Program.masks_only_loop0 ⟨0#usize, c.plan.steps.len⟩ c.plan.nodes c.plan.steps false true =
      ok (decide (∃ s ∈ c.plan.steps.val, s.ring = .Small ∧ (nodeAt c.plan s.out.val).ring = .Wide), decide (∀ s ∈ c.plan.steps.val, s.ring ≠ .Wide)) := by
    refine eq_ok (index_loop _ (fun i s => s = (decide (∃ s ∈ c.plan.steps.val.take i, s.ring = .Small ∧ (nodeAt c.plan s.out.val).ring = .Wide),
      decide (∀ s ∈ c.plan.steps.val.take i, s.ring ≠ .Wide))) _ _ _ _ (by simp) (by simp) ?_ ?_)
    · rintro i it it' _ hi e rfl
      have hi : i.val < c.plan.steps.val.length := by simpa using hi
      have ho := out_lt hs (List.getElem_mem hi)
      have g (p q : Prop) [Decidable p] [Decidable q] : (if decide p = true then ok (decide q) else ok false : Result Bool) = ok (decide (p ∧ q)) := by
        split <;> simp_all
      simp only [Program.masks_only_loop0.body, step_next e, bind_tc_ok, unc, idx _ _ hi, idx _ _ ho, ringEq, ringNe, g, spec_ok, ← nodeAt_lt ho]
      refine ⟨_, rfl, ?_⟩
      rw [take_snoc _ hi]
      refine Prod.ext (Bool.eq_iff_iff.2 ?_) (Bool.eq_iff_iff.2 ?_)
      · simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.forall_mem_append, List.forall_mem_singleton]
    · rintro it it' _ e rfl
      simp [Program.masks_only_loop0.body, step_next e, unc]
  have l1 (b : Bool) : Program.masks_only_loop1 ⟨0#usize, c.plan.nodes.len⟩ c.plan.nodes b =
      ok (b && decide (∀ n ∈ c.plan.nodes.val, n.ring = .Wide → n.shape = .Whole ∨ n.shape = .Level ∧ ∃ s, n.op = .Kept s)) := by
    refine eq_ok (index_loop _ (fun i s => s = (b && decide (∀ n ∈ c.plan.nodes.val.take i, n.ring = .Wide → n.shape = .Whole ∨
      n.shape = .Level ∧ ∃ s, n.op = .Kept s))) _ _ _ _ (by simp) (by simp) ?_ ?_)
    · rintro i it it' _ hi e rfl
      have hi : i.val < c.plan.nodes.val.length := by simpa using hi
      simp only [Program.masks_only_loop1.body, step_next e, bind_tc_ok, unc, idx _ _ hi, ringNe, shapeEq]
      rw [take_snoc _ hi]
      generalize c.plan.nodes.val[i.val] = n
      refine of_eq (bind_eq (it', decide (n.shape = .Level ∧ ∃ s, n.op = .Kept s)) (by
        split
        · cases n.op <;> simp_all
        · simp_all) (bind_eq (decide (n.ring = .Wide → n.shape = .Whole ∨ n.shape = .Level ∧ ∃ s, n.op = .Kept s))
          (by split_ifs <;> simp_all) rfl)) ⟨_, rfl, ?_⟩
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.forall_mem_append, List.forall_mem_singleton, and_assoc]
    · rintro it it' _ e rfl
      simp [Program.masks_only_loop1.body, step_next e, unc]
  unfold Program.masks_only MasksOnly
  simp only [l0, l1, bind_tc_ok, unc]
  split <;> simp_all

variable [W : Fact Words64]
theorem rows_loop_eq (h : mass c.plan < 2 ^ 39) (hs : Shaped c.plan) (b : alloc.vec.Vec Usize) (whole slots : Usize) (hw : 1 ≤ whole.val ∧ whole.val ≤ 32)
    (h1 : 1 ≤ slots.val) (hρ : ρ ≠ .Huge) (hl : b.val.length ≤ 20) (hb : ∀ x ∈ nats b.val, 2 ≤ x ∧ x ≤ 8) :
    Program.rows_loop ⟨0#usize, b.len⟩ c ρ b whole slots (alloc.vec.Vec.new _) =
      ok (((nats b.val).mapM (fun x => source ρ .Whole (whole.val * upTo (2 * x - 2) slots.val)) c).2,
        vec ((nats b.val).mapM (fun x => source ρ .Whole (whole.val * upTo (2 * x - 2) slots.val)) c).1) := by
  refine eq_ok (index_loop _ (fun i s => s = ((((nats b.val).take i).mapM (fun x => source ρ .Whole (whole.val * upTo (2 * x - 2) slots.val)) c).2,
    vec (((nats b.val).take i).mapM (fun x => source ρ .Whole (whole.val * upTo (2 * x - 2) slots.val)) c).1)) _ _ _ _ (by simp)
    (by rw [show (0#usize).val = 0 from rfl, List.take_zero]; exact Prod.ext rfl (vec_eq (l := []) (by simp))) ?_ ?_)
  · rintro i it it' _ hi e rfl
    have hi : i.val < b.val.length := by simpa using hi
    have hi' : i.val < (nats b.val).length := by simpa [nats] using hi
    have ev : (nats b.val)[i.val] = b.val[i.val].val := by simp [nats]
    have hx := hb _ (List.getElem_mem hi')
    obtain ⟨s1, s2⟩ := mask_size hw hx h1
    obtain ⟨a1, a2⟩ := adds_masks h hs hw h1 hρ ((nats b.val).take i.val) (by simp [nats]; omega) fun x hx => hb x (List.mem_of_mem_take hx)
    have m := a1.mass
    have l := a2.length_eq
    rw [List.length_take] at m l
    rw [ev] at hx s1 s2
    have u : upTo (2 * b.val[i.val].val - 2) slots.val ≤ 448 := (Nat.le_mul_of_pos_left _ hw.1).trans s2
    have v1 := word_val (n := 2 * b.val[i.val].val) (by omega)
    have v2 := word_val (n := 2 * b.val[i.val].val - 2) (by omega)
    have v3 := word_val (n := upTo (2 * b.val[i.val].val - 2) slots.val) (by omega)
    have v4 := word_val (n := whole.val * upTo (2 * b.val[i.val].val - 2) slots.val) (by omega)
    have v5 := vec_val (l := (((nats b.val).take i.val).mapM (fun x => source ρ .Whole (whole.val * upTo (2 * x - 2) slots.val)) c).1) (by omega)
    simp only [Program.rows_loop.body, step_next e, bind_tc_ok, unc', idx _ _ hi]
    rw [mul_eq _ _ (by simp; omega), bind_tc_ok, show (2#usize).val = 2 from rfl, sub_eq _ _ (by rw [v1]; simp; omega), bind_tc_ok, v1,
      show (2#usize).val = 2 from rfl, ceil_eq _ _ h1, bind_tc_ok, v2, mul_eq _ _ (by rw [v3]; omega), bind_tc_ok, v3,
      source_eq (by omega) _ _ _ (by omega), bind_tc_ok, v4, push_eq _ _ (by rw [v5]; omega), bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [take_snoc _ hi', mapM_snoc, snoc, v5, ev]
  · rintro it it' _ e rfl
    simp [Program.rows_loop.body, step_next e, unc, nats, ← List.map_take]

theorem rows_eq (h : mass c.plan < 2 ^ 35) (hs : Shaped c.plan) (ht : c.plan.tests.val.length < 8) (hu : ∃ x ∈ c.plan.nodes.val, x.ring = ρ) (hρ : ρ ≠ .Huge)
    (hm : ¬ (ρ = .Wide ∧ MasksOnly c.plan)) : Program.rows c ρ = ok (tested ρ c).2 ∧ Tested ρ c (tested ρ c).2 := by
  obtain ⟨-, -, b1, -, -, b2, -⟩ := layouts_holds W.out c.plan ρ hs h
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (Calls.blocks_spec c.plan ρ h)
  have eb' : b = vec ((layout c.plan.steps.val ρ).blocks.map word) := vec_eq (by rw [← hb, nats, List.map_map]; simp [Function.comp_def])
  obtain ⟨n, hn⟩ : ∃ n, n = degreeOf ρ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = n / coords ρ := ⟨_, rfl⟩
  have n1 : (1 ≤ n ∧ n ≤ 256) ∧ (1 ≤ w ∧ w ≤ 32) ∧ 1 ≤ coords ρ ∧ coords ρ ≤ 8 := by rw [hw, hn]; cases ρ <;> simp [degreeOf, coords]
  have ad (s : Shape) (P : Plan) (a : s = .Whole ∨ s = .Equal ∨ s = .OneWhole) : Admits P.terms.slots.val ρ s := by
    rcases a with rfl | rfl | rfl <;> simp [Admits, hρ]
  have s1 := hs.terms.slots.1
  obtain ⟨x1, e1⟩ : ∃ x, source ρ .Whole n c = x := ⟨_, rfl⟩
  obtain ⟨a1, q1, -⟩ := adds_source (c := c) (ρ := ρ) (k := n) (by omega) hs (by omega) n1.1.1 (ad .Whole _ (by simp))
  rw [e1] at a1 q1; have m1 := a1.mass
  obtain ⟨x2, e2⟩ : ∃ x, source ρ .Whole n x1.2 = x := ⟨_, rfl⟩
  obtain ⟨a2, q2, -⟩ := adds_source (c := x1.2) (ρ := ρ) (k := n) (by omega) a1.shaped (by omega) n1.1.1 (ad .Whole _ (by simp))
  rw [e2] at a2 q2; have m2 := a2.mass
  obtain ⟨x3, e3⟩ : ∃ x, (layout c.plan.steps.val ρ).blocks.mapM (fun b => source ρ .Whole (w * upTo (2 * b - 2) c.plan.terms.slots.val)) x2.2 = x := ⟨_, rfl⟩
  obtain ⟨a3, q3⟩ := adds_masks (c := x2.2) (by omega) a2.shaped n1.2.1 s1 hρ _ b2 b1
  rw [e3] at a3 q3; have m3 := a3.mass
  obtain ⟨x4, e4⟩ : ∃ x, source ρ .Equal n x3.2 = x := ⟨_, rfl⟩
  obtain ⟨a4, q4, -⟩ := adds_source (c := x3.2) (ρ := ρ) (k := n) (by omega) a3.shaped (by omega) n1.1.1 (ad .Equal _ (by simp))
  rw [e4] at a4 q4; have m4 := a4.mass
  obtain ⟨x5, e5⟩ : ∃ x, source ρ .OneWhole w x4.2 = x := ⟨_, rfl⟩
  obtain ⟨a5, q5, -⟩ := adds_source (c := x4.2) (ρ := ρ) (k := w) (by omega) a4.shaped (by omega) n1.2.1.1 (ad .OneWhole _ (by simp))
  rw [e5] at a5 q5; have m5 := a5.mass
  obtain ⟨x6, e6⟩ : ∃ x, takeWords (.Zero ρ true) n x5.2 = x := ⟨_, rfl⟩
  obtain ⟨a6, q6⟩ := adds_words (c := x5.2) (ρ := ρ) (k := n) (by omega) a5.shaped (by omega) n1.1.1 hρ
  rw [e6] at a6 q6; have m6 := a6.mass
  obtain ⟨x7, e7⟩ : ∃ x, source ρ .Whole w x6.2 = x := ⟨_, rfl⟩
  obtain ⟨a7, q7, -⟩ := adds_source (c := x6.2) (ρ := ρ) (k := w) (by omega) a6.shaped (by omega) n1.2.1.1 (ad .Whole _ (by simp))
  rw [e7] at a7 q7
  have all := a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans a7)))))
  have e : (tested ρ c).2 = (addTest ⟨ρ, x7.1, some ⟨b, x1.1, x2.1, vec x3.1, x4.1, x5.1, x6.1⟩⟩ x7.2).2 := by
    simp only [tested, bind_run, plan_run]
    erw [if_neg (not_not.2 hu), if_neg (show ¬ (ρ = .Huge ∨ ρ = .Wide ∧ MasksOnly c.plan) by tauto)]
    simp only [bind_run, ← hn, ← hw, e1, e2, e3, e4, e5, e6, e7, eb']
  have vn := word_val (n := n) (by omega); have vw := word_val (n := w) (by omega); have vc := word_val (n := coords ρ) (by omega)
  have lb : b.val.length ≤ 20 := by rw [← hb] at b2; simpa [nats] using b2
  constructor
  · unfold Program.rows
    rw [eq_ok (spec_mono (Calls.Ring.degree_spec ρ) fun _ h => word_eq (h.trans hn.symm)), bind_tc_ok, eb, bind_tc_ok,
      eq_ok (spec_mono (Calls.Ring.planes_spec ρ) fun _ h => word_eq h), bind_tc_ok, div_eq _ _ (by rw [vc]; omega), bind_tc_ok, vn, vc, ← hw,
      source_eq (by omega) _ _ _ (by omega), bind_tc_ok, vn, e1]
    simp only [unc']
    rw [source_eq (by omega) _ _ _ (by omega), bind_tc_ok, vn, e2,
      rows_loop_eq (by omega) a2.shaped b _ _ (by rw [vw]; exact n1.2.1) s1 hρ lb (hb ▸ b1), bind_tc_ok, vw, hb, e3]
    dsimp only
    rw [source_eq (by omega) _ _ _ (by omega), bind_tc_ok, vn, e4, source_eq (by omega) _ _ _ (by omega), bind_tc_ok, vw, e5,
      words_eq (by omega) _ _ (by omega), bind_tc_ok, vn, e6, source_eq (by omega) _ _ _ (by omega), bind_tc_ok, vw, e7,
      push_eq _ _ (by rw [all.same.2.2.2.2]; omega), bind_tc_ok, e]
    rfl
  · refine ⟨_, x7.2, all.mono (by omega), by rw [e]; rfl, rfl, ?_, by rw [← e1]; exact len_val (P := c.plan) (by omega)⟩
    have l3 := q3.length_eq
    have g6 := a7.grows; have g5 := a6.grows.trans g6; have g4 := a5.grows.trans g5; have g3 := a4.grows.trans g4; have g2 := a3.grows.trans g3
    refine ⟨by rw [← hn, ← hw]; exact q7, hρ, fun x => hm ⟨x.1, (masks_iff hs all.grows all.same.1).1 x.2⟩, by rw [all.same.1]; exact hb, ?_⟩
    dsimp only
    rw [← hn, ← hw, all.grows.terms, vec_val (by omega), hb]
    exact ⟨(a2.grows.trans g2).sourced q1, g2.sourced q2, q3.imp fun _ _ => g3.sourced, g4.sourced q4, g5.sourced q5, g6.spare q6⟩
theorem masks_eq (h : mass c.plan < 2 ^ 35) (hs : Shaped c.plan) (ht : c.plan.tests.val.length < 8) (hu : ∃ x ∈ c.plan.nodes.val, x.ring = ρ)
    (hm : ρ = .Huge ∨ ρ = .Wide ∧ MasksOnly c.plan) : (∃ x v, Program.source c ρ .Whole SUMS = ok x ∧ x.2.plan.tests.push ⟨ρ, x.1, none⟩ = ok v ∧
      (tested ρ c).2 = { x.2 with plan.tests := v }) ∧ Tested ρ c (tested ρ c).2 := by
  obtain ⟨a, q, k⟩ := adds_source (c := c) (ρ := ρ) (s := .Whole) (k := 32) (by omega) hs (by omega) (by omega) (by unfold Admits; split <;> simp)
  have e : (tested ρ c).2 = (addTest ⟨ρ, (source ρ .Whole 32 c).1, none⟩ (source ρ .Whole 32 c).2).2 := by
    simp only [tested, bind_run, plan_run]
    erw [if_neg (not_not.2 hu), if_pos hm]; rfl
  refine ⟨⟨_, _, by rw [source_eq (by omega) _ _ _ (by simp [SUMS]), Calls.SUMS_val], push_eq _ _ (by rw [a.same.2.2.2.2]; omega), e⟩,
    _, _, a.mono (by omega), by rw [e]; rfl, rfl, ⟨?_, ?_⟩, by exact len_val (P := c.plan) (by omega)⟩
  · rcases hm with rfl | ⟨rfl, -⟩ <;> simpa [degreeOf, coords] using q
  · exact hm.imp id fun x => And.intro x.1 ((masks_iff hs a.grows a.same.1).2 x.2 fun n hn => (k n hn).imp id Or.inr)

end Refine.LargeEngine.Build
