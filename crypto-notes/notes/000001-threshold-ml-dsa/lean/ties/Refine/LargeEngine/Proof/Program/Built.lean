import Refine.LargeEngine.Proof.Program.Next
/-! # Programs that calls build -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {c : Program} {P : Plan} [W : Fact Words64]

theorem moves_lift (hs : Sane c.plan) (ρ m f k) (h : mass c.plan + (Call.lift ρ m f k).cost c.plan < 2 ^ 40) :
    Moves c (lift ρ m f k c).2 ((Call.lift ρ m f k).cost c.plan) := by
  simp only [Call.cost] at h ⊢
  have h2 : ((f.getD noForm).products.val.length + 9) * (k + 1) = ((f.getD noForm).products.val.length + 2) * (k + 1) + 7 * (k + 1) := by ring
  have h4 := last_le c.plan
  obtain ⟨r, code, d, x1, x2, x3, x4, x5, x6, x7, x8, hr, hc, hd, e1, e2, e3, e4, e5, e6, e7, e8, e⟩ := lift_run ρ m f k c
  have h3 : r ≤ c.plan.last.val + 1 ∧ 2 ≤ r := by
    rw [hr]; clear * - hs
    cases f with
    | none => have := hs.last; simp; omega
    | some g => exact ⟨formRound_le hs g, by simp only [Option.map_some, Option.getD_some, formRound]; omega⟩
  have vk := word_val (show k < 2 ^ 64 by omega); have vr := word_val (show r < 2 ^ 64 by omega)
  have p2 : x2.2.plan = withDrawn c.plan code ρ k .Lanes ∧ x2.1 = word c.plan.nodes.val.length ∧ x1.1 = wordsOf c.plan code := by
    rw [← e2, ← e1, hd]; exact ⟨rfl, rfl, rfl⟩
  have p3 : x3.2.plan = withZero c.plan.values x2.2.plan ρ k ∧ x3.1 = zeroOf c.plan.values x2.2.plan ρ ∧ x3.2.refused = x2.2.refused := by
    rw [← e3]; unfold zeroWords withZero zeroOf; split <;> exact ⟨rfl, rfl, rfl⟩
  have p4 : x4.2.plan = withNode x3.2.plan ⟨ρ, word k, .Lanes, .Root (word c.plan.steps.val.length), word r⟩ ∧ x4.1 = word x3.2.plan.nodes.val.length := by
    rw [← e4]; exact ⟨rfl, rfl⟩
  have p5 : x5.2.plan = withNode x4.2.plan ⟨ρ, word k, .Lanes, .Iota (word c.plan.steps.val.length), word r⟩ ∧ x5.1 = word x4.2.plan.nodes.val.length := by
    rw [← e5]; exact ⟨rfl, rfl⟩
  obtain ⟨st, hst⟩ : ∃ st : Step, st = ⟨word r, .Lift m x2.1 f.isSome x1.1 x3.1 x5.1, ρ, word k, f.getD noForm, x4.1⟩ := ⟨_, rfl⟩
  have p6 : x6.plan = withStep x5.2.plan st r ∧ x6.refused = x5.2.refused := by rw [← e6, hst]; exact ⟨rfl, rfl⟩
  have m0 := mass_withWords (P := c.plan) code k (by omega) (by omega)
  have m2 : mass x2.2.plan ≤ mass c.plan + 2 * (k + 1) := by rw [p2.1, withDrawn, mass_withNode _ (by omega)]; simp only [vk, named]; omega
  have m2' := mass_withWords (P := x2.2.plan) (.Zero ρ false) k (by omega) (by omega)
  have g2 : Grows c.plan x2.2.plan := p2.1 ▸ grows_drawn (by omega) _ _ _ _ (by omega) (by omega)
  have r2 : Ready x2.2.plan (max c.plan.last.val r) := p2.1 ▸ ready_node (P := withWords c.plan code k) (by omega)
    (fun n hn => (hs.ready n hn).trans (Nat.le_max_left ..)) _ (by simp; omega)
  obtain ⟨m3, g3, r3, t3⟩ : mass x3.2.plan ≤ mass x2.2.plan + (k + 1) ∧ Grows x2.2.plan x3.2.plan ∧ Ready x3.2.plan (max c.plan.last.val r) ∧
      x3.2.plan.tests = c.plan.tests ∧ x3.2.plan.groups = c.plan.groups ∧ x3.2.plan.values = c.plan.values ∧ x3.2.plan.last = c.plan.last := by
    rw [p3.1, withZero]; split
    · exact ⟨by omega, .refl _, r2, by rw [p2.1]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨m2', grows_words (by omega) _ _ (by omega), r2, by rw [p2.1]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  have m4 : mass x4.2.plan = mass x3.2.plan + (k + 1) := by rw [p4.1, mass_withNode _ (by omega)]; simp only [vk, named]
  have m5 : mass x5.2.plan = mass x4.2.plan + (k + 1) := by rw [p5.1, mass_withNode _ (by omega)]; simp only [vk, named]
  have l5 : x5.2.plan.last = c.plan.last := by rw [p5.1, p4.1]; exact t3.2.2.2
  have m6 := addStep_mass (c := x5.2) r (.Lift m x2.1 f.isSome x1.1 x3.1 x5.1) ρ k (f.getD noForm) x4.1 (by omega) (by omega) (by rw [l5]; omega)
  rw [e6] at m6
  have l6 : x6.plan.last.val = max c.plan.last.val r := by rw [p6.1, withStep_last _ _ (by omega) (by omega), l5]
  have g6 : Grows x2.2.plan x6.plan := g3.trans ((p4.1 ▸ grows_node (by omega) _ (by simp) : Grows x3.2.plan x4.2.plan).trans
    ((p5.1 ▸ grows_node (by omega) _ (by simp) : Grows x4.2.plan x5.2.plan).trans (p6.1 ▸ grows_step (by omega) _ _ (by omega))))
  have r6 : Ready x6.plan x6.plan.last.val := by
    rw [l6, p6.1, Ready, withStep_nodes, p5.1]
    exact ready_node (by omega) (p4.1 ▸ ready_node (by omega) r3 _ (by rw [vr]; omega)) _ (by rw [vr]; omega)
  have p7 : x7.2.plan = withNode x6.plan ⟨ρ, word k, .Lanes, less x2.1 x4.1, word r⟩ ∧ x7.1 = word x6.plan.nodes.val.length := by
    rw [← e7]; exact ⟨rfl, rfl⟩
  have m7 : mass x7.2.plan = mass x6.plan + (k + 3) := by rw [p7.1, mass_withNode _ (by omega)]; simp only [vk, named_less]
  have l7 : x7.2.plan.last = x6.plan.last := by rw [p7.1]; rfl
  have g7 : Grows x6.plan x7.2.plan := p7.1 ▸ grows_node (by omega) _ (by simp)
  have p8 : x8.2.plan = withNode x7.2.plan ⟨.Bit, word k, .Lanes, .Parity x7.1, word r⟩ := by rw [← e8]; rfl
  have m8 : mass x8.2.plan = mass x7.2.plan + (k + 1) := by rw [p8, mass_withNode _ (by omega)]; simp only [vk, named]
  have g8 : Grows x2.2.plan x8.2.plan := g6.trans (g7.trans (p8 ▸ grows_node (by omega) _ (by simp)))
  have f8 : ¬ IsRoot x8.2.plan c.plan.nodes.val.length := by
    rw [p2.1] at g8; exact not_root (R := withWords c.plan code k) (by omega) g8 (by simp)
  rw [e]
  refine ⟨by dsimp only; omega, g2.trans g8, ?_, ?_, ?_, fun a => ?_, f8⟩
  · simp only [p8, p7.1, p6.1, p5.1, p4.1, withNode_tests, withStep_tests, t3.1]
  · simp only [p8, p7.1, p6.1, p5.1, p4.1, withNode_groups, withStep_groups, withNode_values, withStep_values, t3.2.1, t3.2.2.1, and_self]
  · rw [p8, withNode_last, l7]
    exact ready_node (by omega) (p7.1 ▸ ready_node (by omega) r6 _ (by rw [vr]; omega)) _ (by rw [vr]; omega)
  · rw [← e8, addNode_run, ruled_refused, refused_with, ← e7, addNode_run, ruled_refused, refused_with, p6.2, ← e5, addNode_run, ruled_refused,
      refused_with, ← e4, addNode_run, ruled_refused, refused_with, p3.2.2, ← e2, addNode_run, ruled_refused, refused_with, ← e1, takeWords_run,
      refused_with, hd, ruled_refused] at a
    obtain ⟨⟨⟨⟨⟨⟨b0, b1, b2, b3, b4⟩, k0⟩, -⟩, -⟩, -⟩, -⟩ := a
    refine ⟨b0, fun s => ?_⟩
    obtain ⟨s6, c1, c2, c3, c4, -⟩ := shaped_lifted (st := st) (by omega) s hc (by omega) k0 h3.2 (by omega) b1 ⟨b2, b3⟩ (fun g hg => by
      obtain ⟨q1, q2, q3, q4⟩ := b4 g hg
      have : f = some g := hg
      rw [hr, this, ← q2, ← q3]; exact ⟨q1.2, q4⟩) p2.1 p3.1 p4.1 p5.1 (by rw [hst, p2.2.1, p2.2.2, p3.2.1, p4.2, p5.2])
    rw [← p6.1, ← p2.2.1] at *
    rw [← p4.2] at c2 c4
    have n7 : nodeAt x7.2.plan x7.1.val = _ := (p7.2 ▸ len_val (P := x6.plan) (by omega) ▸ p7.1 ▸ withNode_new (P := x6.plan) _ (by omega) :)
    rw [p8]
    refine shaped_parity (by omega) (p7.1 ▸ shaped_less (by omega) s6 b1 c1 c2 (by omega) (by omega)) b1
      ⟨?_, by rw [n7], by rw [countAt, n7, vk], by rw [n7]⟩ (by rw [n7, vr]) (by rw [l7]; omega)
    rw [p7.2, len_val (by omega), p7.1, nodes_node (by omega)]; omega
theorem moves_weighed (h : mass c.plan < 2 ^ 48) (hr : Ready c.plan c.plan.last.val) (x : Lifted) (a : U64) :
    Moves c (weighed x a c).2 (countAt c.plan x.factors.2 + 2) :=
  have m := moves_sum (c := ruled c (2 ^ x.loose.val ∣ a.val)) h hr [(x.factors.2, a)] 0#u64 (by simp)
  ⟨m.mass, m.grows, m.tests, m.flags, m.ready, fun r => ⟨((ruled_refused ..).1 (m.rules r).1).1, (m.rules r).2⟩, m.first⟩

omit W in
theorem shaped_flags (hs : Shaped P) (g v : Bool) (h : v = P.values ∨ P.steps.val = []) : Shaped { P with groups := g, values := v } :=
  ⟨hs.terms, hs.last, hs.nodes, fun i hi => by
    rcases h with rfl | h
    · exact Grows.stepOk (P := P) (Q := { P with groups := g }) ⟨rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, (Grows.refl P).pools⟩ rfl hi (hs.steps i hi)
    · simp [h] at hi, hs.pools⟩
/-- What each call keeps, but for the flags. -/
theorem call_facts (hs : Sane c.plan) (x : Call) (h : mass c.plan + x.cost c.plan < 2 ^ 40) : mass (x.next c).plan ≤ mass c.plan + x.cost c.plan ∧
    Sane (x.next c).plan ∧ Grows c.plan (x.next c).plan ∧ ((x.next c).refused = false → c.refused = false ∧ (Shaped c.plan → Shaped (x.next c).plan)) ∧
    ¬ IsRoot (x.next c).plan c.plan.nodes.val.length := by
  have of {d m} (a : Moves c d m) : mass d.plan ≤ mass c.plan + m ∧ Sane d.plan ∧ Grows c.plan d.plan ∧
    (d.refused = false → c.refused = false ∧ (Shaped c.plan → Shaped d.plan)) ∧ ¬ IsRoot d.plan c.plan.nodes.val.length :=
    ⟨a.mass, a.sane hs, a.grows, a.rules, a.first⟩
  have h2 := hs.last
  have past : ¬ IsRoot c.plan c.plan.nodes.val.length := fun ⟨_, e⟩ => by rw [nodeAt_ge le_rfl] at e; cases e
  cases x <;> simp only [Call.next]
  case onGroups => exact ⟨le_rfl, ⟨hs.terms, hs.tests, hs.last, hs.ready⟩, ⟨rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, (Grows.refl c.plan).pools⟩,
    fun a => ⟨a, fun s => shaped_flags s true _ (Or.inl rfl)⟩, past⟩
  case byValues =>
    refine ⟨le_rfl, ⟨hs.terms, hs.tests, hs.last, hs.ready⟩, ⟨rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, (Grows.refl c.plan).pools⟩, fun a => ?_, past⟩
    simp only [byValues, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at a
    exact ⟨a.1, fun s => shaped_flags s _ true (Or.inr a.2)⟩
  case keep f => exact of (moves_keep hs f h)
  case keepValues f t => exact of (moves_values hs f t h)
  case lift ρ m f k => exact of (moves_lift hs ρ m f k h)
  all_goals simp only [Call.cost] at h ⊢
  case source ρ s k => exact of (moves_source (by omega) h2 hs.ready ρ s k (by omega))
  case given ρ s k => exact of (moves_node (by omega) hs.ready (by omega) (by simp) (by omega) (by simp [named])
    fun p k0 s => shaped_given (by omega) s (by omega) k0 p.1 p.2)
  case chosen ρ s k r => exact of (moves_node (by omega) hs.ready (by omega) (by simp) (by omega) (by simp [named])
    fun p k0 s => shaped_chosen (by omega) s (by omega) k0 p)
  case sum l a => exact of (moves_sum (by omega) hs.ready l a (by omega))
  case part w a k => exact of (moves_node (by omega) hs.ready (by omega) (by simp) (ready_le hs.ready _) (by simp [named])
    fun p k0 s => shaped_part (by omega) s k0 ⟨p.1.1, p.2⟩)
  case join l => exact of (moves_node (by omega) hs.ready (by omega) (by simp) (readyOf_le hs.ready _) (by rw [named, vec_val (by omega)])
    fun p k0 s => shaped_join (by omega) s (by omega) (by omega) k0 ⟨p.1, fun w hw => (p.2 w hw).2⟩)
  case pick w l => exact of (moves_node (by omega) hs.ready (by omega) (by simp) (ready_le hs.ready _) (by simp [named])
    fun p k0 s => shaped_pick (by omega) s (by omega) k0 ⟨p.1.1, p.2⟩)
  case cast w => exact of (moves_cast (by omega) hs.ready w)
  case weighed x a => exact of (moves_weighed (by omega) hs.ready x a)
theorem built_facts {n : ℕ} (h : Built c n) : mass c.plan ≤ n ∧ n < 2 ^ 34 ∧ Sane c.plan ∧ (c.refused = false → Shaped c.plan) := by
  induction h with
  | new t m ht h2 hm =>
    exact ⟨by simpa [new, mass] using h2, hm, ⟨slots_le ht, by simp [new], by simp [new], by simp [new]⟩,
      fun _ => ⟨ht, by simp [new], by simp [new], by simp [new], by simp [new]⟩⟩
  | call x _ h1 h2 ih =>
    obtain ⟨a, -, b, d⟩ := ih
    obtain ⟨e1, e2, -, e4, -⟩ := call_facts b x (by omega)
    exact ⟨by omega, h2, e2, fun r => (e4 r).2 (d (e4 r).1)⟩
theorem built_valid {n : ℕ} (h : Built c n) : Valid c.plan.terms := by
  induction h with
  | new t m ht _ _ => exact ht
  | call x hb h1 h2 ih =>
    obtain ⟨a, -, b, -⟩ := built_facts hb
    exact (call_facts b x (by omega)).2.2.1.terms ▸ ih
theorem marked_facts {n : ℕ} (h : Marked c n) : mass c.plan ≤ n ∧ Sane c.plan ∧ c.refused = true := by
  induction h with
  | new t m ht hs h2 hm => exact ⟨by simpa [new, mass] using h2, ⟨hs, by simp [new], by simp [new], by simp [new]⟩, by simp [new, ht]⟩
  | call x _ h1 h2 ih =>
    obtain ⟨a, b, d⟩ := ih
    obtain ⟨e1, e2, -, e4, -⟩ := call_facts b x (by omega)
    exact ⟨by omega, e2, by by_contra r; simpa [d] using (e4 (by simpa using r)).1⟩
omit W in
/-- A bound may be raised. -/
theorem Built.mono {n m : ℕ} (h : Built c n) (hm : n ≤ m) (hl : m < 2 ^ 34) : Built c m := by
  cases h with
  | new t _ ht h2 _ => exact .new t m ht (by omega) hl
  | call x hb h1 _ => exact .call x hb (by omega) hl
theorem may_facts {x : Call} (h : May c x) : Sane c.plan ∧ mass c.plan + x.cost c.plan < 2 ^ 34 := by
  obtain ⟨n, hb, hn⟩ := h
  obtain ⟨a, -, b, -⟩ := built_facts hb
  exact ⟨b, by omega⟩

omit W in
theorem keeps : Keeps := fun W c n h => by
  haveI : Fact Words64 := ⟨W⟩
  obtain ⟨a, -, b, d⟩ := built_facts h
  refine ⟨a, built_valid h, b.tests, d, fun x hx => ?_⟩
  obtain ⟨-, s, g, e, f⟩ := call_facts b x (by have := (may_facts hx).2; omega)
  exact ⟨⟨g.terms, g.nodes, g.steps, fun _ => g.opens f (supply_none s.tests ▸ g.nodes.length_le)⟩, fun r => (e r).1⟩
omit W in
theorem calls_under {May : Program → Call → Prop} (may : ∀ [Fact Words64] {c x}, May c x → Sane c.plan ∧ mass c.plan + x.cost c.plan < 2 ^ 34) :
    CallsUnder May := fun W => by
  haveI : Fact Words64 := ⟨W⟩
  refine ⟨fun t ht => ?_, fun c => ⟨rfl, ?_, fun w => of_eq (count_eq c w) rfl, fun ρ s k => ⟨fun h => ?_, fun h => ?_, fun r h => ?_⟩, fun l a h => ?_,
    fun w a k h => ?_, fun l h => ?_, fun w l h => ?_, fun f h => ?_, fun f t h => ?_, fun w h => ?_, fun ρ m f k h => ?_, fun x a hx h => ?_⟩⟩
  · obtain ⟨b, e, hb⟩ := spec_imp_exists (Calls.Terms.valid_spec t ht)
    unfold Program.new new
    rw [e, bind_tc_ok]
    by_cases v : Valid t <;> simp_all
  · unfold Program.by_values
    simp [empty_eq, need_eq, byValues, ruled, rule]
  all_goals obtain ⟨s, h⟩ := may h
  · simp only [Call.cost] at h; exact source_eq (by omega) _ _ _ (by omega)
  · exact given_eq (by omega) ..
  · exact chosen_eq (by omega) ..
  · exact sum_eq (by omega) ..
  · exact part_eq (by omega) ..
  · simp only [Call.cost] at h; exact join_eq (by omega) _ (by omega)
  · exact pick_eq (by omega) ..
  · exact keep_eq s _ (by omega)
  · exact keepValues_eq s _ _ (by omega)
  · exact cast_eq (by omega) _
  · exact lift_eq s _ _ _ _ (by omega)
  · exact weighed_eq (by omega) x a hx
omit W in
theorem calls : Calls := calls_under may_facts
omit W in
theorem refusals : Refusals :=
  ⟨calls_under fun ⟨_, h, l⟩ => ⟨(marked_facts h).2.1, by have := (marked_facts h).1; omega⟩, fun W c n h => by
    haveI : Fact Words64 := ⟨W⟩
    have r := (marked_facts h).2.2
    exact ⟨r, by unfold Program.finish; rw [if_pos r]⟩⟩

end Refine.LargeEngine.Build
