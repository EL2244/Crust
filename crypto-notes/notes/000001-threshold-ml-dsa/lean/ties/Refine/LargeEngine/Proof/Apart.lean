import Refine.LargeEngine.Proof.Program.Apart
/-! # Words lie apart in a finished plan -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {c d : Program} {P : Plan} {ρ : Ring} {l : List (Words × ℕ)} [W : Fact Words64]

theorem source_apart (h : mass c.plan < 2 ^ 40) (s) {k} (hk : k < 2 ^ 20) (a : Held c.plan l) : Held (source ρ s k c).2.plan l ∧
    (source ρ s k c).1.val = c.plan.nodes.val.length ∧ (source ρ s k c).2.plan.nodes.val.length = c.plan.nodes.val.length + 1 ∧
    mass (source ρ s k c).2.plan ≤ mass c.plan + 2 ^ 22 ∧ (source ρ s k c).2.plan.tests = c.plan.tests := by
  have := mass_withWords (P := c.plan) (.Source ρ s) k (by omega) (by omega)
  have e : (source ρ s k c).2.plan = withDrawn c.plan (.Source ρ s) ρ k s := rfl
  refine ⟨held_drawn (P := c.plan) (by omega) _ _ _ (by omega) a, len_val (P := c.plan) (by omega), nodes_node (P := withWords c.plan _ k) (by omega) _, ?_, rfl⟩
  rw [e, withDrawn, mass_withNode _ (by omega)]; simp only [word_val (show k < 2 ^ 64 by omega), named]; omega
theorem masks_apart (h : mass c.plan < 2 ^ 39) (f : ℕ → ℕ) (b : List ℕ) (hl : b.length ≤ 20) (hf : ∀ x ∈ b, f x < 2 ^ 20) (a : Held c.plan l) :
    let y := b.mapM (fun x => source ρ .Whole (f x)) c
    Held y.2.plan l ∧ nats y.1 = List.range' c.plan.nodes.val.length b.length ∧ y.2.plan.nodes.val.length = c.plan.nodes.val.length + b.length ∧
      mass y.2.plan ≤ mass c.plan + 2 ^ 22 * b.length ∧ y.2.plan.tests = c.plan.tests := by
  induction b using List.reverseRecOn with
  | nil => exact ⟨a, rfl, rfl, le_rfl, rfl⟩
  | append_singleton b x ih =>
    rw [List.length_append, List.length_singleton] at hl
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih (by omega) fun y hy => hf y (by simp [hy])
    obtain ⟨b1, b2, b3, b4, b5⟩ := source_apart (ρ := ρ) (by omega) .Whole (hf x (by simp)) a1
    simp only [mapM_snoc, List.length_append, List.length_singleton]
    refine ⟨b1, ?_, by omega, by rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]; exact b4.trans (Nat.add_le_add_right a4 _), b5.trans a5⟩
    rw [List.range'_concat, ← a2, nats, List.map_append, List.map_singleton, b2, a3, Nat.one_mul]; rfl

/-- The sources of the check so far differ, and lie between the wires of the caller and the end. -/
def Fresh (n : ℕ) (P : Plan) : Prop := (P.tests.val.flatMap testWires).Nodup ∧ ∀ w ∈ P.tests.val.flatMap testWires, n ≤ w ∧ w < P.nodes.val.length
theorem fresh_test {n k} {Q : Plan} (a : Fresh n P) (hn : n ≤ P.nodes.val.length) (e : Q.tests = P.tests) (ht : P.tests.val.length < 8) (T : Test)
    (hT : testWires T = List.range' P.nodes.val.length k) (hl : Q.nodes.val.length = P.nodes.val.length + k) :
    Fresh n { Q with tests := snoc Q.tests T } := by
  unfold Fresh
  simp only [e, snoc_val T (show P.tests.val.length < _ by omega), List.flatMap_append, List.flatMap_singleton, hT, List.nodup_append,
    List.forall_mem_append, hl]
  refine ⟨⟨a.1, List.nodup_range', fun x hx y hy => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · have := a.2 x hx; have := List.mem_range'_1.1 hy; omega
  · have := a.2 w hw; omega
  · have := List.mem_range'_1.1 hw; omega
theorem tested_apart {m} (k : Closing P d m) (hm : mass P < 2 ^ 34) (hl : m.length < 5) (a : Held d.plan [] ∧ Fresh P.nodes.val.length d.plan) :
    Held (tested ρ d).2.plan [] ∧ Fresh P.nodes.val.length (tested ρ d).2.plan := by
  have h := k.mass; have ht := k.few; have hn := k.grows.nodes.length_le
  by_cases hu : ∃ x ∈ d.plan.nodes.val, x.ring = ρ
  swap
  · rwa [tested_skip hu]
  by_cases w : ρ = .Huge ∨ ρ = .Wide ∧ MasksOnly d.plan
  · have e : (tested ρ d).2 = (addTest ⟨ρ, (source ρ .Whole 32 d).1, none⟩ (source ρ .Whole 32 d).2).2 := by
      simp only [tested, bind_run, plan_run]
      erw [if_neg (not_not.2 hu), if_pos w]; rfl
    obtain ⟨b1, b2, b3, -, b5⟩ := source_apart (ρ := ρ) (k := 32) (by omega) .Whole (by omega) a.1
    rw [e]
    exact ⟨held_test (by rw [b5]; omega) _ b1, fresh_test (k := 1) a.2 hn b5 (by omega) _ (by simp [testWires, b2]) b3⟩
  obtain ⟨-, -, b1, -, -, b2, -⟩ := layouts_holds W.out d.plan ρ k.shaped (by omega)
  obtain ⟨n, en⟩ : ∃ n, n = degreeOf ρ := ⟨_, rfl⟩
  obtain ⟨u, eu⟩ : ∃ w, w = n / coords ρ := ⟨_, rfl⟩
  have n1 : n ≤ 256 ∧ 1 ≤ u ∧ u ≤ 32 := by rw [eu, en]; cases ρ <;> simp [degreeOf, coords]
  obtain ⟨x1, e1⟩ : ∃ x, source ρ .Whole n d = x := ⟨_, rfl⟩
  obtain ⟨h1, i1, l1, m1, t1⟩ := e1 ▸ source_apart (ρ := ρ) (k := n) (by omega) .Whole (by omega) a.1
  obtain ⟨x2, e2⟩ : ∃ x, source ρ .Whole n x1.2 = x := ⟨_, rfl⟩
  obtain ⟨h2, i2, l2, m2, t2⟩ := e2 ▸ source_apart (ρ := ρ) (k := n) (by omega) .Whole (by omega) h1
  obtain ⟨x3, e3⟩ : ∃ x, (layout d.plan.steps.val ρ).blocks.mapM (fun b => source ρ .Whole (u * upTo (2 * b - 2) d.plan.terms.slots.val)) x2.2 = x := ⟨_, rfl⟩
  have q3 := masks_apart (ρ := ρ) (by omega) (fun b => u * upTo (2 * b - 2) d.plan.terms.slots.val) _ b2
    (fun b hb => lt_of_le_of_lt (mask_size n1.2 (b1 b hb) k.shaped.terms.slots.1).2 (by omega)) h2
  simp only [e3] at q3
  obtain ⟨h3, i3, l3, m3, t3⟩ := q3
  obtain ⟨x4, e4⟩ : ∃ x, source ρ .Equal n x3.2 = x := ⟨_, rfl⟩
  obtain ⟨h4, i4, l4, m4, t4⟩ := e4 ▸ source_apart (ρ := ρ) (k := n) (by omega) .Equal (by omega) h3
  obtain ⟨x5, e5⟩ : ∃ x, source ρ .OneWhole u x4.2 = x := ⟨_, rfl⟩
  obtain ⟨h5, i5, l5, m5, t5⟩ := e5 ▸ source_apart (ρ := ρ) (k := u) (by omega) .OneWhole (by omega) h4
  obtain ⟨x6, e6⟩ : ∃ x, takeWords (.Zero ρ true) n x5.2 = x := ⟨_, rfl⟩
  have h6 : Held x6.2.plan [(x6.1, n)] := e6 ▸ held_words (l := []) (by omega) _ (by omega) h5
  have m6 := e6 ▸ takeWords_mass (c := x5.2) (.Zero ρ true) n (by omega) (by omega)
  have t6 : x6.2.plan.nodes = x5.2.plan.nodes ∧ x6.2.plan.tests = x5.2.plan.tests := e6 ▸ ⟨rfl, rfl⟩
  obtain ⟨x7, e7⟩ : ∃ x, source ρ .Whole u x6.2 = x := ⟨_, rfl⟩
  obtain ⟨h7, i7, l7, -, t7⟩ := e7 ▸ source_apart (ρ := ρ) (k := u) (by omega) .Whole (by omega) h6
  have e : (tested ρ d).2 = (addTest ⟨ρ, x7.1, some ⟨vec ((layout d.plan.steps.val ρ).blocks.map word), x1.1, x2.1, vec x3.1, x4.1, x5.1, x6.1⟩⟩ x7.2).2 := by
    simp only [tested, bind_run, plan_run]
    erw [if_neg (not_not.2 hu), if_neg w]
    simp only [bind_run, ← en, ← eu, e1, e2, e3, e4, e5, e6, e7]
  have t : x7.2.plan.tests = d.plan.tests := by rw [t7, t6.2, t5, t4, t3, t2, t1]
  have l3' : x3.1.length ≤ 20 := by have := congrArg List.length i3; simp [nats] at this; omega
  rw [t6.1] at i7 l7
  rw [e]
  refine ⟨held_test (by rw [t]; omega) _ (by simpa only [testWires, testWords, Option.toList_some, List.map_singleton, ← en] using h7),
    fresh_test (k := 2 + (layout d.plan.steps.val ρ).blocks.length + 3) a.2 hn t (by omega) _ ?_ (by omega)⟩
  simp only [testWires, Option.toList_some, List.flatMap_singleton, vec_val (show x3.1.length < _ by omega), nats, List.map_append] at i3 ⊢
  rw [i3, ← List.range'_append_1, ← List.range'_append_1, l2, l1]
  simp only [List.map_cons, List.map_nil, i1, i2, i4, i5, i7, l5, l4, l3, l2, l1, List.range', List.append_assoc, List.cons_append, List.nil_append,
    Nat.add_assoc]
  simp only [← Nat.add_assoc]

theorem four_apart {n} (hb : Built c n) (r : c.refused = false) (l : List Ring) (hl : l <+: [.Bit, .Small, .Wide, .Q]) :
    Closing c.plan (l.forM tested c).2 l ∧ Held (l.forM tested c).2.plan [] ∧ Fresh c.plan.nodes.val.length (l.forM tested c).2.plan := by
  obtain ⟨m1, m2, hs, sh⟩ := built_facts hb
  induction l using List.reverseRecOn with
  | nil =>
    show Closing c.plan c [] ∧ Held c.plan [] ∧ Fresh _ c.plan
    exact ⟨.start (sh r) hs.tests, built_held hb, by simp [Fresh, hs.tests]⟩
  | append_singleton l ρ ih =>
    obtain ⟨k, a⟩ := ih ((List.prefix_append ..).trans hl)
    have len := hl.length_le
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    have nd := (List.nodup_append.1 (hl.sublist.nodup (by simp))).2.2
    have hH : ρ ≠ .Huge := fun e => by simpa [e] using hl.subset (a := ρ) (by simp)
    rw [forM_snoc]
    generalize (l.forM tested c).2 = d at k a ⊢
    exact ⟨(test_eq k (by omega) (by omega) (fun h => nd _ h _ (by simp) rfl) hH).2, tested_apart k (by omega) (by omega) a⟩

omit W in
theorem apart_holds : Apart := fun W c n hb P hP => by
  haveI : Fact Words64 := ⟨W⟩
  obtain ⟨m1, m2, -, -⟩ := built_facts hb
  have st := (((closes W).2 c n hb).2 P hP).2.2.1
  by_cases r : c.refused = false ∧ c.plan.steps.val ≠ []
  swap
  · rw [finish, if_neg r] at hP; cases hP
  rw [finish, if_pos r, Option.mem_def, Option.some.injEq,
    show [Ring.Bit, .Small, .Wide, .Q, .Huge] = [Ring.Bit, .Small, .Wide, .Q] ++ [.Huge] from rfl, forM_snoc] at hP
  obtain ⟨k, a⟩ := four_apart hb r.1 _ List.prefix_rfl
  generalize ([Ring.Bit, .Small, .Wide, .Q].forM tested c).2 = d at k a hP
  obtain ⟨a, b⟩ := tested_apart (ρ := .Huge) k (by omega) (by simp) a
  have z := huge_closing k (by omega) (by simp) (by simp)
  have su := z.supply; have sh := z.shaped; have gr := z.grows.nodes.length_le
  rw [hP] at a b su sh gr
  refine ⟨List.append_nil (taken P) ▸ a.1, st ▸ (built_sources hb).1, b.1, fun w hw => (b.2 w hw).1, fun w => ⟨fun o => ⟨su ▸ o.2.1, fun s hs l => ?_⟩, fun ⟨lt, h⟩ => ?_⟩⟩
  swap
  · have step {i} (r : IsRoot P i) : ∃ s ∈ P.steps.val, IsLift s ∧ s.out.val = i := by
      obtain ⟨x, e⟩ := r
      by_cases c : i < P.nodes.val.length
      · have k := (sh.nodes _ c).2.2.2
        rw [e] at k
        exact ⟨_, stepAt_lt k.1 ▸ List.getElem_mem _, k.2.2, k.2.1⟩
      · rw [nodeAt_ge (not_lt.1 c)] at e; cases e
    refine ⟨lt.trans_le gr, su ▸ lt, fun r => ?_, fun r => ?_⟩ <;> obtain ⟨s, hs, l, e⟩ := step r
    · exact (h s hs l).2 (UScalar.eq_of_val_eq e.symm)
    · obtain ⟨_, rho, _, _, _, _, ek⟩ := id l
      have m : rho.val ∈ liftSource s := by simp [liftSource, ek]
      have := built_roots hb s (st ▸ hs) _ m
      exact (h s hs l).1 (show w.val = rho.val by omega ▸ m)
  have root : IsRoot P s.out.val := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    obtain ⟨_, _, _, _, _, _, e⟩ := l
    have := (sh.steps i hi).2.2.2.2
    rw [stepAt_lt hi, e] at this
    obtain ⟨x, -, ex⟩ := this.2.2.2.2.2.2.2.2.2.2.1.1
    exact ⟨x, ex⟩
  exact ⟨fun hw => o.2.2.2 (built_roots hb s (st ▸ hs) _ hw ▸ root), fun e => o.2.2.1 (e ▸ root)⟩

end Refine.LargeEngine.Build
