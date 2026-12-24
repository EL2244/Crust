import Seed.Proof.PhaseFamily
import Seed.Witness.PhaseControls
import Seed.Proof.PhaseAlg
/-! # A control: f + 1 exposed parties tell the simulator's values from true ones -/
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Seed.Witness.Phase
open Classical Finset Common Seed.Phase Seed.Phase.Game Seed.Phase.Core Seed.Keys
local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)

theorem chain_calls {w : Toy} {α} (mark : w.Call → Bool) (c : ℕ) (hm : ∀ j x, (mark (.round j x)).toNat = c)
    (n : w.τ.Name) (l : ℕ) (g : w.Board → w.Adversary α) (hg : ∀ P, (g P).Calls mark l) :
    ∀ (ss : List Step) P, (chain n ss P g).Calls mark (c * #(w.act n) * ss.length + l)
  | [], P => by simpa [chain] using hg P
  | s :: ss, P => by
    have := stage_calls mark c hm (give s P) _ _ (chain_calls mark c hm n l g hg ss) (w.act n).toList fun _ => none
    rwa [length_toList, ← add_assoc, add_comm (c * _), ← mul_add_one] at this

abbrev r₀ : (toy ∅ 2).τ.Run := runN (0, ∅)
/-- The point of j at the place 2 of i's dealing, from the stream s and the part in the posts D. -/
def pointIn (D : (toy ∅ 2).Board) (i j : Zp) (s : Option (Point Zp (toy ∅ 2).τ)) : Zp :=
  (s.getD 0 + (((D i).bind (·.2.2.1 j)).bind (·.2 false)).getD 0).1 2
def agrees (t : Option (Fin 3 → Zp)) (v : Zp) : Bool := Decidable.decide (t.map (· 2) = some v)
/-- After the first post of digits, parties 3 and 4 are corrupted, and their points give the second squared value. -/
def readPoints : (toy ∅ 2).Adversary Bool :=
  chain (0, ∅) [.join, .join] (fun _ => none) fun D => chain (0, ∅) [.deal, .state, .spread, .gather] D fun P =>
    .ask (.round 1 (give .decide P 1)) fun _ => .ask .secret fun t => .ask (.corrupt 3) fun _ =>
      .ask (.corrupt 4) fun _ => .ask (.coins r₀ 3 ()) fun a => .ask (.coins r₀ 4 ()) fun b =>
        .ask (.hashStream r₀ false 1 3 false) fun s₁ => .ask (.hashStream r₀ false 1 4 false) fun s₂ =>
          .ask (.hashStream r₀ false 2 3 false) fun s₃ => .ask (.hashStream r₀ false 2 4 false) fun s₄ =>
            .ret (agrees t (4 * pointIn D 1 3 s₁ - 3 * pointIn D 1 4 s₂ +
              (4 * pointIn D 2 3 s₃ - 3 * pointIn D 2 4 s₄) + (a.getD 0).1 2 + (b.getD 0).1 2))

theorem sum_four (g : Zp → Zp) : ∑ i ∈ four, g i = g 1 + g 2 + g 3 + g 4 := by
  obtain ⟨n12, n13, n14, n23, n24, n34⟩ := apart
  rw [show four = {1, 2, 3, 4} from ext fun i => by simp [mem_four]]
  simp [*, add_assoc]
theorem tshare_at (z : (toy ∅ 2).Draws) (i : Zp) : tshare z r₀ i () false 0 = z.values r₀ i () := by
  unfold tshare sharing
  rw [Uq.through_node (show (0 : Zp) ∈ nodes _ ((toy ∅ 2).frameR r₀) false i from mem_insert_self _ _),
    if_pos rfl]
  rfl
theorem value_eq (z : (toy ∅ 2).Draws) : valuesN z (0, ∅) 0 2 = ∑ i ∈ four, z.values r₀ i () 2 := by
  rw [← act_none ∅ 2 0, valuesN, valuesOf, extract]
  refine sum_congr rfl fun i hi => ?_
  rw [sharesN, on_pos _ hi]
  exact (one_mul _).trans (congrFun (tshare_at z i) 2)
theorem point_eq (z : (toy ∅ 2).Draws) {i j : Zp} (hi : i ∈ four) (hj : j ∈ four) (h : j ≠ i)
    (e : Point Zp (toy ∅ 2).τ) :
    pointIn (on (w := toy ∅ 2) (0, ∅) (pDeal z (0, ∅))) i j (some (z.stream r₀ false i j false + e)) =
      tshare z r₀ i () false j 2 + e.1 2 := by
  rw [← act_none ∅ 2 0] at hi hj
  have hc : capsule (toy ∅ 2).plan (raw z) ((toy ∅ 2).frameR r₀) i () j = some (false, false) :=
    congrArg (Option.map _) (on_pos _ hj)
  have := part_true (z := z) (i := i) (toy_live ∅ 2) hj false false (by
    change streamTo _ _ _ _ () _ _ = _; rw [streamTo, hc]; rfl)
  rw [pointIn, on_pos _ hi, Option.bind_some, pDeal]
  dsimp only
  erw [parts, if_pos (by exact mem_erase.2 ⟨h, hj⟩), hc]
  rw [Option.getD_some, add_right_comm]
  exact congrArg (fun y : Point Zp (toy ∅ 2).τ => (y + e).1 2) this
theorem line_eq (z : (toy ∅ 2).Draws) {i : Zp} (hi : i ∈ four) :
    4 * tshare z r₀ i () false 3 2 - 3 * tshare z r₀ i () false 4 2 = z.values r₀ i () 2 := by
  obtain ⟨c, hc⟩ := low_share (z := z) (n := (0, ∅)) (toy_live ∅ 2) (by simp) (act_none ∅ 2 0 ▸ hi) false
  have hc : ∀ x, tshare z r₀ i () false x = ∑ k ∈ range 2, x ^ k • c k := hc
  rw [← tshare_at, hc, hc, hc]
  simp [sum_range_succ]
  ring
/-- The changes at the place 2 of the uniform sharing are g, at all points. -/
def Flat (δ : (toy ∅ 2).Shift) (g : Zp → Zp) : Prop := ∀ i x, δ.poly false i x 2 = g i
theorem clean_flat {σ : (toy ∅ 2).State} {g} (h : Flat σ.shift g) (j : Zp) :
    Flat (clean σ j).shift g ∧ (clean σ j).shift.m = σ.shift.m := by
  unfold clean
  split
  · exact ⟨h, rfl⟩
  · exact ⟨fun i x => by simp [push, h i x, spreadTo, toy], rfl⟩

theorem readPoints_runs (real : Bool) (z : (toy ∅ 2).Draws) :
    ∃ r, Runs (Game.host real z) readPoints (toy ∅ 2).init r ∧
      (r.1 = true ↔ real = true ∨ valuesN z (0, ∅) 0 2 = 0) := by
  have hl := toy_live ∅ 2
  have A := act_none (t := true) ∅ 2 0
  have m1 : 1 ∈ (toy ∅ 2).act (0, ∅) := A ▸ in_four.1
  obtain ⟨n12, n13, n14, n23, n24, n34⟩ := apart
  obtain ⟨σ₀, l0, s0, p0, -, k0, r0⟩ := (leads_join (z := z) (α := Bool) (y := 0) real (ready ∅ 2 rfl (by simp))).step
    (by decide) (fun _ => ⟨rfl, fun _ _ a => congrArg Ctx.name a.name⟩) (fun _ hj _ => goes_deal hl hj)
        (.inr (by decide))
  have L : Leads real z (0, ∅) σ₀ [] (on (w := toy ∅ 2) (0, ∅) (pDeal z (0, ∅))) 0 .deal (pDeal z (0, ∅)) Bool :=
    ⟨σ₀, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, List.Subset.refl _, fun _ _ => rfl, fun _ a => a, id⟩, s0, p0, nofun, fun _ => rfl,
      fun _ _ _ a => a⟩
  obtain ⟨σ₁, l1, s1, p1, -, k1, r1⟩ := (((L.step (by decide)
      (fun _ => ⟨rfl, fun _ _ a => congrArg Ctx.run (a.run le_rfl)⟩)
    (fun _ hj _ => goes_state hl hj) (.inr (by decide))).step (by decide)
    (fun _ => ⟨rfl, fun _ _ a => congrArg Ctx.run (a.run (by decide))⟩) (fun _ hj _ => goes_spread hl hj)
    (.inr (by decide))).step (by decide) (fun _ => ⟨rfl, fun _ _ a => congrArg Ctx.counted (a.counted (by decide))⟩)
    (fun _ hj _ => goes_gather hl (by simp) hj (low_masked hl (by simp)) fun _ _ => rfl) (.inr (by decide))).step
    (by decide) (fun _ => ⟨rfl, fun _ _ a => congrArg Ctx.counted (a.counted (by decide))⟩)
    (fun _ hj _ => goes_go hl (by simp) hj) (.inr (by decide))
  replace l1 := l0.trans l1
  have h := (s1.2 1 m1).2
  obtain ⟨M, ho, hM⟩ := goes_digits hl (by rw [A, card_four]; decide) h
  rw [← filtered_give (σ := σ₁) (fun i u e => by
    obtain ⟨hi, e⟩ := Option.ite_none_right_eq_some.1 e
    cases e
    exact ⟨rfl, .inr (p1 i hi)⟩) σ₁ (List.Subset.refl _) rfl, ← out_eq s1.1 (s1.2 1 m1).1] at ho
  generalize hx : give .decide _ (1 : Zp) = x at ho
  have x0 : σ₁.exposed = ∅ := l1.same.2.2.1
  have fam : family σ₁ M = valuesN z (0, ∅) := by
    have t : Through σ₁ M (valuesN z (0, ∅)) := ⟨low_values hl (by simp), fun j y hy _ => by
      by_cases hj : j ∈ (toy ∅ 2).act (0, ∅)
      · exact Option.some.inj (hy.symm.trans ((s1.2 j hj).2.values (by decide)))
      · rw [l1.mem j hj] at hy; cases hy⟩
    exact t.family_eq (J := (toy ∅ 2).act (0, ∅)) sdiff_subset (by rw [A, card_four]; decide) fun j hj =>
      ⟨by rw [(s1.2 j hj).2.values (by decide)]; rfl,
        ((s1.2 j hj).2.counted (by decide)).trans (hM.counted (by decide)).symm⟩
  obtain ⟨a, g, e1, e2, e3, e4, e5, e6⟩ : ∃ a g, (before z σ₁ real 1 x).secret = some (some a) ∧
      Flat (before z σ₁ real 1 x).shift g ∧ (before z σ₁ real 1 x).wiped = ∅ ∧ (before z σ₁ real 1 x).exposed = ∅ ∧
      (g = 0 ∨ (before z σ₁ real 1 x).shift.m = M) ∧
      (a 2 = valuesN z (0, ∅) 0 2 + ∑ i ∈ four, g i ↔ real = true ∨ valuesN z (0, ∅) 0 2 = 0) := by
    simp only [before, ho]
    rw [if_pos ⟨hM.went.2 le_rfl, (k1 (by decide)).trans (k0 (by decide))⟩, goOn, if_neg (by simp [hM.out, x0])]
    cases real
    · refine ⟨_, fun i => weight four i 0 * - valuesN z (0, ∅) 0 2, rfl, fun i x => ?_, l1.same.2.1, x0, .inr rfl, ?_⟩
      · simp only [Bool.false_eq_true, if_false, move, moveTo, push, hM.act, A, x0, fam]
        simp [spreadTo, vanish, toy, sdiff_empty]
        exact .inl rfl
      · have := weight_sum (U := four) Subset.rfl (l' := 0) (by rw [card_four]; decide) 0
        simp only [pow_zero, one_mul, if_true] at this
        rw [← sum_mul, this, fam, target, if_pos ⟨(1, ()), rfl⟩]
        split_ifs <;> simp
    · exact ⟨_, 0, rfl, fun i x => by simp [s1.1.1], l1.same.2.1, x0, .inl rfl, by simp [fam]⟩
  obtain ⟨f1, f2, f3, f4⟩ : (step z σ₁ real (.round 1 x)).secret = some (some a) ∧
      (step z σ₁ real (.round 1 x)).shift = (before z σ₁ real 1 x).shift ∧ (step z σ₁ real (.round 1 x)).wiped = ∅ ∧
      (step z σ₁ real (.round 1 x)).exposed = ∅ := by
    simp only [step, record]
    split <;> exact ⟨e1, rfl, e3, e4⟩
  rw [← f2] at e2 e5
  generalize hσ : step z σ₁ real (.round 1 x) = σ₂ at f1 f3 f4 e2 e5
  have c3 := corrupt_eq z real (σ := σ₂) (j := 3) (by simp [f3]) (by simp [f4]) (by simp) in_four.2.2.1 (by simp [f4])
  generalize hρ : step z σ₂ real (.corrupt 3) = σ₃ at c3
  have c4 := corrupt_eq z real (σ := σ₃) (j := 4) (by simp [c3, f3]) (by simp [c3, f4, n34.symm]) (by simp)
    in_four.2.2.2.1 (by simp [c3, f4])
  generalize hτ : step z σ₃ real (.corrupt 4) = σ₄ at c4
  have d3 : σ₃.shift = (clean σ₂ 3).shift := by rw [c3]
  have d4 : σ₄.shift = (clean σ₃ 4).shift := by rw [c4]
  have x3 : 3 ∈ σ₄.exposed := by rw [c4, c3]; simp
  have x4 : 4 ∈ σ₄.exposed := by rw [c4]; simp
  obtain ⟨b1, b2⟩ := clean_flat (σ := σ₃) (d3 ▸ (clean_flat e2 3).1) 4
  rw [← d4] at b1 b2
  rw [d3, (clean_flat e2 3).2] at b2
  have tv : ∀ i, (tables z σ₄.shift).values r₀ i () 2 = z.values r₀ i () 2 + g i := fun i => by
    simp only [tables, Pi.add_apply, ite_apply, b1 i 0]
    rcases e5 with rfl | e5
    · simp
    · rw [if_pos ⟨by rw [b2, e5, hM.run (by decide)], trivial⟩]
  have ts : ∀ i ∈ four, ∀ j ∈ four, j ≠ i → pointIn (on (w := toy ∅ 2) (0, ∅) (pDeal z (0, ∅))) i j
      (some ((tables z σ₄.shift).stream r₀ false i j false)) = tshare z r₀ i () false j 2 + g i := fun i hi j hj ne =>
          by
    refine (point_eq z hi hj ne _).trans (congrArg _ ?_)
    split_ifs with c
    · exact b1 i j
    · rcases e5 with rfl | e5
      · rfl
      · refine absurd ⟨by rw [b2, e5, hM.run (by decide)], by rw [b2, e5, hM.act, A]; exact hj, ?_⟩ c
        exact congrArg (Option.map _) (on_pos _ (A ▸ hj))
  refine ⟨(agrees (some a) (valuesN z (0, ∅) 0 2 + ∑ i ∈ four, g i), σ₄), r0 [] _ _ (r1 [] _ _ ?_),
    by simpa only [agrees, decide_eq_true_eq, Option.map_some, Option.some.injEq] using e6⟩
  simp only [chain]
  refine Runs.ask (Runs.ask (Runs.ask (Runs.ask ?_)))
  dsimp only [Game.host]
  erw [hx]
  rw [hσ, show step z σ₂ real .secret = σ₂ from rfl, hρ, hτ]
  refine Runs.ask (Runs.ask (Runs.ask (Runs.ask (Runs.ask (Runs.ask ?_)))))
  have o : ∀ i, ∀ j ∈ σ₄.exposed, Open σ₄ r₀ i j false := fun i j hj => .inr (.inr (.inr (.inl hj)))
  simp only [step, reply, f1, o 1 3 x3, o 1 4 x4, o 2 3 x3, o 2 4 x4, if_true,
    show Read σ₄ r₀.1 3 from .inl x3, show Read σ₄ r₀.1 4 from .inl x4, or_true, Option.getD_some, tv,
    ts 1 in_four.1 3 in_four.2.2.1 n13.symm, ts 1 in_four.1 4 in_four.2.2.2.1 n14.symm,
    ts 2 in_four.2.1 3 in_four.2.2.1 n23.symm, ts 2 in_four.2.1 4 in_four.2.2.2.1 n24.symm]
  convert Runs.ret .. using 3
  · rfl
  rw [value_eq, sum_four, sum_four, ← line_eq z in_four.1, ← line_eq z in_four.2.1]
  ring

theorem calls {g : (toy ∅ 2).Board → (toy ∅ 2).Board → (toy ∅ 2).Adversary Bool} (mark : (toy ∅ 2).Call → Bool)
    (c l : ℕ)
    (hm : ∀ j x, (mark (.round j x)).toNat = c) (hg : ∀ D P, (g D P).Calls mark l) :
    (chain (0, ∅) [.join, .join] (fun _ => none) fun D =>
      chain (0, ∅) [.deal, .state, .spread, .gather] D (g D)).Calls mark (c * 4 * 2 + (c * 4 * 4 + l)) := by
  have := chain_calls mark c hm (0, ∅) _ _ (fun D => chain_calls mark c hm (0, ∅) l _ (hg D)
    [.deal, .state, .spread, .gather] D) [.join, .join] fun _ => none
  rwa [act_none, card_four] at this
/-- With f + 1 exposed parties the simulation fails. -/
theorem needs_limit : ¬ (toy ∅ 2).Simulated 4 5 (1 / 3329 ^ 36) := fun h => by
  have := h readPoints 0 25
    (calls _ 0 0 (fun _ _ => rfl) fun _ _ => by simp [Prog.Calls])
    (calls _ 1 1 (fun _ _ => rfl) fun _ _ => by simp [Prog.Calls])
  rw [show play true readPoints _ = 1 from play_one fun z =>
      (readPoints_runs true z).imp fun _ a => ⟨a.1, a.2.2 (.inl rfl)⟩,
    show play false readPoints _ = share fun z : (toy ∅ 2).Draws => valuesN z (0, ∅) 0 2 = 0 from
      chance_of_runs fun z => (readPoints_runs false z).imp fun _ a => ⟨a.1, a.2.trans (by simp)⟩] at this
  let add (c : Zp) (z : (toy ∅ 2).Draws) : (toy ∅ 2).Draws :=
    { z with values := fun r i s p => z.values r i s p + if i = 1 then c else 0 }
  have back : ∀ c c' z, c + c' = 0 → add c' (add c z) = z := fun c c' z e => by
    have : (add c' (add c z)).values = z.values := by
      funext r i s p
      simp only [add]
      split_ifs
      · rw [add_assoc, e, add_zero]
      · rw [add_zero, add_zero]
    exact congrArg (fun v => ({ z with values := v } : (toy ∅ 2).Draws)) this
  have e := share_equiv (⟨add 1, add (-1), fun z => back _ _ z (add_neg_cancel 1), fun z => back _ _ z
      (neg_add_cancel 1)⟩ :
    _ ≃ _) fun z : (toy ∅ 2).Draws => valuesN z (0, ∅) 0 2 = 0
  have s : share (fun z : (toy ∅ 2).Draws => valuesN z (0, ∅) 0 2 = 0) +
      share (fun z : (toy ∅ 2).Draws => valuesN (add 1 z) (0, ∅) 0 2 = 0) ≤ 1 := by
    unfold share
    rw [← add_div, div_le_one (by exact_mod_cast Fintype.card_pos), ← Nat.cast_add, Nat.cast_le, ←
        card_union_of_disjoint
      (disjoint_filter.2 fun z _ a b => by
        rw [value_eq] at a b
        simp [add, sum_add_distrib, a, in_four.1] at b)]
    exact card_le_univ _
  have := (le_abs_self _).trans this
  change share (fun z => valuesN (add 1 z) (0, ∅) 0 2 = 0) = _ at e
  norm_num [split] at this
  linarith
end Seed.Witness.Phase
