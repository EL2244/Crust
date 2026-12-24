import Seed.Witness.Phase
import Seed.Proof.Keys.Law
/-! # Controls for the keys phase

Each run breaks one claim of Seed.Statement.Phase in the small game, with one premise dropped. -/
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Seed.Witness.Phase
open Classical Finset Common Seed.Phase Seed.Phase.Game Seed.Phase.Core Seed.Keys
local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)

theorem corrupt_eq {first limit} (z) (real) {σ : (toy first limit).State} {j : Zp} (h1 : j ∉ σ.wiped)
    (h2 : j ∉ σ.exposed)
    (h3 : j ∉ first) (h4 : j ∈ four) (h5 : #σ.exposed < limit) : step z σ real (.corrupt j) =
      { σ with corrupt := insert j σ.corrupt, exposed := insert j σ.exposed,
               mem := (clean σ j).mem, shift := (clean σ j).shift } := by
  simp only [step]
  rw [if_neg (by simp [h1, h2, toy, h3]), if_pos ⟨h4, h5⟩]

/-! ## Two exposed parties sign both go and void -/
def bothSides : (toy ∅ 2).Adversary Unit :=
  chain (0, ∅) [.join, .join, .deal, .state, .spread] (fun _ => none) fun P => relay {1} .gather P (fun _ => none)
      fun Q =>
    stage (give .gather fun _ => none) ({2} : Finset Zp).toList (fun _ => none) fun _ =>
      .ask (.corrupt 3) fun _ => .ask (.corrupt 4) fun _ => relay {1} .decide (only {1, 3, 4} (Q 1)) (fun _ => none)
          fun _ =>
        relay {2} .decide (only {2, 3, 4} (some (lone (.name (0, ∅)) (.decide none)))) (fun _ => none) fun _ => .ret ()
/-- With f + 1 exposed parties, which sign both go and void, one party follows go and another shows its seed, so
that H opens the coins of an unexposed party in the batch that goes on. -/
theorem two_uses : play true bothSides (fun _ _ σ => TwoUses σ ∧ Read σ (0, ∅) 2 ∧ 2 ∉ σ.exposed) = 1 := play_one
    fun z => by
  have hl := toy_live ∅ 2
  have m1 : 1 ∈ (toy ∅ 2).act (0, ∅) := act_none ∅ 2 0 ▸ in_four.1
  have m2 : 2 ∈ (toy ∅ 2).act (0, ∅) := act_none ∅ 2 0 ▸ in_four.2.1
  obtain ⟨n12, n13, n14, n23, n24, n34⟩ := apart
  obtain ⟨σ₁, l1, s1, p1, -, -, r1⟩ := leads_gather (z := z) (α := Unit) (y := 0) hl true (ready ∅ 2 rfl (by simp))
  obtain ⟨σ₂, l2, s2, p2, -, -, r2⟩ := relay_runs (α := Unit) true (S := {1})
    ⟨s1.1, fun j hj => s1.2 j (mem_singleton.1 hj ▸ m1)⟩ (fun j hj => sig_on (fun _ => rfl) fun i hi => .inr (p1 i hi))
    (fun j hj _ => goes_go hl (by simp) (mem_singleton.1 hj ▸ m1)) (.inl rfl)
  have h2 := (s1.2 2 m2).2
  rw [← l2.mem 2 (by simpa using n12.symm)] at h2
  obtain ⟨σ₃, l3, -, c3, f3, q3, p3, -, r3⟩ := quiet_runs (z := z) (n := (0, ∅)) (α := Unit) (S := {2})
      (give .gather fun _ => none)
    (fun _ m => nameOf _ m = (0, ∅) ∧ m.last = some .decide ∧ m.went = false)
    (fun _ => some (lone (.name (0, ∅)) (.decide none))) s2.1
    (fun j hj => by obtain rfl := mem_singleton.1 hj; have := (s1.2 2 m2).1; rwa [Free, l2.same.1, l2.same.2.1])
    (fun j hj => filtered_give (σ := σ₂) nofun) (fun j hj => by
      obtain rfl := mem_singleton.1 hj
      exact Turns.intro (round_gap (view_give nofun _) rfl h2.last
          ((congrArg (pick 1) (funext fun i => by simp [resultsIn, plain])).trans
        (pick_none 1))) (Prod.ext (congrArg Ctx.name h2.name) rfl)
            ⟨h2.name, rfl, (by simpa [Step.rank] using h2.went :)⟩)
    fun _ _ a => a.2.2
  have a1 : σ₃.corrupt = ∅ := by rw [l3.same.1, l2.same.1, l1.same.1]
  have a2 : σ₃.wiped = ∅ := by rw [l3.same.2.1, l2.same.2.1, l1.same.2.1]
  have a3 : σ₃.exposed = ∅ := by rw [l3.same.2.2.1, l2.same.2.2.1, l1.same.2.2.1]
  have e3 := corrupt_eq z true (σ := σ₃) (j := 3) (by simp [a2]) (by simp [a3]) (by simp) in_four.2.2.1 (by simp [a3])
  rw [clean_none c3.2] at e3
  have e4 := corrupt_eq z true (σ := step z σ₃ true (.corrupt 3)) (j := 4) (by simp [e3, a2])
      (by simp [e3, a3, n34.symm])
    (by simp) in_four.2.2.2.1 (by simp [e3, a3])
  rw [clean_none (by rw [e3]; exact c3.2)] at e4
  generalize hσ : step z (step z σ₃ true (.corrupt 3)) true (.corrupt 4) = σ₄ at e4
  have b : σ₄.corrupt = {4, 3} ∧ σ₄.wiped = ∅ ∧ σ₄.exposed = {4, 3} ∧ σ₄.mem = σ₃.mem ∧ σ₄.log = σ₃.log ∧
      σ₄.shift.poly = 0 ∧ σ₄.shift.tail = none := by
    rw [e4, e3]
    exact ⟨by simp [a1], a2, by simp [a3], rfl, rfl, c3⟩
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
  have h1 := (s2.2 1 (mem_singleton_self _)).2
  rw [← l3.mem 1 (by simpa using n12), ← b4] at h1
  obtain ⟨σ₅, l5, s5, -, -, -, r5⟩ := relay_runs (α := Unit) true (S := {1}) (σ := σ₄) (s' := .digits)
    (P := only {1, 3, 4} (some (pDecide z (0, ∅) (some (squaresN z (0, ∅))) 1)))
        (o := pDigits z (0, ∅) (squaresN z (0, ∅)))
    ⟨b6, fun j hj => by
      obtain rfl := mem_singleton.1 hj
      exact ⟨⟨in_four.1, notMem_empty _, by simp [b1, n13, n14], by simp [b2]⟩, h1⟩⟩
          (fun j hj => sig_only (s := .decide) rfl fun i hi => by
      obtain rfl := mem_singleton.1 hj
      refine or_iff_not_imp_left.2 fun a => ?_
      obtain rfl : i = 1 := by simp [b3] at a hi; simpa [a.1, a.2] using hi
      rw [b5]
      exact l3.log (p2 1 hj)) (fun j _ m h => goes_only hl (fun i hi => by
        rw [act_none, mem_four]; simp at hi; exact hi.imp_right .inr) (show 3 ≤ _ by simp [n13, n14, n34]) h) (.inl rfl)
  have q := q3 2 (mem_singleton_self _)
  rw [← b4, ← l5.mem 2 (by simpa using n12.symm)] at q
  obtain ⟨σ₆, l6, -, -, -, -, p6, -, r6⟩ := quiet_runs (z := z) (n := (0, ∅)) (α := Unit) (S := {2})
    (give .decide (only {2, 3, 4} (some (lone (.name (0, ∅)) (.decide none))))) (fun _ m => m.went = false)
    (fun _ => some (lone (.name (0, ∅)) (.reveal ()))) s5.1 (fun j hj => by
      obtain rfl := mem_singleton.1 hj
      exact ⟨in_four.2.1, notMem_empty _, by simp [l5.same.1, b1, n23, n24], by simp [l5.same.2.1, b2]⟩)
    (fun j hj => filtered_give (σ := σ₅) <| sig_only (s := .decide) rfl fun i hi => by
      obtain rfl := mem_singleton.1 hj
      refine or_iff_not_imp_left.2 fun a => ?_
      obtain rfl : i = 2 := by simp [l5.same.2.2.1, b3] at a hi; simpa [a.1, a.2] using hi
      exact l5.log (b5 ▸ p3 2 hj _ rfl)) (fun j hj => by
      obtain rfl := mem_singleton.1 hj
      refine Turns.intro (round_reveal (view_only (by exact congrArg Ctx.name q.1)) q.2.1 ?_)
        (Prod.ext (congrArg Ctx.name q.1) rfl) q.2.2
      refine le_trans (show 3 ≤ #({2, 3, 4} : Finset Zp) by simp [n23, n24, n34]) (votes_only (fun i hi => ?_) _ _ _)
      rw [show active (toy ∅ 2).plan _ = _ from congrArg (toy ∅ 2).act q.1, act_none, mem_four]
      exact .inr (by simpa using hi)) fun _ _ a => a
  have h := (s5.2 1 (mem_singleton_self _)).2
  rw [← l6.mem 1 (by simpa using n12)] at h
  refine ⟨((), σ₆), r1 [] _ _ (r2 _ _ _ (r3 _ _ _ (Runs.ask (Runs.ask ?_)))), ⟨1, h.went.2 le_rfl, 2,
    .inr (.inr ⟨∅, (), h.batch ▸ p6 2 (mem_singleton_self _) _ rfl⟩)⟩, .inr (p6 2 (mem_singleton_self _) _ rfl),
    by simp [l6.same.2.2.1, l5.same.2.2.1, b3, n23, n24]⟩
  dsimp only [Game.host]
  rw [hσ, if_pos (mem_singleton_self _)]
  exact r5 _ _ _ (r6 _ _ _ (Runs.ret ..))

/-! ## With an honest party left out, one exposed party shifts the squares -/
def bump : Sl := fun s => if s.1 = 0 then 1 else 0
/-- Party 3 adds the columns of bump to its slices. -/
def bend (P : (toy {4} 1).Board) : (toy {4} 1).Board := Function.update P 3 ((P 3).map fun u =>
  let sl j := (u.2.2.2 j).map (· + colAt (τ := (toy {4} 1).τ) bump j); (u.1, .spread sl, u.2.2.1, sl))
/-- Party 3 posts the result on the line through those of parties 1 and 2. -/
def third (P : (toy {4} 1).Board) : (toy {4} 1).Board := Function.update P 3 (match P 1, P 2 with
  | some (c, .gather (some (rd, some a)), _), some (_, .gather (some (_, some b)), _) =>
    some (lone c (.gather (some (rd, some (b + b - a)))))
  | _, _ => none)
def shifting : (toy {4} 1).Adversary Unit :=
  chain (0, {4}) [.join, .join, .deal, .state] (fun _ => none) fun P => .ask (.corrupt 3) fun _ =>
    relay {1, 2} .spread (bend P) (fun _ => none) fun P => relay {1, 2} .gather (third P) (fun _ => none) fun P =>
      relay {1, 2} .decide (only {1, 2, 3} (P 1)) (fun _ => none) fun _ => .ret ()
theorem colAt_add {τ : Types} (a b : Slot τ → Zp) (j : Zp) : colAt (a + b) j = colAt a j + colAt b j := funext fun c =>
    by
  simp [colAt, mul_add, sum_add_distrib]
/-- Party 4 is honest and left out, and party 3 is exposed. Party 1 follows T goes on squares that are not those of the
values that it shares. -/
theorem needs_premise : play true shifting (fun _ _ σ => (σ.mem 1).went ∧
    ¬ ∃ W, Through σ (σ.mem 1) W ∧ (σ.mem 1).squares = some ((toy {4} 1).squaresOf (W 0))) = 1 := play_one fun z => by
  have hl := toy_live {4} 1
  obtain ⟨n12, n13, n14, n23, n24, n34⟩ := apart
  have A : ∀ {i}, i ∈ (toy {4} 1).act (0, {4}) ↔ i = 1 ∨ i = 2 ∨ i = 3 := fun {i} => by
    rw [act_one, mem_erase, mem_four]
    exact ⟨fun a => a.2.imp_right (Or.imp_right (·.resolve_right a.1)), by rintro (rfl | rfl | rfl) <;> simp [*]⟩
  have sub : ∀ j ∈ ({1, 2} : Finset Zp), j ∈ (toy {4} 1).act (0, {4}) := fun j hj => A.2
      ((mem_insert.1 hj).imp_right fun a => .inl (mem_singleton.1 a))
  obtain ⟨σ₁, l1, s1, p1, -, -, r1⟩ := leads_spread (z := z) (α := Unit) (y := 0) hl true (ready {4} 1 rfl (by simp))
  have e := corrupt_eq z true (σ := σ₁) (j := 3) (by simp [l1.same.2.1]) (by simp [l1.same.2.2.1])
      (by rw [mem_singleton]; exact n34)
    in_four.2.2.1 (by simp [l1.same.2.2.1])
  rw [clean_none s1.1.2] at e
  generalize hσ : step z σ₁ true (.corrupt 3) = σ₂ at e
  have x3 : 3 ∈ σ₂.exposed := by rw [e]; exact mem_insert_self ..
  have s2 : Stand z (0, {4}) 0 .spread {1, 2} σ₂ := by
    rw [e]
    refine ⟨s1.1, fun j hj => ⟨?_, (s1.2 j (sub j hj)).2⟩⟩
    obtain ⟨a1, a2, a3, a4⟩ := (s1.2 j (sub j hj)).1
    exact ⟨a1, a2, by simp at hj; rcases hj with rfl | rfl <;> simp [*], a4⟩
  let Y (i : Zp) := maskedN z (0, {4}) i + if i = 3 then bump else 0
  let W (x : Zp) := maskedN z (0, {4}) x + ((x - 1) * (x - 2) * 2⁻¹) • bump
  have hW : Low (2 * 1) W := Uq.Poly.add (low_masked hl (by simp)) (Uq.Poly.map (LinearMap.toSpanSingleton Zp _ bump)
    (show Low 2 fun x : Zp => (x - 1) * (x - 2) * 2⁻¹ from
        ⟨fun k => if k = 0 then 1 else if k = 1 then - 3 * 2⁻¹ else 2⁻¹,
      fun x => by simp [sum_range_succ]; have := two_ne; field_simp; ring⟩))
  have hY : ∀ i ∈ (toy {4} 1).act (0, {4}), Y i = W i := fun i hi => by
    rcases A.1 hi with rfl | rfl | rfl
    · simp [Y, W, n13]
    · simp [Y, W, n23]
    · simp only [Y, W, if_true]
      rw [show ((3 : Zp) - 1) * (3 - 2) * 2⁻¹ = 1 by have := two_ne; field_simp; ring, one_smul]
  have b1 : bend (on (w := toy {4} 1) (0, {4}) (pSpread z (0, {4}) (maskedN z (0, {4})))) =
      on (w := toy {4} 1) (0, {4}) (pSpread z (0, {4}) Y) := by
    funext i
    by_cases c : i = 3
    · subst c
      have : (fun j => (slices ((toy {4} 1).act (0, {4})) (maskedN z (0, {4}) 3) j).map
          (· + colAt (τ := (toy {4} 1).τ) bump j)) =
          slices ((toy {4} 1).act (0, {4})) (Y 3) := funext fun j => by
        by_cases hj : j ∈ (toy {4} 1).act (0, {4})
        · rw [slices_on _ hj, slices_on _ hj, show Y 3 = maskedN z (0, {4}) 3 + bump
              by simp only [Y, if_true], colAt_add]; rfl
        · rw [slices, slices, if_neg hj, if_neg hj]; rfl
      rw [bend, Function.update_self, on_pos _ (A.2 (by simp)), on_pos _ (A.2 (by simp))]
      exact congrArg (fun sl => some (Ctx.counted (countedN z (0, {4})), Body.spread sl, fun _ => none, sl)) this
    · rw [bend, Function.update_of_ne c]
      simp only [on, pSpread, Y, if_neg c, add_zero]
  obtain ⟨σ₃, l3, s3, p3, -, -, r3⟩ := relay_runs (α := Unit) true s2 (fun j hj => sig_on (p := pSpread z (0, {4}) Y)
    (fun _ => rfl) fun i hi => by
      by_cases c : i = 3
      · exact .inl (c ▸ x3)
      · refine .inr ?_
        rw [e]
        simpa only [pSpread, Y, if_neg c, add_zero] using p1 i hi)
    (fun j hj _ => goes_gather hl (by simp) (sub j hj) hW hY) (.inl rfl)
  have b2 : third (fun i => if i ∈ ({1, 2} : Finset Zp) then some (pGather z (0, {4}) Y (W 0) i) else none) =
      on (w := toy {4} 1) (0, {4}) (pGather z (0, {4}) Y (W 0)) := by
    funext i
    by_cases c : i = 3
    · subst c
      obtain ⟨u, hu⟩ := low_colAt (τ := (toy {4} 1).τ) (W 0)
      have : colAt (τ := (toy {4} 1).τ) (W 0) 2 + colAt (τ := (toy {4} 1).τ) (W 0) 2 - colAt (τ := (toy {4} 1).τ) (W 0)
          1 =
          colAt (τ := (toy {4} 1).τ) (W 0) 3 := by
        simp only [hu, sum_range_succ]
        funext c
        simp
        ring
      rw [third, Function.update_self, on_pos _ (A.2 (by simp)), if_pos (by simp), if_pos (by simp)]
      simp only [pGather, lone, this]
    · rw [third, Function.update_of_ne c]
      exact ite_congr (propext (by rw [A]; simp [c])) (fun _ => rfl) fun _ => rfl
  obtain ⟨σ₄, l4, s4, p4, -, -, r4⟩ := relay_runs (α := Unit) true s3
      (fun j hj => sig_on (p := pGather z (0, {4}) Y (W 0))
    (fun _ => rfl) fun i hi => by
      by_cases c : i = 3
      · exact .inl (by rw [l3.same.2.2.1, c]; exact x3)
      · exact .inr (p3 i (mem_insert.2 ((A.1 hi).imp_right fun a => mem_singleton.2 (a.resolve_right c)))))
    (fun j hj _ => goes_go hl (by simp) (sub j hj)) (.inl rfl)
  obtain ⟨σ₅, l5, s5, -, -, -, r5⟩ := relay_runs (α := Unit) true s4
    (P := only {1, 2, 3} (some (pDecide z (0, {4}) (some (trim _ (colAt (W 0)))) 1)))
        (fun j hj => sig_only (s := .decide) rfl
      fun i hi => by
        by_cases c : i = 3
        · exact .inl (by rw [l4.same.2.2.1, l3.same.2.2.1, c]; exact x3)
        · exact .inr (p4 i (mem_insert.2 ((mem_insert.1 hi).imp_right fun a =>
            mem_singleton.2 ((mem_insert.1 a).resolve_right fun b => c (mem_singleton.1 b))))))
    (fun j _ m h => goes_only hl (fun i hi => A.2 (by simpa using hi)) (show 3 ≤ _ by simp [n12, n13, n23]) h)
        (.inl rfl)
  have h1 := (s5.2 1 (by simp)).2
  refine ⟨((), σ₅), r1 [] _ _ (Runs.ask ?_), h1.went.2 le_rfl, fun ⟨V, hV, hs⟩ => ?_⟩
  · dsimp only [Game.host]
    rw [hσ, b1]
    refine r3 _ _ _ ?_
    rw [b2]
    refine r4 _ _ _ ?_
    dsimp only
    rw [if_pos (mem_insert_self _ _)]
    exact r5 _ _ _ (Runs.ret ..)
  · have : V = valuesN z (0, {4}) := hV.1.ext (low_values hl (by simp)) (J := {1, 2}) (by simp [n12]) fun j hj =>
      (hV.2 j _ ((s5.2 j hj).2.values (by decide)) (((s5.2 j hj).2.counted (by decide)).trans
          (h1.counted (by decide)).symm)).symm
    have := congrFun (Option.some.inj ((h1.squares (by decide)).symm.trans hs)) (0, ())
    rw [trim, if_pos (by rfl), listOf_eq slots (low_colAt _) (J := {1, 2}) (by simp [n12]) fun _ _ => rfl, ‹V = _›,
      ← masked_zero] at this
    have two := two_ne
    simp [W, bump] at this
    exact two this
end Seed.Witness.Phase
