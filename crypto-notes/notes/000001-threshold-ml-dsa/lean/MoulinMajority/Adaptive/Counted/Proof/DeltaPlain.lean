import MoulinMajority.Adaptive.Counted.Proof.DeltaBoth
import MoulinMajority.Adaptive.Counted.Proof.DeltaPlainCheck
import MoulinMajority.Adaptive.Counted.Proof.DeltaPlainKept
import MoulinMajority.Adaptive.Counted.Proof.Plan
import MoulinMajority.Adaptive.Static.Proof.Redraw.ShapeWalk
/-! # The move of both deals of a key generation or plain batch, as a program -/
open Cost Moulin MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Plain
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Adaptive.Code.Early
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' : Code} {m m' n β : ℕ}
open MoulinMajority.Adaptive.Code.Delta (closing closing_made blinded_made)

/-- The course of a run with the opened relations l and the replies a to e to the check. -/
def courseOf (t : Task G) (out : Outputs Affine) (l : List OpenedRelation) (a b c d e : Got G) : Course :=
  ⟨out, l, [], (t.coinOf a).getD 0, sumsOf b, ((t.coinOf c).getD 0).1, sumsOf d, ((t.coinOf e).getD 0).1⟩
theorem told_made : Made 60000 fun g => ∀ (G : Setup) E β (t : Task G) out l a b c d e γ u₁ u₂, view t u₁ → many (got β) 44 (a :: b :: c :: d :: e :: γ) u₂ →
    Ev E (pair u₁ u₂) (courseOf t out l a b c d e) told g (151 * 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E β t out l a b c d e γ u₁ u₂ p q => ?_, ?_⟩
  · have coin (j x) (q : got β x (place j u₂)) := use2 (ev_at' (E := E) (v := pair u₁ u₂) .fst 1 p) ((ev_snd (x := ()) (r := fun _ s => s = u₂) rfl).place
      (y := x) (r' := got β) j fun _ e => e ▸ q) (coin_made.spec G E β t x)
    have sum (j x) (q : got β x (place j u₂)) := ((ev_snd (E := E) (v := u₁) (x := ()) (r := fun _ s => s = u₂) rfl).place (y := x) (r' := got β) j
      fun _ e => e ▸ q).once (f := sumsOf) (sums_made.spec G E β)
    have fst {x : Kp × Kq} {c m} (h : Ev E (pair u₁ u₂) x broad c m) := seek E (pair u₁ u₂) x.1
    have h := ev_pair (coin 0 a q.2.2.1) (ev_pair (sum 1 b q.2.2.2.1.1) (ev_pair (fst (coin 2 c q.2.2.2.1.2.1.1))
      (ev_pair (sum 3 d q.2.2.2.1.2.1.2.1.1) (fst (coin 4 e q.2.2.2.1.2.1.2.1.2.1.1)))))
    exact (h.as (e' := courseOf t out l a b c d e) (r' := told) fun _ => id).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem blinded_cut (n : ℕ × ℕ) (r : Kp × Kq) (δ : Vals) : blinded n r (cut n δ) = blinded n r δ := by
  rw [blinded, blinded, show cut n (cut n δ) = cut n δ from funext fun i => by simp only [cut]; split_ifs <;> rfl]
  funext i; simp only [cat, cut]; split_ifs <;> rfl
theorem around_made : Made 60000 fun g => ∀ (G : Setup) E (t : Task G) (y : Course) (u : Vals) z z' u₁ u₂ u₃ u₄ u₅, Has view t u₁ → told y u₂ →
    Has vals (cut (t.plan.kept, t.plan.keptModQ) u) u₃ → Has Delta.three z u₄ → Has Delta.three z' u₅ →
    (let x := Patch.lastThree t.plan y fun b => if b then fun n => (u n).1 else 0; z = (x 0, x 1, x 2)) →
    (let x := Patch.lastThree t.plan y 0; z' = (x 0, x 1, x 2)) →
    Ev E (pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅) (Patch.around t.plan y u) (sides vals) g (9 * 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E t y u z z' u₁ u₂ u₃ u₄ u₅ p q _ _ _ e e' => ?_, ?_⟩
  · let V := pair (pair (pair (pair u₁ u₂) u₃) u₄) u₅
    have h0 := ev_at' (E := E) (v := V) (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9 q.1
    have h1 := use4 (seek E V t.plan.k2) (seekUp E V (2 * t.plan.k1 + 1) 4100)
      (ev_at' (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))))) 15 q.2.2.2.2)
      (seek E V (z.1 - z'.1, z.2.1 - z'.2.1, z.2.2 - z'.2.2)) fun _ _ _ _ p₁ p₂ p₃ p₄ => closing_made.spec E _ _ _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
    have := ev_pair (seekUp E V (t.plan.signs + t.plan.masks) (3 * 2 ^ 20)) (seekUp E V 0 0)
    have h2 := use3 (ev_pair (seekUp E V (t.plan.signs + t.plan.masks + 8 * (3 + 2 * t.plan.k1 + 2 * t.plan.k2)) (3 * 2 ^ 20)) (seekUp E V 0 (2 ^ 18))) h0
      (seekAs E V (cat (t.plan.signs + t.plan.masks, 0) 0 (ofP (flatten (closing t.plan.k2 (2 * t.plan.k1 + 1) y.r₂ (z.1 - z'.1, z.2.1 - z'.2.1, z.2.2 - z'.2.2))))) cellsT)
      fun _ _ _ p₁ p₂ p₃ => blinded_made.spec E _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩
    have h3 := use3 (seekAs E V (t.plan.kept, t.plan.keptModQ) (_root_.Cost.both (upto (3 * 2 ^ 20)) (upto (2 ^ 18)))) h0
      (seekAs E V (cut (t.plan.kept, t.plan.keptModQ) u) cellsT) fun _ _ _ p₁ p₂ p₃ => blinded_made.spec E _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩
    rw [blinded_cut] at h3
    rw [show cat _ 0 _ = ofP (Patch.plainMove t.plan y fun n => (u n).1) from funext fun n => by
      subst e e'; simp only [cat, ofP, Patch.plainMove, Nat.not_lt_zero, if_false]; rfl] at h2
    exact (ev_sides (f := Patch.around t.plan y u) h2 h3).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem seen_below {t : Task G} {g : Got G} {γ} {y : Goal G} (h : view t w) (hk : t.slots = 0) (e : Ends t g γ y) : products y.2.1 ≤ 2 ^ 22 ∧
    ∀ c ∈ y.2.1, Below t.plan.top c.1.2 ∧ ∀ z ∈ c.1.1, Below t.plan.top z.1 ∧ Below t.plan.top z.2 := by
  have f := planned G h.fair.ok t h.ok hk
  obtain ⟨-, -, -, -, h1, h2⟩ := Shape.reach_within (f.within g.1.sum g.1) e
  have := f.counts; have := products_le h.ok
  refine ⟨h2.trans (by simp [products, squares, Function.comp_def]; omega), fun c hc => (h1 c hc).elim (fun q => ?_) id⟩
  obtain ⟨n, l, rfl⟩ := List.mem_map.1 q
  have l : n < t.plan.top false := (List.mem_range.1 l).trans_le (Nat.le_add_right ..)
  exact ⟨Shape.below_zero _, fun z hz => by rw [List.mem_singleton.1 hz]; exact ⟨Shape.below_cell l, Shape.below_cell l⟩⟩
theorem solver_made : Made (2 ^ 24) fun c => ∀ (G : Setup) E β (t : Task G) g γ out l a b c' d e γ' total u₁ u₂ u₃, view t u₁ → many (got β) 44 (g :: γ) u₂ →
    keep total u₃ → t.slots = 0 → Squared t g.1 → Ends t g γ (out, l, a :: b :: c' :: d :: e :: γ') →
    Ev E (pair (pair u₁ u₂) u₃) (Patch.around t.plan (courseOf t out l a b c' d e)
      (if t.attempts = 0 then Patch.keptMake total else Patch.keptBatch t.attempts (lives t g.1) total)) (sides vals) c (185 * 2 ^ 40) := by
  apply Exists.intro; refine ⟨fun G E β t g γ out l a b c d e γ' total u₁ u₂ u₃ p q r hk hs he => ?_, ?_⟩
  · have lo := seen_below p hk he
    have at₁ {s} : Ev E (pair (pair (pair u₁ u₂) u₃) s) t view _ 5 := ev_at' (.comp .fst (.comp .fst .fst)) 5 p
    have at₂ {s} : Ev E (pair (pair (pair u₁ u₂) u₃) s) _ _ _ 5 := ev_at' (.comp .snd (.comp .fst .fst)) 5 q
    have h1 := (use3 (ev_at' (v := pair (pair u₁ u₂) u₃) (.comp .fst .fst) 3 p) (ev_at' (.comp .fst (.comp .fst (.comp .snd .fst))) 7 q.2.2.1.1) (ev_snd r)
      fun _ _ _ p₁ p₂ p₃ => keptMove_made.spec G E β t g.1 total _ _ _ p₁ p₂ p₃ hk hs).as (r' := vals) fun _ s => s.le (by decide)
    refine (h1.keep fun w₁ p₁ => (use3 at₁ at₂ (ev_snd p₁) fun _ _ _ s₁ s₂ s₃ => seen_made.spec G E β t g γ _ _ _ _ _ s₁ s₂ s₃ hk he).keep fun w₂ p₂ =>
      (use2 at₁.inRound (ev_at' (.comp .snd .snd) 3 p₂.2) (told_made.spec G E β t out l a b c d e γ')).keep fun w₃ p₃ =>
        use5 at₁.inRound.inRound (ev_snd p₃) (ev_snd p₁).inRound.inRound
          (use3 at₁.inRound.inRound (ev_snd p₃) (ev_at' (.comp .fst (.comp .snd .fst)) 5 p₂.1) fun _ _ _ s₁ s₂ s₃ =>
            three_made.spec G E t _ _ _ _ _ _ s₁ s₂ s₃ lo.1 rfl (Agrees.weighed lo.2 (fun b n s => ?_) _))
          (use3 at₁.inRound.inRound (ev_snd p₃) ((use3 at₁ at₂ ev_vals0 fun _ _ _ s₁ s₂ s₃ =>
              seen_made.spec G E β t g γ _ _ _ _ _ s₁ s₂ s₃ hk he).inRound.inRound.comp fun _ s => ev_at' .fst 1 s.1) fun _ _ _ s₁ s₂ s₃ =>
            three_made.spec G E t _ 0 _ _ _ _ s₁ s₂ s₃ lo.1 rfl (Agrees.weighed lo.2 (fun b n s => by cases b <;> rfl) _))
          fun _ _ _ _ _ s₁ s₂ s₃ s₄ s₅ => around_made.spec G E t _ _ _ _ _ _ _ _ _ ⟨s₁⟩ s₂ ⟨s₃⟩ ⟨s₄⟩ ⟨s₅⟩ rfl rfl).le (by decide +kernel)
    cases b
    exacts [rfl, (if_pos s).symm]
  · exact Sized.out.trans (by decide +kernel)
end Plain
open Plain Early in
theorem deltaPlain {G : Setup} (k : Kit G) : DeltaPlain k := by
  apply Exists.intro; refine ⟨fun E β π _ D j S d w x u h p hk => ?_, ?_⟩
  · obtain ⟨i, κ, -, e⟩ := h.passed
    obtain ⟨g₁, g₂, g, γ, out, l, a, b, c, f, e, γ', e₁, e₂, e₃, e₄⟩ := course_of hk h.home.2.1 e
    have h0 : Ev E (pair w u) d (digest β) _ _ := ((ev_id (x := ()) (r := fun _ s => s = w) rfl).place (y := d) 3 fun _ s => s ▸ h.said).inRound
    have h1 := (h0.place (y := d.task) (r' := task) 0 fun _ s => s.1).comp ((view_made k).spec E β π d.task)
    have h2 := (h0.comp (gots_made.spec G E β d)).comp (e' := g :: γ) (r' := many (got β) 44) (c' := .comp .snd .snd) (m' := 3) fun s q => by
      rw [e₁] at q; obtain ⟨_, _, rfl, -, q⟩ := q.split; obtain ⟨_, _, rfl, -, q⟩ := q.split; exact ev_at' _ 3 q
    simp only [Patch.solver, Patch.solution, Plan.course, e₁, e₂, List.drop_succ_cons, List.drop_zero, e₄]
    exact (use3 h1 h2 (ev_snd p) fun _ _ _ s₁ s₂ s₃ => solver_made.spec G E β _ g γ out l a b c f e γ' x _ _ _ s₁ s₂ s₃ hk e₃ e₄).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code
