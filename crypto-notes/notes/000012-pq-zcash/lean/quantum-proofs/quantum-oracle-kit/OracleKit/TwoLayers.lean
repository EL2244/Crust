import OracleKit.Atomic
/-! The smallest case of K3c: a salt s, the value y at (0, s), then the value at (1, y), N times. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]
variable (pt : Bool × Y ↪ X)

variable (V : ℕ → Finset X → Fin (T + 1) → Matrix (M × (Fin n → Y)) (M × (Fin n → Y)) ℂ) (hV : ∀ i U c, (V i U c)ᴴ * V i U c = 1)
  (inp : ℕ → Finset X → M → Fin n → Option X)
omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
theorem two_ok (U : Finset X) (s : Y) : (two pt U s).Ok 2 U ∅ := by
  unfold two
  split_ifs with a
  · trivial
  refine ⟨two_pos, by simpa using a, mem_singleton_self _, fun y => ?_⟩
  dsimp only
  split_ifs with b
  · trivial
  exact ⟨one_pos, by simp [b], mem_singleton_self _, fun _ => trivial⟩
theorem two_mass (U : Finset X) (j : ℕ) (x : X) :
    ((unif Y).mean fun s => 𝔼 G : X → Y, if x ∈ (two pt U s).nth G j then 1 else 0) ≤ 1 / Fintype.card Y := by
  have one : ∀ b, 𝔼 y : Y, (if x = pt (b, y) then 1 else 0 : ℝ) ≤ 1 / Fintype.card Y := fun b => by
    rw [Fintype.expect_eq_sum_div_card, sum_boole]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Nat.cast_le_one.2 (card_le_one.2 fun y m y' m' => ?_)
    exact (Prod.ext_iff.1 (pt.injective ((mem_filter.1 m).2.symm.trans (mem_filter.1 m').2))).2
  rw [unif_mean]
  match j with
  | 0 =>
    refine le_trans (expect_le_expect fun s _ => expect_le univ_nonempty fun G _ => ?_) (one false)
    unfold two
    by_cases a : pt (false, s) ∈ U <;> simp only [a, if_true, if_false, Lay.nth, mem_singleton, notMem_empty]
    exacts [by positivity, by convert le_rfl]
  | j + 1 =>
    refine expect_le univ_nonempty fun s _ => le_trans ?_ (one true)
    have e : 𝔼 y : Y, (if x = pt (true, y) then 1 else 0 : ℝ)
        = 𝔼 G : X → Y, if x = pt (true, G (pt (false, s))) then 1 else 0 := by
      rw [Fintype.expect_equiv (Equiv.funSplitAt (pt (false, s)) Y)
        (fun G => if x = pt (true, G (pt (false, s))) then (1 : ℝ) else 0) (fun q => if x = pt (true, q.1) then (1 : ℝ) else 0)
        fun _ => rfl, ← univ_product_univ, expect_product]
      exact expect_congr rfl fun _ _ => (expect_const univ_nonempty _).symm
    rw [e]
    refine expect_le_expect fun G _ => ?_
    unfold two
    by_cases a : pt (false, s) ∈ U <;> simp only [a, if_true, if_false, Lay.nth, notMem_empty]
    · positivity
    by_cases b : pt (true, G (pt (false, s))) ∈ U <;> simp only [b, if_true, if_false]
    · simp only [Lay.nth, notMem_empty, if_false]; positivity
    cases j
    · simp only [Lay.nth, mem_singleton]; convert le_rfl
    · simp only [Lay.nth, notMem_empty, if_false]; positivity
theorem two_runMass : runMass 2 (fun _ => 1 / (Fintype.card Y : ℝ)) = 3 / Fintype.card Y := by
  simp only [runMass, Real.sqrt_mul_self (show (0 : ℝ) ≤ 1 / Fintype.card Y by positivity), sum_range_succ, sum_range_zero]
  ring

theorem Lay.all_prog {q : Cfg X Y M C n T → Op X Y M C n T → Prop} (q1 : ∀ c Z, q c (.layer Z))
    (q2 : ∀ c a, a ∈ c.cl → q c (.call a)) : ∀ {t : Lay X Y} {l U Z rest c}, t.Ok l U Z → Z ⊆ c.cl →
    (∀ π, (rest π).All q (t.fin c π)) → (t.prog rest).All q c
  | .done, _, _, _, _, _, _, _, h => h ()
  | .shut _ _, _, _, _, _, _, ok, _, h => ⟨q1 _ _, fun _ => all_prog q1 q2 ok.2.2 subset_union_right h⟩
  | .call _ _, _, _, _, _, _, ok, s, h => ⟨q2 _ _ (s ok.1), fun y => all_prog q1 q2 (ok.2 y) s fun π => h ⟨y, π⟩⟩

theorem many_fits (H H' : X → Y) (D : ℕ) : ∀ (N U) (c : Cfg X Y M C n T), c.cl = U → c.rel = U → c.rounds + N ≤ D →
    (many pt V hV inp N U).All (fun c o => ((∀ a, o = .call a → a ∈ c.cl) ∧ ∀ Z, o = .release Z → Z ⊆ c.cl) ∧
      (o.IsRound → c.rounds < D) ∧ ∀ Z, o = .close Z → c.closes < 0) c ∧
    Paid (many pt V hV inp N U) c (N * (3 / Fintype.card Y)) ∧
    (many pt V hV inp N U).sum (fun c o => wt (o.Hits (c.cl \ c.rel)) (c.ψ H H')) (fun _ => 0) c = 0
  | 0, U, c, _, _, _ => ⟨⟨by simp [Op.IsRound], fun _ => trivial⟩, .step (by simp [Op.bound]) fun _ => .stop,
    by simp [many, Prog.sum, wt, Op.Hits]⟩
  | N + 1, U, c, cl, rel, d => by
    set c₁ := fun e => (c.next (.act (V (N + 1) U) (hV _ U)) ()).next (.round (inp N U)) e
    have f := fun e s π => (two pt U s).fin_eq ((c₁ e).next (.draw (unif Y)) s) π
    have fc : ∀ e s π, ((two pt U s).fin ((c₁ e).next (.draw (unif Y)) s) π).cl = U ∪ (two pt U s).closed π :=
      fun e s π => (f e s π).1.trans (by simp [c₁, Cfg.next, Op.draw, cl])
    have ih := fun e s π => many_fits H H' D N (U ∪ (two pt U s).closed π)
      (((two pt U s).fin ((c₁ e).next (.draw (unif Y)) s) π).next (.release ((two pt U s).closed π)) ()) (fc e s π)
      (congrArg (· ∪ _) ((f e s π).2.1.trans rel)) (by
        rw [show (Cfg.next _ (.release _) ()).rounds = c.rounds + 1 from (f e s π).2.2.1]; omega)
    have p0 : (0 : ℝ) ≤ 3 / Fintype.card Y := by positivity
    have pN : (0 : ℝ) ≤ (N + 1 : ℕ) * (3 / Fintype.card Y) := by positivity
    refine ⟨⟨by simp [Op.IsRound], fun _ => ⟨⟨by simp, fun _ => by simp only [Cfg.next]; omega, by simp⟩, fun e =>
      ⟨by simp [Op.IsRound, Op.draw], fun s => Lay.all_prog (fun _ _ => by simp [Op.IsRound, Op.layer])
        (fun _ _ m => by simpa [Op.IsRound] using m) (two_ok pt U s) (empty_subset _) fun π =>
          ⟨by simpa [Op.IsRound] using subset_union_right.trans (fc e s π).ge,
            fun _ => (ih e s π).1⟩⟩⟩⟩, ?_, ?_⟩
    · refine .step pN fun _ => .step (by simpa [Op.bound] using pN) fun e => .run _ _ _ 2 _
        (fun s => by simpa [Cfg.next, cl] using two_ok pt U s) (two_mass pt U) ?_ fun s π => .step ?_ fun _ => ?_
      all_goals simp only [two_runMass, Op.bound, sub_zero, Nat.cast_succ, add_mul, one_mul, add_sub_cancel_right]
      exacts [le_add_of_nonneg_left (by positivity), by positivity, (ih e s π).2.1]
    · simp only [many, Prog.sum, Fintype.sum_unique]
      rw [sum_eq_zero fun e _ => ?_]
      · simp [wt, Op.Hits, Cfg.next, cl, rel]
      rw [sum_eq_zero fun s _ => ?_]
      · simp [wt, Op.Hits, Op.draw]
      rw [Lay.prog_sum _ (fun _ _ => by simp [wt, Op.Hits, Op.layer]) fun _ _ => by simp [wt, Op.Hits]]
      refine sum_eq_zero fun π _ => ?_
      simp only [Prog.sum, Fintype.sum_unique]
      rw [(ih e s π).2.2]
      simp [wt, Op.Hits]

/-- The N runs cost 2√(3TN/|Y|) in all. -/
theorem two_layers [Inhabited M] [Inhabited C] (N : ℕ)
    (E : C → St Y M n T → (X → Y) → Prop) : Near ((many pt V hV inp N ∅).prL E) ((many pt V hV inp N ∅).prR E)
      (2 * √(T * (N * (3 / Fintype.card Y)))) := by
  have f := fun H H' => many_fits (C := C) pt V hV inp H H' N N ∅ .start rfl rfl (zero_add N).le
  have := near_of_small _ (k3c_dist _ (D := N) (N := 0) ((f 0 0).1.mono fun _ _ a => a.1) ((f 0 0).1.mono fun _ _ a => a.2.1)
    ((f 0 0).1.mono fun _ _ a => a.2.2) (f 0 0).2.1 (by positivity)) E
  simpa [Prog.alpha, Prog.nodes, fun H H' => (f H H').2.2] using this
/-- With 2^40 runs, 256-bit values and 2^128 queries, the bound is below 2^(-42). -/
theorem two_layers_numbers : 4 * (2 ^ 128 : ℝ) * (2 ^ 40 * (3 / 2 ^ 256)) ≤ 1 ∧
    2 * √((2 ^ 128 : ℝ) * (2 ^ 40 * (3 / 2 ^ 256))) ≤ 1 / 2 ^ 42 := by
  refine ⟨by norm_num, ?_⟩
  have : √((2 ^ 128 : ℝ) * (2 ^ 40 * (3 / 2 ^ 256))) ≤ 1 / 2 ^ 43 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  linarith

end OracleKit
