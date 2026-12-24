import Aggregate.Advice.Main
/-! The premises can be met with content, and no part of the bound can be dropped. In the first two examples a cell names
itself, and a round draws one uniform cell. -/
noncomputable section
namespace Aggregate.Advice.Witness
open Classical Common Finset Real Proof
open scoped ENNReal BigOperators

/-- A round that draws one cell. -/
abbrev atPoint {C A Y : Type} [Fintype C] [Nonempty C] (play : C → A → Prog C (fun _ => Y) Prop) :
    Round C C A fun _ => Y := ⟨C, unif C, fun s => {s}, play⟩
theorem point_le {C : Type} [Fintype C] [Nonempty C] (N : Finset C) {n : ℕ} (h : #N ≤ n) :
    pr (unif C) (fun ω => ∃ s ∈ N, s ∈ ({ω} : Finset C)) ≤ n / Fintype.card C := by
  have := mean_unif_set (N : Set C) n (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast h)
  simpa [pr_eq, ENNReal.toReal_div] using ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by simp)) this
theorem mean_at {C Y : Type} [Fintype C] [Fintype Y] [Nonempty Y] (s : C) (y : Y) :
    mean (unif (Table fun _ : C => Y)) (fun O => ind (y = O s)) = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  rw [mean_update s]
  simp only [Function.update_self, mean_const, eq_comm (a := y), mean_ind_eq, unif_apply]

/-! ## Predicting the function at a random point -/
section Predict
variable (C A Y : Type) [Fintype C] [Nonempty C] [Fintype A] [Fintype Y] [Nonempty Y]
/-- A program with `m` bits of advice gets a uniform point, makes at most `q` calls at other points, and guesses the value at
its point. -/
def Predicts : Prop := ∀ (f : (C → Y) → A) (P : C → A → Prog C (fun _ => Y) Y) (m q : ℕ), Fintype.card A ≤ 2 ^ m →
  (∀ s a, (P s a).Calls (fun _ => true) q ∧ (P s a).Calls (· = s) 0) →
  wins f (atPoint fun s a => do pure ((← P s a) = (← call s))).real ≤
    1.924 / Fintype.card Y + 5.34 * m * ((q + 1) / Fintype.card C)
variable {C A Y}
omit [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] in
theorem fixed_mix {α : Type} {D : C → Prop} {s : C} (hD : ∀ c, D c → c = s) (O O' : C → Y) (p : Prog C (fun _ => Y) α)
    (hp : p.Calls (· = s) 0) : fixed (mix D O O') p = fixed O p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => simp only [fixed, fun b => ih b (hp b)]
  | ask c k ih =>
    have hc : ¬ D c := fun h => by simpa [hD c h] using hp.1
    simp only [fixed, mix, if_neg hc]
    exact ih _ (by simpa using hp.2 _)
theorem predicts : Predicts C A Y := by
  intro f P m q hm hP
  refine (figures _ (fun c => {c}) f m (q + 1) ((q + 1) / Fintype.card C) hm ⟨fun s a => ?_, fun N hN => ?_⟩).1.trans ?_
  · exact names_of_weighs (k := 1) (by simp) _ (q + 1) _ _ ((calls_iff (fun _ => true) _ _).1
      ((hP s a).1.bind fun _ => (Prog.Calls.call_one s).map)) (by simp)
  · exact_mod_cast point_le N hN
  · rw [wins_fresh, div_eq_mul_inv 1.924]
    gcongr
    rw [← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
    refine ENNReal.toReal_mono (by simp) (mean_le _ fun O _ => mean_le _ fun s _ => ?_)
    have hD : ∀ c : C, (∃ x ∈ ({c} : Finset C), x ∈ ({s} : Finset C)) → c = s := by simp
    simp only [win, bind_eq, fixed_bind, mean_bind, fixed_mix hD _ _ _ (hP s _).2]
    rw [mean_comm]
    refine mean_le _ fun y _ => le_of_eq ?_
    simpa [call, fixed, mix, Pure.pure] using mean_at s y
end Predict

/-! ## One bit of advice: the parity of all cells -/
/-- The program reads all `k + 1` cells, and wins if the advice is their parity. -/
abbrev parity (k : ℕ) := atPoint (C := Fin (k + 1)) (Y := ZMod 2) fun _ (a : ZMod 2) =>
  (fun v => a = ∑ i, v i) <$> each (k + 1) call
/-- The chance of a win on the function, and with the drawn cell drawn again. -/
def real (k : ℕ) : ℝ := wins (∑ i, · i) (parity k).real
@[inherit_doc real] def again (k : ℕ) : ℝ := wins (∑ i, · i) ((parity k).fresh fun c => {c})

theorem fixed_each {C Y : Type} (O : C → Y) (n : ℕ) (g : Fin n → C) :
    fixed O (each n fun i => (call (g i) : Prog C (fun _ => Y) Y)) = .pure fun i => O (g i) := by
  induction n with
  | zero => exact congrArg PMF.pure (funext fun i => i.elim0)
  | succ n ih =>
    simp only [each, bind_eq, call, Prog.bind, fixed] at ih ⊢
    rw [fixed_bind, ih fun i => g i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (funext fun i => Fin.cases rfl (fun _ => rfl) i)
theorem win_parity (k : ℕ) (O : Table fun _ : Fin (k + 1) => ZMod 2) (a : ZMod 2) :
    win O ((fun v => a = ∑ i, v i) <$> each (k + 1) call) = ind (a = ∑ i, O i) := by
  simp only [win, Law.map_eq, fixed_bind, fixed_each O (k + 1) fun i => i, PMF.pure_bind, fixed, mean_pure]
theorem real_eq (k : ℕ) : real k = 1 := by simp [real, wins_real, realWin, win_parity]
theorem again_eq (k : ℕ) : again k = 1 / 2 := by
  have : ∀ (O O' : Fin (k + 1) → ZMod 2) (s : Fin (k + 1)), (∑ i, O i = ∑ i, mix (fun c => ∃ x ∈ ({c} : Finset _),
      x ∈ ({s} : Finset _)) O O' i) ↔ O s = O' s := fun O O' s => by
    rw [← add_sum_erase _ O (mem_univ s), ← add_sum_erase _ (mix _ O O') (mem_univ s),
      sum_congr rfl fun i hi => show mix _ O O' i = O i by simp [mix, ne_of_mem_erase hi], add_left_inj]
    simp [mix]
  simp only [again, wins_fresh, freshWin, win_parity, this, mean_at, mean_const]
  simp

/-- With one cell the premises hold at `n = δ = 1`, and the bound fails with no term for the advice, with no loss for other
rounds, or with no factor. With 256 cells each is drawn with chance `1/256`, and the bound fails at `n = 1`, since the
program names them all. The core fails for scores that share a block. -/
def Controls : Prop := (parity 0).Sparse (fun c => {c}) 1 1 ∧
  ¬ real 0 * (1 - (1 - 1) * 1) ≤ (exp 1 - 1) / 1 * again 0 ∧
  ¬ real 0 ≤ 1 * log 2 / (8 * 1) + (exp 1 - 1) / 1 * again 0 ∧
  ¬ real 0 * (1 - (1 - 1) * 1) ≤ 1 * log 2 / (1 * 2) + again 0 ∧
  ((∀ s, pr (parity 255).coins (s ∈ (parity 255).drawn ·) ≤ 1 / 256) ∧
    ¬ real 255 * (1 - (8 - 1) * 1 * (1 / 256)) ≤ 1 * log 2 / (8 * 1) + (exp 1 - 1) / 1 * again 255) ∧
  let Φ (a : Bool) (O : Unit → Bool) : ℝ := if a = O () then 1 else 0
  ¬ 1 * 𝔼 O, ∑ _i : Fin 8, Φ (O ()) O ≤ log (Fintype.card Bool) +
    (exp 1 - 1) * 𝔼 O, 𝔼 O', ∑ _i : Fin 8, Φ (O ()) (mix (fun _ => True) O O')
theorem controls : Controls := by
  have l := log_two_lt_d9
  have e := exp_one_lt_d9
  refine ⟨⟨fun s a => ?_, fun N hN => by simpa using point_le N hN⟩, ?_, ?_, ?_, ⟨fun s => ?_, ?_⟩, ?_⟩
  · exact names_of_weighs (k := 1) (by simp) _ 1 _ _ ((calls_iff (fun _ => true) _ _).1
      (Prog.Calls.each fun i => Prog.Calls.call_one i).map) (by simp)
  iterate 3 (rw [real_eq, again_eq]; linarith)
  · simpa using point_le {s} (n := 1) (by simp)
  · rw [real_eq, again_eq]; linarith
  · have sum : ∀ g : Bool → ℝ, 𝔼 O : Unit → Bool, g (O ()) = (g true + g false) / 2 := fun g => by
      rw [Fintype.expect_equiv (Equiv.funUnique Unit Bool) (fun O => g (O ())) g fun _ => rfl,
        Fintype.expect_eq_sum_div_card]; simp
    have h : ∀ a : Bool, 𝔼 O' : Unit → Bool, ∑ _i : Fin 8, (if a = O' () then 1 else 0 : ℝ) = 4 := fun a => by
      rw [sum fun b => ∑ _i : Fin 8, if a = b then 1 else 0]; cases a <;> norm_num
    simp only [mix, if_true, h, Fintype.expect_const]
    norm_num
    linarith

/-! ## A key names a cell, whose value names a second cell -/
section Chain
variable (K N A : Type) [Fintype K] [Nonempty K] [Fintype N] [Nonempty N] [Fintype A]
/-- The game reads the name under the key `k`, and the guess `y` wins if it is the value under that name. -/
abbrev chain (k : K) (y : N) : Prog (K ⊕ N) (fun _ => N) Prop := .ask (.inl k) fun s => .ask (.inr s) fun v => .ret (y = v)
/-- For a new uniform key, two hops bound each guess from the advice and the key. -/
def Chained : Prop := ∀ (f : (K ⊕ N → N) → A) (guess : K → A → N) (m : ℕ), Fintype.card A ≤ 2 ^ m →
  wins f (fun a => do let k ← sample (unif K); chain K N k (guess k a)) ≤
    1.971 * (3 / Fintype.card N) + 5.34 * m * (1 / Fintype.card K) + 5551 * m * (1 / Fintype.card N)
variable {K N A}
theorem chained : Chained K N A := by
  intro f guess m hm
  refine (twice ⟨K, unif K, fun k => {k}, fun k a => chain K N k (guess k a)⟩ (Sum.elim (fun k => {k}) fun _ => ∅) f m 1
    (fun _ y => y) id (Sum.elim (fun _ => ∅) fun s => {s}) 1 1 (1 / Fintype.card K) (1 / Fintype.card N) hm
    ⟨fun _ _ _ _ => by simp [Names], fun M hM => by simpa using point_le M hM⟩
    ⟨fun _ _ => PMF.map_id _, fun _ _ => ⟨by simp [Prog.Calls], fun _ _ => by simp [Names]⟩, by positivity,
      fun s => by simpa [eq_comm] using point_le {s} (n := 1) (by simp)⟩).trans ?_
  have : ∀ x : ℝ, x ≤ (Fintype.card N : ℝ)⁻¹ → x + 1 * (1 + 1) * (1 / Fintype.card N) ≤ 3 / Fintype.card N := fun x h => by
    rw [div_eq_mul_inv 3, one_div]; linarith
  rw [Nat.cast_one, one_mul 1, one_mul (1 / _)]
  gcongr
  refine this _ ?_
  rw [wins_eq, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  refine ENNReal.toReal_mono (by simp) (mean_le _ fun O _ => (win_draw O (unif K) _).le.trans (mean_le _ fun k _ => le_of_eq ?_))
  simp [aside, recorder, keeps, Prog.serve, win, Law.map_eq, call, sample, Prog.bind, fixed,
    eq_comm (a := guess _ _), mean_ind_eq]
  exact mean_const (unif N) (Fintype.card N : ℝ≥0∞)⁻¹
variable (K N) in
/-- A value of `δ` for `Outer`, where the drawn string is `w k` for a new seed `k`. The strings `M` hold it with chance at
most their number, plus the number of seeds that `w` loses by collisions, over the number of seeds. -/
def Seeded : Prop := ∀ (w : K → N) (M : Finset N), pr (unif K) (fun k => ∃ s ∈ M, s ∈ ({w k} : Finset N)) ≤
  (#M + (Fintype.card K - #(univ.image w))) / Fintype.card K
omit [Fintype N] [Nonempty N] in
theorem seeded : Seeded K N := fun w M => by
  have h : #{k | w k ∈ M} + #(univ.image w) ≤ #M + Fintype.card K := by
    have h1 : #(univ.image w) ≤ #M + #{k | w k ∉ M} := by
      refine le_trans (card_le_card fun s hs => ?_) ((card_union_le M (image w {k | w k ∉ M})).trans
        (add_le_add_right card_image_le _))
      obtain ⟨k, -, rfl⟩ := mem_image.1 hs
      by_cases e : w k ∈ M
      · exact mem_union_left _ e
      · exact mem_union_right _ (mem_image_of_mem _ (by simpa using e))
    have h2 := card_filter_add_card_filter_not (s := univ) fun k => w k ∈ M
    rw [card_univ] at h2
    omega
  have := point_le (C := K) {k | w k ∈ M} le_rfl
  simp only [mem_singleton, exists_eq_right, mem_filter, mem_univ, true_and] at this ⊢
  refine this.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have : ((#{k | w k ∈ M} + #(univ.image w) : ℕ) : ℝ) ≤ (#M + Fintype.card K : ℕ) := Nat.cast_le.2 h
  push_cast at this; linarith
end Chain

/-- The strings must be drawn apart from the function. With one fixed key, the name is uniform among 64 and a run names
one string. Six bits of advice always win, while a redrawn cell under the name is guessed once in 64 runs. -/
def Apart : Prop :=
  let f (O : Unit ⊕ Fin 64 → Fin 64) := O (.inr (O (.inl ())))
  ¬ wins f (chain Unit (Fin 64) ()) ≤ 1.924 * wins f (fun y => .ask (.inl ()) fun s =>
    redraw (· = .inr s) (.ask (.inr s) fun v => .ret (y = v))) + 5.34 * 6 * (1 / 64)
theorem apart : Apart := by
  simp only [Apart, wins_eq, win_ask, win_redraw, win_ret, mix, if_true, mean_at, mean_const, ind_true]
  norm_num
end Aggregate.Advice.Witness
