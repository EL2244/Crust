import OracleKit.Drift
/-! K3. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

section potentials
variable (ht : ℕ → ℕ) (p : ℝ)
/-- What holds at every node of a legal run. -/
structure Inv (c : Cfg X Y M C n T) : Prop where
  rel : c.rel ⊆ c.cl
  ind : Ind c.cl c.ψ
  small : c.Small
  lo : 0 ≤ c.coined
  hi : c.coined ≤ p
/-- The potential of the errors of coined Closes. -/
def pot (c : Cfg X Y M C n T) (y : Fam X Y (St Y M n T)) : ℝ :=
  (nn y + 3 * nn c.ψ) / (1 - T * (p - c.coined)) - 3 * nn c.ψ
/-- The squared error that a step adds to a group. -/
def cost : ℕ ⊕ ℕ ⊕ Unit → Cfg X Y M C n T → Op X Y M C n T → ℝ
  | .inl k, c, .round inp => 4 * nn (hit ht c inp k)
  | .inr (.inl r), c, .close Z => if c.closes = r then
      2 * 𝔼 H', compressed (c.ψ · H') fun _ Γ => ∃ x ∈ Z \ c.cl, Γ x ≠ none else 0
  | _, _, _ => 0
variable {ht p} {c : Cfg X Y M C n T}
theorem compressed_nonneg {W : Type} [Fintype W] (ψ : (X → Y) → W → ℂ) (E) : 0 ≤ compressed ψ E :=
  (compressed_eq ψ E).symm ▸ sq_nonneg _
theorem cost_nonneg (γ) (c : Cfg X Y M C n T) (o) : 0 ≤ cost ht γ c o := by
  unfold cost
  split
  · exact mul_nonneg (by norm_num) (nn_nonneg _)
  · split_ifs
    exacts [mul_nonneg (by norm_num) (expect_nonneg fun _ _ => compressed_nonneg _ _), le_rfl]
  · exact le_rfl
theorem Inv.den (i : Inv p c) (small : 4 * T * p ≤ 1) : 0 < 1 - T * (p - c.coined) ∧ 1 - T * (p - c.coined) ≤ 1 := by
  have a := mul_nonneg (Nat.cast_nonneg (α := ℝ) T) i.lo
  have b := mul_nonneg (Nat.cast_nonneg (α := ℝ) T) (sub_nonneg.2 i.hi)
  constructor <;> nlinarith
theorem Inv.le_pot (i : Inv p c) (small : 4 * T * p ≤ 1) (y) : nn y ≤ pot p c y := by
  have := le_div_self (add_nonneg (nn_nonneg y) (mul_nonneg zero_le_three (nn_nonneg c.ψ))) (i.den small).1 (i.den small).2
  unfold pot; linarith
theorem pot_quiet {o : Op X Y M C n T} (h : ∀ e, (c.next o e).coined = c.coined) (y) :
    ∑ e, pot p (c.next o e) (c.carry o e y + 0) = pot p c y := by
  simp only [pot, h, add_zero, sum_sub_distrib, ← sum_div, sum_add_distrib, ← mul_sum, Cfg.carry_iso, Cfg.next_iso]

variable {D N₁ N : ℕ} {y₁ y₂ : ℕ → Fam X Y (St Y M n T)} {y₃ : Fam X Y (St Y M n T)}
theorem node_step {o : Op X Y M C n T} {ht' : o.Out → ℕ → ℕ} (h : Rise ht N₁ c o ht') (small : 4 * T * p ≤ 1) (i : Inv p c)
    (s : Split ht N₁ N c y₁ y₂ y₃) (call : ∀ a, o = .call a → a ∈ c.cl)
    (cl : ∀ Z, o = .close Z → c.closes < N) (i' : ∀ e, Inv p (c.next o e)) :
    ∃ (z₁ z₂ : o.Out → ℕ → Fam X Y (St Y M n T)) (z₃ : o.Out → Fam X Y (St Y M n T)),
      (∀ e, Split (ht' e) N₁ N (c.next o e) (z₁ e) (z₂ e) (z₃ e)) ∧
      (∀ k, ∑ e, nn (z₁ e k) ≤ nn (y₁ k) + cost ht (.inl k) c o) ∧
      (∀ r, ∑ e, nn (z₂ e r) ≤ nn (y₂ r) + cost ht (.inr (.inl r)) c o) ∧
      ∑ e, pot p (c.next o e) (z₃ e) ≤ pot p c y₃ ∧
      ∀ e, z₃ e = c.carry o e y₃ + 0 ∨ z₃ e = c.carry o e y₃ + (c.carry o e c.ψ - (c.next o e).ψ) := by
  have z : ∀ γ y, ∑ e, nn (c.carry o e y + 0) ≤ nn y + cost ht γ c o := fun γ y => by
    simp only [add_zero, Cfg.carry_iso]; exact le_add_of_nonneg_right (cost_nonneg ..)
  have quiet : (∀ e, (c.next o e).cl = c.cl) → ¬ o.IsRound → (∀ e, (c.next o e).coined = c.coined) → _ := fun a b k =>
    (⟨_, _, _, fun e => s.next (h.mono e) (ε₁ := fun _ => 0) (ε₂ := fun _ => 0) (ε₃ := 0) (by
      rw [Cfg.carry_same _ _ _ (a e), sum_const_zero, sum_const_zero, add_zero, add_zero, sub_eq_zero]
      exact funext fun H => funext fun H' => kraus_congr e _ (fun r => (b r).elim) fun x m => if_pos (call x m))
      (fun _ _ _ _ z => absurd rfl z) (fun _ _ => rfl) fun _ _ _ _ => rfl, fun _ => z _ _, fun _ => z _ _,
      (pot_quiet k _).le, fun _ => .inl rfl⟩ : ∃ (z₁ z₂ : o.Out → ℕ → Fam X Y (St Y M n T)) (z₃ : o.Out → Fam X Y (St Y M n T)),
      (∀ e, Split (ht' e) N₁ N (c.next o e) (z₁ e) (z₂ e) (z₃ e)) ∧
      (∀ k, ∑ e, nn (z₁ e k) ≤ nn (y₁ k) + cost ht (.inl k) c o) ∧
      (∀ r, ∑ e, nn (z₂ e r) ≤ nn (y₂ r) + cost ht (.inr (.inl r)) c o) ∧
      ∑ e, pot p (c.next o e) (z₃ e) ≤ pot p c y₃ ∧
      ∀ e, z₃ e = c.carry o e y₃ + 0 ∨ z₃ e = c.carry o e y₃ + (c.carry o e c.ψ - (c.next o e).ψ))
  cases o with
  | round inp =>
    refine ⟨_, _, _, fun e => s.next (h.mono e) (ε₁ := err ht c inp e) (ε₂ := fun _ => 0) (ε₃ := 0)
      (by rw [err_sum (fun H H' w a b => (h.hit H H' w a b).1) i.rel, sum_const_zero, add_zero, add_zero]) (fun k H H' w a => ?_) (fun _ _ => rfl)
      fun _ _ _ _ => rfl, err_cost s, fun _ => z _ _, (pot_quiet (fun _ => rfl) _).le, fun _ => .inl rfl⟩
    obtain ⟨-, -, w', a', b, rfl, l⟩ := err_ne a
    exact (h.hit H H' w' a' b).2 e _ l
  | close Z =>
    refine ⟨_, _, _, fun e => s.next (h.mono e) (ε₁ := fun _ => 0) (ε₃ := 0)
      (ε₂ := fun r => if c.closes = r then sw (Z \ c.cl) c.ψ - c.ψ else 0) ?_ (fun _ _ _ _ z => absurd rfl z)
      (fun r (le : c.closes + 1 ≤ r) => if_neg (by omega)) fun _ _ _ _ => rfl, fun _ => z _ _, fun r => ?_,
      (pot_quiet (fun _ => rfl) _).le, fun _ => .inl rfl⟩
    · rw [sum_const_zero, sum_ite_eq, if_pos (mem_range.2 (cl Z rfl)), zero_add, add_zero, ← union_sdiff_left]; rfl
    · by_cases k : c.closes = r
      · simp only [cost, if_pos k, s.late r k.le, map_zero, zero_add, nn_zero]
        exact ((Fintype.sum_unique (ι := Unit) _).trans (close_uncoined sdiff_disjoint i.ind)).le
      · simp only [if_neg k]; exact z _ _
  | coin E μ Z b b0 le =>
    let o : Op X Y M C n T := .coin E μ Z b b0 le
    refine ⟨_, _, _, fun e => s.next (h.mono e) (ε₁ := fun _ => 0) (ε₂ := fun _ => 0) (ε₃ := c.carry o e c.ψ - (c.next o e).ψ)
      (by simp [o]) (fun _ _ _ _ z => absurd rfl z) (fun _ _ => rfl) fun H H' G k => by
        show c.carry o e c.ψ H H' - (c.next o e).ψ H H' = c.carry o e c.ψ H G - (c.next o e).ψ H G
        rw [c.carry_ind o e i.ind H H' G k, (i' e).ind H H' G k], fun _ => z _ _, fun _ => z _ _, ?_,
      fun _ => .inr rfl⟩
    show ∑ e : o.Out, pot p (c.next o e) (c.carry o e y₃ + (c.carry o e c.ψ - (c.next o e).ψ)) ≤ pot p c y₃
    have e1 : ∀ e : E, c.carry o e y₃ + (c.carry o e c.ψ - (c.next o e).ψ) = (√(μ.p e) : ℂ) •
        (sw ((c.cl ∪ Z e) \ c.cl) y₃ + (sw ((c.cl ∪ Z e) \ c.cl) c.ψ - c.ψ)) := fun e => by
      rw [smul_add, smul_sub]; rfl
    have a := close_coined μ (U := c.cl) (Z := fun e => (c.cl ∪ Z e) \ c.cl) (fun _ => sdiff_disjoint) b0 (T := T)
      (fun x => le_trans (sum_le_sum fun e _ => by
        by_cases m : x ∈ (c.cl ∪ Z e) \ c.cl
        · rw [if_pos m, if_pos ((mem_union.1 (mem_sdiff.1 m).1).resolve_left (mem_sdiff.1 m).2)]
        · rw [if_neg m]; split_ifs; exacts [μ.nonneg e, le_rfl]) (le x)) s.ind i.ind fun b z =>
      (i.small b.1 b.2 fun a => z (by rw [avec, show amp _ _ _ = 0 from a, zero_div])).trans (Nat.lt_succ_iff.1 b.2.1.1.2)
    have k : ∀ e, (c.next o e).coined = c.coined + b := fun _ => rfl
    simp only [pot, k, sum_sub_distrib, ← sum_div, sum_add_distrib, ← mul_sum, Cfg.next_iso]
    rw [sum_congr rfl fun e _ => (congrArg nn (e1 e)).trans (nn_smul (μ.nonneg e) _)]
    refine sub_le_sub_right ?_ _
    have d1 := (i.den small).1
    have τ := mul_nonneg (Nat.cast_nonneg (α := ℝ) T) b0
    have σ := mul_nonneg (Nat.cast_nonneg (α := ℝ) T) (sub_nonneg.2 i.hi)
    have u := add_nonneg (nn_nonneg y₃) (mul_nonneg zero_le_three (nn_nonneg c.ψ))
    rw [div_le_div_iff₀ (by linarith) d1]
    refine (mul_le_mul_of_nonneg_right (add_le_add a le_rfl) d1.le).trans ?_
    nlinarith [mul_nonneg (mul_nonneg τ σ) u]
  | _ => exact quiet (fun _ => rfl) id fun _ => rfl
end potentials

variable [Inhabited M] [Inhabited C]
variable (P : Prog X Y M C n T) {D N : ℕ} {p : ℝ}
theorem leaves_expect {ι : Type} [Fintype ι] (g : ι → Cfg X Y M C n T → ℝ) :
    𝔼 i, P.leaves (g i) = P.leaves fun c => 𝔼 i, g i c := by
  simpa [Prog.leaves] using (P.sum_expect (fun _ _ _ => 0) g .start).symm
theorem nodes_expect {ι : Type} [Fintype ι] (f : ι → Cfg X Y M C n T → Op X Y M C n T → ℝ) :
    𝔼 i, P.nodes (f i) = P.nodes fun c o => 𝔼 i, f i c o := by
  simpa [Prog.nodes] using (P.sum_expect f (fun _ _ => 0) .start).symm
theorem nn_start : nn (Cfg.start : Cfg X Y M C n T).ψ = 1 := by
  simp [nn, nm_sq, Cfg.start, apply_ite (‖·‖ ^ 2)]

theorem costs_le (ht : Cfg X Y M C n T → ℕ → ℕ) (N₁ : ℕ) (p0 : 0 ≤ p) (small : 4 * T * p ≤ 1) :
    ∑ γ ∈ (range N₁).disjSum ((range N).disjSum (univ : Finset Unit)),
      √(Sum.elim (fun _ => nn (0 : Fam X Y (St Y M n T))) (Sum.elim (fun _ => nn (0 : Fam X Y (St Y M n T)))
        fun _ => pot p (Cfg.start : Cfg X Y M C n T) 0) γ + P.sum (fun c => cost (ht c) γ c) (fun _ => 0) .start)
      ≤ 2 * √(N₁ * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p) := by
  simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, nn_zero, zero_add, add_assoc, Fintype.sum_unique]
  refine add_le_add ?_ (add_le_add (sum_le_sum fun r _ => Real.sqrt_le_sqrt (le_of_eq ?_)) ?_)
  · have n0 := fun k => P.sum_nonneg (fun c => cost_nonneg (ht := ht c) (.inl k) c) (fun _ => le_rfl) .start
    have a : ∑ k ∈ range N₁, P.sum (fun c => cost (ht c) (.inl k) c) (fun _ => 0) .start ≤ 4 * P.alpha := by
      rw [← P.sum_sum, Prog.alpha]
      simp only [nodes_expect]
      rw [Prog.nodes, ← P.sum_mul]
      refine P.sum_mono (fun c o => ?_) (by simp) _
      cases o with
      | round inp =>
        simp only [cost, ← mul_sum, nn, ← expect_sum_comm]
        refine mul_le_mul_of_nonneg_left (expect_le_expect fun H _ => expect_le_expect fun H' _ => ?_) (by norm_num)
        simp only [hit, cut_sq, wt]
        rw [sum_comm]
        refine sum_le_sum fun w _ => ?_
        by_cases k : (Op.round inp : Op X Y M C n T).Hits (c.cl \ c.rel) w
        · simp only [k, true_and, sum_ite_eq, if_true]; split_ifs <;> simp
        · simp [k]
      | _ =>
        simp only [cost, sum_const_zero]
        exact mul_nonneg (by norm_num) (expect_nonneg fun _ _ => expect_nonneg fun _ _ => wt_nonneg _ _)
    rw [show (2 : ℝ) = √4 by rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num, ← Real.sqrt_mul (by norm_num)]
    refine Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans ?_)
    simp only [Real.sq_sqrt (n0 _), card_range]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)
  · rw [Prog.beta, nodes_expect, Prog.nodes, ← P.sum_mul]
    congr 1
    · funext c o
      cases o <;> simp only [cost, expect_const_zero, mul_zero]
      split_ifs <;> simp
    · simp
  · have a : P.sum (fun c => cost (ht c) (.inr (.inr ())) c) (fun _ => 0) .start = 0 := by
      have := P.sum_mul (f := fun _ _ => 0) (g := fun _ => 0) 0 .start
      simp only [zero_mul] at this
      exact Eq.trans (by congr) this
    rw [a, add_zero, pot, nn_start, nn_zero, show (2 : ℝ) = √4 by rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num,
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) T) p0
    rw [sub_le_iff_le_add, show (Cfg.start : Cfg X Y M C n T).coined = 0 from rfl, sub_zero, div_le_iff₀ (by linarith)]
    nlinarith
/-- The height ht rises along the tree. -/
def Prog.Rises (ht : Cfg X Y M C n T → ℕ → ℕ) (N₁ : ℕ) : Prop := P.All (fun c o => Rise (ht c) N₁ c o fun e => ht (c.next o e)) .start
theorem rises_min (depth : P.Depth D) : ∃ ht, P.Rises ht (min D T) := by
  have r : ∀ {o : Op X Y M C n T} {S w}, o.Hits S w → ∃ inp, o = .round inp := fun {o _ _} a => by
    cases o <;> first | exact ⟨_, rfl⟩ | exact a.elim
  rcases le_total D T with k | k
  · rw [min_eq_left k]
    exact ⟨fun c _ => c.rounds, Prog.All.mono (fun c o d => ⟨fun e _ _ _ => c.rounds_le o e, fun _ _ _ _ a => by
      obtain ⟨inp, rfl⟩ := r a; exact ⟨d trivial, fun _ _ _ => Nat.lt_succ_self _⟩⟩) depth⟩
  · rw [min_eq_right k]
    exact ⟨fun _ a => a, Prog.All.mono (fun c o _ => ⟨fun _ _ _ a => a, fun _ _ w _ a => by
      obtain ⟨inp, rfl⟩ := r a
      have := hits_pos a
      have f : w.1 + wid (inp w.2.1) ≤ T := a.1
      exact ⟨by dsimp only; omega, fun _ _ a => a⟩⟩) depth⟩
theorem k3_height {ht : Cfg X Y M C n T → ℕ → ℕ} {N₁ : ℕ} (depth : P.Rises ht N₁) (legal : P.Legal)
    (closes : P.Closes N) (coined : P.Coined p) (p0 : 0 ≤ p) (small : 4 * T * p ≤ 1) :
    P.dist ≤ 2 * √(N₁ * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p) := by
  have i0 : Inv p (Cfg.start : Cfg X Y M C n T) := ⟨subset_rfl, fun _ _ _ _ => rfl, small_start, le_rfl, p0⟩
  have g := Prog.groups (g := fun c => nn (c.left - c.ψ)) ((range N₁).disjSum ((range N).disjSum univ))
    (fun c b => Inv p c ∧ ∃ y₁ y₂ y₃, Split (ht c) N₁ N c y₁ y₂ y₃ ∧
      b = Sum.elim (fun k => nn (y₁ k)) (Sum.elim (fun r => nn (y₂ r)) fun _ => pot p c y₃))
    (fun γ c => cost (ht c) γ c) (fun γ c => cost_nonneg γ c) (fun _ => nn_nonneg _) ?_ ?_ ?_ P .start _ (((legal.and depth).and closes).and coined)
    ⟨i0, fun _ => 0, fun _ => 0, 0, ⟨by simp only [sum_const_zero, add_zero]; exact sub_self _,
      fun _ _ _ _ z => absurd rfl z, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, rfl⟩
  · rw [Prog.dist]
    simp only [leaves_expect]
    exact le_trans g (costs_le P ht N₁ p0 small)
  · rintro c _ ⟨i, y₁, y₂, y₃, -, rfl⟩ (k | r | _) -
    exacts [nn_nonneg _, nn_nonneg _, (nn_nonneg _).trans (i.le_pot small _)]
  · rintro c _ ⟨i, y₁, y₂, y₃, s, rfl⟩
    have := nn_sum ((range N₁).disjSum ((range N).disjSum (univ : Finset Unit))) (Sum.elim y₁ (Sum.elim y₂ fun _ => y₃))
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique] at this ⊢
    rw [s.sum, add_assoc]
    exact this.trans (add_le_add le_rfl (add_le_add le_rfl (Real.sqrt_le_sqrt (i.le_pot small _))))
  · rintro c o _ ⟨⟨⟨l, d⟩, k⟩, m⟩ ⟨i, y₁, y₂, y₃, s, rfl⟩
    have i' : ∀ e, Inv p (c.next o e) := fun e => ⟨Cfg.next_rel e i.rel l.2, Cfg.next_ind e i.rel i.ind l.1,
      i.small.next o e, by cases o <;> first | exact i.lo | exact add_nonneg i.lo ‹_›, m e⟩
    obtain ⟨z₁, z₂, z₃, s', a₁, a₂, a₃, -⟩ := node_step d small i s l.1 k i'
    refine ⟨_, fun e => ⟨i' e, _, _, _, s' e, rfl⟩, ?_⟩
    rintro (k | r | _) -
    exacts [a₁ k, a₂ r, a₃.trans (le_add_of_nonneg_right (cost_nonneg ..))]

theorem k3_dist (legal : P.Legal) (depth : P.Depth D) (closes : P.Closes N) (coined : P.Coined p) (p0 : 0 ≤ p)
    (small : 4 * T * p ≤ 1) :
    P.dist ≤ 2 * √(min D T * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p) := by
  obtain ⟨ht, h⟩ := rises_min P depth
  exact k3_height P h legal closes coined p0 small
theorem pair_mean (F : (X → Y) → (X → Y) → ℝ) :
    (unif ((X → Y) × (X → Y))).mean (fun ω => F ω.1 ω.2) = 𝔼 H, 𝔼 H', F H H' := by
  rw [unif_mean, ← expect_product', univ_product_univ]
theorem leaves_merge (F : Cfg X Y M C n T → (X → Y) → ℝ) :
    𝔼 H, 𝔼 H', P.leaves (fun c => F c (merge c.cl H' H)) = 𝔼 H, P.leaves fun c => F c H := by
  simp only [leaves_expect, expect_merge]
theorem mass_one (H H' : X → Y) : P.leaves (fun c => nm (c.ψ H H') ^ 2) = 1 := by
  rw [← P.pr_true H H']; simp [Prog.pr, wt, nm_sq]
theorem k3_events (E : C → St Y M n T → (X → Y) → Prop) : Near (P.prL E) (P.prR E) P.dist := by
  have := near_of_dist (unif ((X → Y) × (X → Y))) (fun _ => P) (fun _ => .start) (fun ω c => c.left ω.1 ω.2)
    (fun ω c => c.ψ ω.1 ω.2) (fun ω c w => E c.lab w (merge c.cl ω.2 ω.1))
    ((pair_mean fun H H' => P.leaves fun c => nm (c.left H H') ^ 2).trans
      ((leaves_merge P fun c H => nm (c.ψ H H) ^ 2).trans (by simp [mass_one])))
    ((pair_mean fun H H' => P.leaves fun c => nm (c.ψ H H') ^ 2).trans (by simp [mass_one]))
  rw [show P.prL E = _ from ((pair_mean fun H H' => P.leaves fun c =>
      wt (fun w => E c.lab w (merge c.cl H' H)) (c.left H H')).trans
      (leaves_merge P fun c H => wt (fun w => E c.lab w H) (c.ψ H H))).symm,
    show P.prR E = _ from (pair_mean _).symm, show P.dist = _ from congrArg (√·) (pair_mean _).symm]
  exact this
theorem leaves_wt (H H' : X → Y) (E : Cfg X Y M C n T → St Y M n T → Prop) :
    0 ≤ P.leaves (fun c => wt (E c) (c.ψ H H')) ∧ P.leaves (fun c => wt (E c) (c.ψ H H')) ≤ 1 :=
  ⟨P.sum_nonneg (fun _ _ => le_rfl) (fun _ => wt_nonneg _ _) _, le_of_le_of_eq (P.sum_mono (fun _ _ => le_rfl)
    (fun _ => by rw [wt_eq]; exact pow_le_pow_left₀ (nm_nonneg _) (cut_le _ _) 2) _) (mass_one P H H')⟩
theorem prL_mem (E : C → St Y M n T → (X → Y) → Prop) : 0 ≤ P.prL E ∧ P.prL E ≤ 1 :=
  ⟨expect_nonneg fun H _ => (leaves_wt P H H _).1, expect_le univ_nonempty fun H _ => (leaves_wt P H H _).2⟩
theorem prR_mem (E : C → St Y M n T → (X → Y) → Prop) : 0 ≤ P.prR E ∧ P.prR E ≤ 1 :=
  ⟨expect_nonneg fun H _ => expect_nonneg fun H' _ => (leaves_wt P H H' _).1,
    expect_le univ_nonempty fun H _ => expect_le univ_nonempty fun H' _ => (leaves_wt P H H' _).2⟩
/-- The bound on probabilities is trivial when the coined term exceeds 1. -/
theorem near_of_small {N₁ : ℕ}
    (d : 4 * T * p ≤ 1 → P.dist ≤ 2 * √(N₁ * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p))
    (E : C → St Y M n T → (X → Y) → Prop) : Near (P.prL E) (P.prR E)
      (2 * √(N₁ * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p)) := by
  by_cases small : 4 * T * p ≤ 1
  · have d := d small
    exact ⟨(k3_events P E).1.trans d, (k3_events P E).2.trans d⟩
  · have a : 1 / 2 ≤ √(T * p) := Real.le_sqrt_of_sq_le (by linarith)
    have b : 1 ≤ 2 * √(N₁ * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p) := by
      have : 0 ≤ ∑ r ∈ range N, √(2 * P.beta r) := sum_nonneg fun _ _ => Real.sqrt_nonneg _
      linarith [Real.sqrt_nonneg (N₁ * P.alpha)]
    obtain ⟨l0, l1⟩ := prL_mem P E
    obtain ⟨r0, r1⟩ := prR_mem P E
    have := Real.sqrt_le_one.2 l1; have := Real.sqrt_le_one.2 r1
    have := Real.sqrt_nonneg (P.prL E); have := Real.sqrt_nonneg (P.prR E)
    exact ⟨(abs_le.2 ⟨by linarith, by linarith⟩).trans b, (abs_le.2 ⟨by linarith, by linarith⟩).trans b⟩
theorem k3 (legal : P.Legal) (depth : P.Depth D) (closes : P.Closes N) (coined : P.Coined p) (p0 : 0 ≤ p)
    (E : C → St Y M n T → (X → Y) → Prop) : Near (P.prL E) (P.prR E)
      (2 * √(min D T * P.alpha) + ∑ r ∈ range N, √(2 * P.beta r) + 2 * √(T * p)) :=
  near_of_small P (k3_dist P legal depth closes coined p0) E

end OracleKit
