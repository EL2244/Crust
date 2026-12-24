import LowerBounds.Reject.Statement
/-! # Refusals do not name cheaters

Lay arcs of lengths `1 - a_i` end to end on a circle of length 1; they cover it. Here one party `k` is drawn with chance
in proportion to its refusal chance and forced to refuse, and the others' flags are drawn alone with corrected
chances. This gives flags with the honest pass chances and no attempt in which all pass. The coalition `B - h` that
sees `h`'s flag first draws the rest given that flag, so the flags have this one distribution in every world, and a
test on flags alone cannot tell the worlds apart. -/
noncomputable section
namespace LowerBounds.Reject
open Classical Finset

section flags
variable {B : Type} [Fintype B] [DecidableEq B]

/-- Flags with the honest pass chances `a` and no attempt in which all pass. -/
structure Blocking (a : B → ℝ) (w : (B → Bool) → ℝ) : Prop where
  dist : IsDist w
  marg : ∀ i, ∑ x, (if x i = true then w x else 0) = a i
  noAll : w (fun _ => true) = 0

theorem sum_prod_pi (g : B → Bool → ℝ) : ∑ x : B → Bool, ∏ k, g k (x k) = ∏ k, ∑ b, g k b := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem marg_prod (g : B → Bool → ℝ) (hg : ∀ k, ∑ b, g k b = 1) (i : B) :
    ∑ x : B → Bool, (if x i = true then ∏ k, g k (x k) else 0) = g i true := by
  have h1 : ∀ x : B → Bool, (if x i = true then ∏ k, g k (x k) else 0)
      = ∏ k, (g k (x k) * (if k = i then (if x k = true then 1 else 0) else 1)) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i]
    simp
  simp_rw [h1]
  rw [sum_prod_pi (fun k b => g k b * (if k = i then (if b = true then 1 else 0) else 1))]
  rw [Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    simp only [hk, if_false, mul_one]
    exact hg k
  · simp

theorem blocking_necessary (a : B → ℝ) (w : (B → Bool) → ℝ) (h : Blocking a w) : 1 ≤ ∑ i, (1 - a i) := by
  have hrej : ∀ i, 1 - a i = ∑ x, (if x i = true then 0 else w x) := by
    intro i
    rw [← h.marg i, ← h.dist.2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  simp_rw [hrej]
  rw [Finset.sum_comm, ← h.dist.2]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x = fun _ => true
  · subst hx; simp [h.noAll]
  · obtain ⟨j, hj⟩ : ∃ j, x j ≠ true := by
      by_contra hc; push Not at hc; exact hx (funext hc)
    have hle := Finset.single_le_sum (f := fun i => if x i = true then (0:ℝ) else w x)
      (fun i _ => by have := h.dist.1 x; split_ifs <;> simp [this]) (Finset.mem_univ j)
    simpa [hj] using hle

theorem blocking_exists (a : B → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1)
    (hs : 1 ≤ ∑ i, (1 - a i)) : ∃ w, Blocking a w := by
  set R := ∑ i, (1 - a i) with hR
  have hRpos : 0 < R := by linarith
  let p : B → ℝ := fun i => (1 - a i) / R
  have hp0 : ∀ i, 0 ≤ p i := fun i => div_nonneg (by linarith [h1 i]) hRpos.le
  have hpr : ∀ i, p i ≤ 1 - a i := fun i => div_le_self (by linarith [h1 i]) hs
  have hps : ∑ i, p i = 1 := by
    simp only [p]; rw [← Finset.sum_div, ← hR, div_self hRpos.ne']
  let s : B → ℝ := fun i => a i / (1 - p i)
  have hs0 : ∀ i, 0 ≤ s i := fun i => div_nonneg (h0 i) (by linarith [hpr i, h0 i])
  have hs1 : ∀ i, s i ≤ 1 := fun i =>
    div_le_one_of_le₀ (by linarith [hpr i]) (by linarith [hpr i, h0 i])
  have hsa : ∀ i, (1 - p i) * s i = a i := by
    intro i
    by_cases hz : 1 - p i = 0
    · have : a i = 0 := by linarith [hpr i, h0 i]
      rw [hz, this]; simp
    · simp only [s]; field_simp
  let g : B → B → Bool → ℝ := fun j k b => coin (if k = j then 0 else s k) b
  have hg1 : ∀ j k, ∑ b, g j k b = 1 := by intro j k; simp [g, coin]
  have hg0 : ∀ j k b, 0 ≤ g j k b := by
    intro j k b
    have := hs0 k; have := hs1 k
    simp only [g, coin]; split_ifs <;> linarith
  refine ⟨fun x => ∑ j, p j * ∏ k, g j k (x k), ⟨fun x => ?_, ?_⟩, fun i => ?_, ?_⟩
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hp0 j) (Finset.prod_nonneg fun k _ => hg0 j k _)
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_prod_pi, hg1]
    simpa using hps
  · have : ∀ x : B → Bool, (if x i = true then ∑ j, p j * ∏ k, g j k (x k) else 0)
        = ∑ j, p j * (if x i = true then ∏ k, g j k (x k) else 0) := by
      intro x; split_ifs <;> simp
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, marg_prod _ (hg1 _)]
    have h2 : ∀ j, p j * g j i true = p j * s i - (if j = i then p i * s i else 0) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [g, coin]
      · have : ¬ i = j := fun h => hj h.symm
        simp [g, coin, hj, this]
    simp_rw [h2]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hps, Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, if_true]
    linarith [hsa i]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, coin]), mul_zero]

theorem rushing_realises (a : B → ℝ) (w : (B → Bool) → ℝ) (hw : IsDist w) (h : B)
    (hm : ∑ x, (if x h = true then w x else 0) = a h) :
    ∃ K, IsRushing h K ∧ oneAttempt a h K = w := by
  have hmb : ∀ b, ∑ x, (if x h = b then w x else 0) = coin (a h) b := by
    intro b
    cases b
    · simp only [coin, Bool.false_eq_true, if_false]
      rw [← hm, ← hw.2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases x h <;> simp
    · simpa [coin] using hm
  have hnn : ∀ b x, 0 ≤ (if x h = b then w x else 0) := by
    intro b x; split_ifs; exacts [hw.1 x, le_rfl]
  have hc0 : ∀ b, 0 ≤ coin (a h) b := fun b => hmb b ▸ Finset.sum_nonneg fun x _ => hnn b x
  have hzero : ∀ b, coin (a h) b = 0 → ∀ x, (if x h = b then w x else 0) = 0 := by
    intro b hb x
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnn b x)).1 ((hmb b).trans hb) x
      (Finset.mem_univ x)
  refine ⟨fun b x => if coin (a h) b = 0 then (if x = fun _ => b then 1 else 0)
    else (if x h = b then w x else 0) / coin (a h) b, fun b => ⟨⟨fun x => ?_, ?_⟩, fun x hx => ?_⟩, ?_⟩
  · dsimp only
    split_ifs <;> first | positivity | exact div_nonneg (hw.1 x) (hc0 b) | simp
  · by_cases hb : coin (a h) b = 0
    · simp [hb]
    · simp only [hb, if_false]
      rw [← Finset.sum_div, hmb b, div_self hb]
  · by_cases hb : coin (a h) b = 0
    · simp only [hb, if_true] at hx
      by_cases hx' : x = fun _ => b
      · rw [hx']
      · simp [hx'] at hx
    · simp only [hb, if_false] at hx
      by_contra hne
      simp [hne] at hx
  · funext x
    have : ∀ b, coin (a h) b * (if coin (a h) b = 0 then (if x = fun _ => b then (1:ℝ) else 0)
        else (if x h = b then w x else 0) / coin (a h) b) = (if x h = b then w x else 0) := by
      intro b
      by_cases hb : coin (a h) b = 0
      · rw [hzero b hb x, hb, zero_mul]
      · simp only [hb, if_false]; field_simp
    simp only [oneAttempt, this]
    cases x h <;> simp

end flags

section tester
variable {B O : Type} [Fintype B] [DecidableEq B] [Fintype O] [DecidableEq O]

theorem world_isDist (a : B → ℝ) (o : O → ℝ) (h : B) (K : Bool → (B → Bool) → ℝ) (n : ℕ)
    (hw : IsDist (oneAttempt a h K)) (o0 : ∀ j, 0 ≤ o j) (o1 : ∀ j, o j ≤ 1) :
    IsDist (world a o h K n) := by
  refine ⟨fun x => Finset.prod_nonneg fun t _ => mul_nonneg (hw.1 _)
    (Finset.prod_nonneg fun j _ => ?_), ?_⟩
  · have := o0 j; have := o1 j; unfold coin; split_ifs <;> linarith
  · have key : ∑ y : (B → Bool) × (O → Bool),
        oneAttempt a h K y.1 * ∏ j, coin (o j) (y.2 j) = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, sum_prod_pi (fun j b => coin (o j) b)]
      have : ∀ j, ∑ b, coin (o j) b = 1 := by intro j; simp [coin]
      simp_rw [this]
      simpa using hw.2
    have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset ((B → Bool) × (O → Bool))))
      (fun _ y => oneAttempt a h K y.1 * ∏ j, coin (o j) (y.2 j))
    simp only [key, Finset.prod_const_one, Fintype.piFinset_univ] at this
    exact this.symm

theorem named_average [Nonempty B] {n : ℕ} (W : Flags B O n → ℝ) (hW : ∀ x, 0 ≤ W x)
    (test : Flags B O n → Option (B ⊕ O) → ℝ) (ht : IsTest test) :
    ∃ h : B, named W test (fun _ => True) / Fintype.card B ≤ named W test (honestIn h) := by
  have hc : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ _h : B, named W test (fun _ => True) / Fintype.card B
      ≤ ∑ h : B, named W test (honestIn h) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
    unfold named
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hW x)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    have hnn : ∀ h ∈ (Finset.univ : Finset B),
        0 ≤ (if honestIn h s then test x (some s) else 0) := by
      intro h _; split_ifs; exacts [(ht x).1 _, le_rfl]
    obtain ⟨h, hh⟩ : ∃ h : B, honestIn h s := by
      cases s with
      | inl i => exact ⟨i, rfl⟩
      | inr j => exact ⟨Classical.arbitrary B, trivial⟩
    have := Finset.single_le_sum hnn (Finset.mem_univ h)
    simpa [hh] using this
  obtain ⟨h, _, hh⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨h, hh⟩

end tester

theorem refusalsDoNotName_holds : RefusalsDoNotName := by
  intro B O _ _ _ _ a o ha ho hs
  obtain ⟨w, hw⟩ := blocking_exists a (fun i => (ha i).1) (fun i => (ha i).2) hs
  choose K hK hKw using fun h => rushing_realises a w hw.dist h (hw.marg h)
  have heq : ∀ n h h', world a o h (K h) n = world a o h' (K h') n := by
    intro n h h'; funext x; simp only [world, hKw]
  have hdist : ∀ n h, IsDist (world a o h (K h) n) := fun n h =>
    world_isDist a o h (K h) n (by rw [hKw]; exact hw.dist) (fun j => (ho j).1) (fun j => (ho j).2)
  refine ⟨K, hK, fun n => ⟨fun h x hx t => ?_, heq n, fun test ht h₀ => ?_⟩⟩
  · by_contra hc
    push Not at hc
    have hall : (x t).1 = fun _ => true := funext fun i => by simpa using hc i
    apply hx
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    rw [hKw, hall, hw.noAll, zero_mul]
  · have : Nonempty B := ⟨h₀⟩
    obtain ⟨h, hh⟩ := named_average _ (hdist n h₀).1 test ht
    rw [heq n h₀ h] at hh ⊢
    exact ⟨h, hh⟩

theorem blockingNeedsRates_holds : BlockingNeedsRates := by
  intro B _ _ a w hw hm h0
  exact blocking_necessary a w ⟨hw, hm, h0⟩

end LowerBounds.Reject
