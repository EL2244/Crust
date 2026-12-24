import Quantum.Proof.RangeDepthCountGen
/-! # The part of GenNear on databases with two equal first parts -/
noncomputable section
namespace Quantum.Deep.Count
open Classical Finset Matrix Function
variable {B C Y U A V : Type} [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A] [Fintype V]

omit [Fintype C] in
theorem norm_sum_sq (S T : Finset C) (f : C → ℂ) {n : ℕ} (hS : ∀ x ∈ T, f x ≠ 0 → x ∈ S) (hn : #S ≤ n) :
    ‖∑ x ∈ T, f x‖ ^ 2 ≤ n * ∑ x ∈ T, ‖f x‖ ^ 2 := by
  have e : ∑ x ∈ T, f x = ∑ x ∈ T ∩ S, f x :=
    (sum_subset inter_subset_left fun x hx h => by_contra fun e => h (mem_inter.2 ⟨hx, hS x hx e⟩)).symm
  rw [e]
  calc _ ≤ (∑ x ∈ T ∩ S, ‖f x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ #(T ∩ S) * ∑ x ∈ T ∩ S, ‖f x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul (by exact_mod_cast (card_le_card inter_subset_right).trans hn)
      (sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => by positivity) (by positivity) (by positivity)
theorem sum_filled (x : C) (G : DB C V → ℝ) : ∑ D, (if D x = none then 0 else G D) =
    ∑ D, if D x = none then ∑ y, G (update D x (some y)) else 0 := by
  rw [← sum_filter, ← sum_product' (f := fun D y => G (update D x (some y)))]
  simp only [← ite_not (_ = none)]
  rw [← sum_filter]
  refine (sum_bij (fun p _ => update p.1 x (some p.2)) (fun p _ => by simp) (fun p hp p' hp' e => ?_) (fun D hD => ?_)
    fun _ _ => rfl).symm
  · have h := (mem_filter.1 (mem_product.1 hp).1).2
    have h' := (mem_filter.1 (mem_product.1 hp').1).2
    refine Prod.ext (funext fun c => ?_) (by simpa using congrFun e x)
    by_cases hc : c = x
    · rw [hc, h, h']
    · simpa [hc] using congrFun e c
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hD).2
    exact ⟨(update D x none, y), by simp, by simp [← hy]⟩
variable {T : B → Finset C} {m k s : ℕ} {b : B} {a : C → Y → A}
omit [Fintype B] [Fintype V] in
theorem count_update {E : DB C V} {x : C} (hx : x ∈ T b) (o : Option V) :
    #{c | c ∉ T b ∧ update E x o c ≠ none} = #{c | c ∉ T b ∧ E c ≠ none} := by
  congr 1; ext c
  by_cases hc : c = x
  · subst hc; simp [hx]
  · simp [hc]
omit [Fintype B] [Fintype Y] [Fintype U] in
/-- At most two removals make a database good that is not good. -/
theorem two_parents (E : DB C (Y × U)) : ∃ S : Finset C, #S ≤ 2 ∧
    ∀ x ∈ T b, ¬ Good T m (b, E) → Good T m (b, update E x none) → x ∈ S := by
  by_cases h : Apart E
  · exact ⟨∅, by simp, fun x hx n g => absurd ⟨h, (count_update hx none).symm.trans_le g.2⟩ n⟩
  · simp only [Apart, not_forall] at h
    obtain ⟨x, x', p, p', hx, hx', e, ne⟩ := h
    refine ⟨{x, x'}, card_le_two, fun z _ _ g => by_contra fun hz => ne (g.1 x x' p p' ?_ ?_ e)⟩
    · show update E z none x = some p
      rwa [update_of_ne (by rintro rfl; simp at hz)]
    · show update E z none x' = some p'
      rwa [update_of_ne (by rintro rfl; simp at hz)]
omit [Fintype B] [Fintype U] [Fintype A] in
/-- At most s new values meet a held one. -/
theorem few_children {D : DB C Y} {Γ : A → U} {x : C} (hx : x ∈ T b) (hk : #(T b) ≤ k) (hs : m + k ≤ s)
    (g : Good T m (b, lift a D Γ)) : #{y | ¬ Good T m (b, lift a (update D x (some y)) Γ)} ≤ s := by
  have h1 : #{y | ¬ Good T m (b, lift a (update D x (some y)) Γ)} ≤ #{y | ∃ c, D c = some y} := by
    refine card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, by_contra fun n => (mem_filter.1 hy).2 ?_⟩
    rw [lift_update]
    refine ⟨fun z z' q q' hz hz' e => ?_, (count_update hx _).trans_le g.2⟩
    have key {z z' : C} {q q' : Y × U} (hz : update (lift a D Γ) x (Option.map (fun u => (u, Γ (a x u))) (some y)) z = some q)
        (hz' : update (lift a D Γ) x (Option.map (fun u => (u, Γ (a x u))) (some y)) z' = some q') (e : q.1 = q'.1)
        (h : z = x) (h' : z' ≠ x) : False := by
      subst h
      rw [update_self] at hz; rw [update_of_ne h'] at hz'
      obtain rfl := Option.some.inj hz
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hz'
      exact n ⟨z', by rw [hu]; exact congrArg some e.symm⟩
    by_cases h : z = x <;> by_cases h' : z' = x
    · rw [h, h']
    · exact (key hz hz' e h h').elim
    · exact (key hz' hz e.symm h' h).elim
    · exact g.1 z z' q q' ((update_of_ne h _ _).symm.trans hz) ((update_of_ne h' _ _).symm.trans hz') e
  have h2 : #{y | ∃ c, D c = some y} ≤ #{c | D c ≠ none} := by
    refine card_le_card_of_injOn (fun y => if h : ∃ c, D c = some y then h.choose else x) (fun y hy => ?_)
      fun y hy y' hy' e => ?_
    · have h := (mem_filter.1 hy).2
      simp [h, h.choose_spec]
    · have h := (mem_filter.1 hy).2
      have h' := (mem_filter.1 hy').2
      simp only [h, h', dif_pos] at e
      exact Option.some.inj (h.choose_spec.symm.trans (e ▸ h'.choose_spec))
  have h3 : #{c | D c ≠ none} ≤ #{c | c ∉ T b ∧ lift a D Γ c ≠ none} + #(T b) := by
    refine le_trans (card_le_card fun c hc => ?_) (card_union_le _ _)
    by_cases h : c ∈ T b
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, mt (lift_none D Γ c).1 (mem_filter.1 hc).2⟩)
  have h4 := g.2
  dsimp only at h4
  omega
variable {ω : Ideal B C Y U → ℂ}
omit [Fintype B] in
theorem left_cell [Nonempty U] (ha : Addr a) (hω : On (Good T m) ω) {x : C} (hx : x ∈ T b) (hk : #(T b) ≤ k) (hs : m + k ≤ s) :
    ∑ D, ∑ Γ, ‖left a T m ω b D Γ x‖ ^ 2 ≤ s / Fintype.card Y * ∑ E, ‖ω (b, E)‖ ^ 2 := by
  rw [← lift_sum ha (fun E => ‖ω (b, E)‖ ^ 2) fun E h => (hω (b, E) fun e => h (by simp [e])).1, sum_comm,
    sum_comm (s := univ) (t := univ) (f := fun D Γ => wt U A D ^ 2 * ‖ω (b, lift a D Γ)‖ ^ 2), mul_sum]
  refine sum_le_sum fun Γ _ => ?_
  let G (D : DB C Y) : ℝ := if Good T m (b, lift a D Γ) then 0 else (Fintype.card Y : ℝ)⁻¹ *
    (wt U A (update D x none) ^ 2 * ‖ω (b, lift a (update D x none) Γ)‖ ^ 2)
  have e (D : DB C Y) : ‖left a T m ω b D Γ x‖ ^ 2 = if D x = none then 0 else G D := by
    unfold left
    by_cases h : D x = none
    · simp [h]
    · by_cases g : Good T m (b, lift a D Γ)
      · simp [G, h, g]
      · simp [G, h, g, mul_pow, tt_sq]
  simp only [e]
  rw [sum_filled, mul_sum]
  refine sum_le_sum fun D _ => ?_
  split_ifs with h
  · have e0 : update D x none = D := by rw [← h, update_eq_self]
    simp only [G, update_idem, e0]
    by_cases h0 : ω (b, lift a D Γ) = 0
    · simp [h0]
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast few_children hx hk hs (hω _ h0)) (by positivity)
  · positivity
omit [Fintype B] in
theorem left_le [Nonempty U] (ha : Addr a) (hω : On (Good T m) ω) (hk : #(T b) ≤ k) (hs : m + k ≤ s) :
    ∑ D, ∑ Γ, ‖∑ x ∈ T b, left a T m ω b D Γ x‖ ^ 2 ≤ 2 * k * s / Fintype.card Y * ∑ E, ‖ω (b, E)‖ ^ 2 := by
  calc _ ≤ ∑ D, ∑ Γ, ((2 : ℕ) : ℝ) * ∑ x ∈ T b, ‖left a T m ω b D Γ x‖ ^ 2 := by
        refine sum_le_sum fun D _ => sum_le_sum fun Γ _ => ?_
        obtain ⟨S, h2, hS⟩ := two_parents (T := T) (m := m) (b := b) (lift a D Γ)
        refine norm_sum_sq S _ _ (fun x hx e => ?_) h2
        unfold left at e
        split_ifs at e with h
        · refine hS x hx h.2 (hω _ fun e0 => e ?_)
          rw [lift_update, Option.map_none, e0, mul_zero, mul_zero]
        · exact absurd rfl e
    _ = 2 * ∑ x ∈ T b, ∑ D, ∑ Γ, ‖left a T m ω b D Γ x‖ ^ 2 := by
        simp only [← mul_sum, Nat.cast_ofNat]
        rw [sum_congr rfl fun D _ => sum_comm, sum_comm]
    _ ≤ 2 * (k * (s / Fintype.card Y * ∑ E, ‖ω (b, E)‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x hx => left_cell ha hω hx hk hs).trans ?_) zero_le_two
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    _ = _ := by ring
end Quantum.Deep.Count
