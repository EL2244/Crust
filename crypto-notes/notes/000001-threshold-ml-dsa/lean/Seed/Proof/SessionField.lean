import Seed.Proof.SessionUnique
/-! # Each passing field of derived keys gives the true point -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

variable (z σ) in
/-- The keys that parties derive from the record that π sets. -/
def derivedKeys (π : Pr) : Finset (V × F × F × K) := (univ ×ˢ (p.committee (w.attempt π)).biUnion fun j =>
  (placesOf (σ.run π) (recordOf σ π) j).image (j, ·)).image fun y : V × F × F => (y.1, y.2.1, y.2.2,
    derived z (σ.run π) y.1 y.2.1 y.2.2 ((((σ.mem π).files y.2.2).bind (· y.2.1)).map (·.1)))
theorem card_derivedKeys (hw : w.Ok N B ε η) (π : Pr) : #(derivedKeys z σ π) ≤ Fintype.card V * N ^ 2 := by
  have hN := (hw.setup.2.1 (w.attempt π)).2.1
  refine card_image_le.trans ?_
  rw [card_product, card_univ, sq]
  refine Nat.mul_le_mul_left _ ((card_biUnion_le_card_mul _ _ N fun j hj => card_image_le.trans ?_).trans
    (Nat.mul_le_mul_right _ hN))
  unfold placesOf
  split_ifs
  · exact (card_pos.2 ⟨j, hj⟩).trans_le hN
  · exact (card_le_card (filter_subset _ _)).trans hN
variable (rule) in
def HitField (z : w.Draws Y) (ys : List w.Call) : w.Call → Prop
  | .round π i => Ready rule z ys π i ∧ ∃ c ∈ derivedKeys z (after rule z ys) π,
      Falsely z (after rule z ys) ((after rule z ys).run π) (recordOf (after rule z ys) π) c.1 c.2.1 c.2.2.1 c.2.2.2
  | _ => False

theorem hit_of_field (hw : w.Ok N B ε η) (hf : Fit (after rule z xs)) (h : FalseField z (after rule z xs)) :
    ∃ x ys, x :: ys <:+ xs ∧ HitField rule z ys x := by
  obtain ⟨t, ht, v, j, hj, J, ⟨b1, b2, b3⟩, h4⟩ := h
  obtain ⟨D, zs, a1, a2, a3, a4, a5⟩ := fixed_true hw hf ht
  generalize t.run = r at a2 a3 a4 a5 b3 h4
  subst a5
  obtain ⟨l, hl, a7⟩ : ∃ l ∈ J, Falsely z (after rule z xs) r D v j l
      (derived z r v j l ((trueTable (after rule z xs) r D).capsule j l)) := by
    by_contra hn
    refine h4 ⟨D, (le_after a1).record _ _ a2, ?_⟩
    refine (through_congr (fun h hh => gives_true hw hj (b1 hh) (b3 h hh) fun e => hn ⟨h, hh, e⟩) 0).trans ?_
    by_cases hd : j ∈ dom (p := p) r.1 D.1
    · have e1 : J ⊆ {0} := b1.trans (if_pos hd).le
      have e2 : #J = 1 := b2.trans (if_pos hd)
      rw [eq_of_subset_of_card_le e1 (by simp [e2]), through_singleton]
      rfl
    · exact through_poly (poly_col v j) (b2.trans (if_neg hd)).ge 0
  obtain ⟨x, ys, c1, c2, c3⟩ := first_record a2
  obtain ⟨π, i, rfl, rfl, d1, d2, rfl⟩ := sets_record hw c2 c3
  have s1 := (List.suffix_cons _ _).trans c1
  have s2 := s1.trans a1
  have hr : Ready rule z ys π i := ⟨d1, d2, c2,
    (card_le_card (exposedIn_mono (le_after s1).exposed)).trans a3, hf.of_le (inv_after hw) (le_after s2)⟩
  exact ⟨_, ys, c1.trans a1, hr, (v, j, l, _), mem_image.2 ⟨(v, j, l), mem_product.2 ⟨mem_univ _,
    mem_biUnion.2 ⟨j, hj, mem_image.2 ⟨l, b1 hl, rfl⟩⟩⟩, rfl⟩,
    a7.congr (truth_stable (inv_after hw) (le_after s2) hf (hr.settled hw))⟩

theorem field_le (hw : w.Ok N B ε η) (real : Bool) (π : Pr) (i : Inbox p w.τ) (A : Finset (w.Draws Y))
    (hA : Tree.Whole (rep rule real) xs A) : (#{z ∈ A | HitField rule z xs (.round π i)} : ℝ≥0∞) ≤
      ∑ z ∈ A with Ready rule z xs π i, (Fintype.card V * N ^ 2 : ℕ) * ENNReal.ofReal ε := by
  let B (z : w.Draws Y) : Finset p.Coin := (derivedKeys z (after rule z xs) π).biUnion fun c =>
    {g | Spoils c.1 (z.pad ((after rule z xs).run π) c.1 c.2.1 c.2.2.1 c.2.2.2 - target (after rule z xs)
      ((after rule z xs).run π) (recordOf (after rule z xs) π) c.1 c.2.1 c.2.2.1) g}
  set M := ⌊ε * Fintype.card p.Coin⌋₊
  have := Tree.card_meets_on (fun z : w.Draws Y => coinOf (after rule z xs) π)
    (fun z g => shiftZ z (shiftBy (after rule z xs) π (g - coinOf (after rule z xs) π)))
    {z ∈ A | Ready rule z xs π i}
    (fun z hz g => by rw [(mem_filter.1 hz).2.after_eq hw, (mem_filter.1 hz).2.coin_eq hw, add_sub_cancel])
    (fun z hz g => by
      have h := (mem_filter.1 hz).2
      rw [h.after_eq hw, h.coin_eq hw, shiftZ_shiftZ hw (h.shape hw _)]
      refine (congrArg _ (coinShift_add.trans ?_)).trans shiftZ_zero
      rw [add_sub_cancel, sub_add_sub_cancel, sub_self]
      exact coinShift_zero)
    (fun z hz g => mem_filter.2 ⟨hA z (mem_filter.1 hz).1 _ ((mem_filter.1 hz).2.rep_eq hw _ real),
      (mem_filter.1 hz).2.shifted hw _⟩) B
    (fun z hz g => by
      have h := (mem_filter.1 hz).2
      simp only [B, h.after_eq hw, pad_shiftBy]
      refine biUnion_congr rfl fun c _ => filter_congr fun g' _ => ?_
      exact iff_of_eq (congrArg (fun y => Spoils c.1 (z.pad _ c.1 c.2.1 c.2.2.1 c.2.2.2 - y) g') (h.target_eq hw _ ..)))
    (fun _ => Fintype.card V * N ^ 2 * M) fun z _ => by
      refine (card_biUnion_le_card_mul _ _ M fun c _ => ?_).trans (Nat.mul_le_mul_right _ (card_derivedKeys hw π))
      generalize z.pad _ c.1 c.2.1 c.2.2.1 c.2.2.2 - target _ _ _ c.1 c.2.1 c.2.2.1 = y
      by_cases hy : y.1 = 0
      · exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun g _ e => e.2 hy)).trans_le (Nat.zero_le _)
      · refine Nat.le_floor (le_trans (Nat.cast_le.2 (card_le_card fun g hg => ?_))
          (card_le_of_universal (hw.setup.2.2 c.1) hy (-y.2)))
        exact mem_filter'.2 ⟨mem_univ _, eq_neg_of_add_eq_zero_right (mem_filter.1 hg).2.1⟩
  have hM : (M : ℝ≥0∞) ≤ ENNReal.ofReal ε * Fintype.card p.Coin := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card p.Coin), ← ENNReal.ofReal_mul hw.setup.1]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (mul_nonneg hw.setup.1 (Nat.cast_nonneg _)))
  refine (ENNReal.mul_le_mul_iff_left (c := Fintype.card p.Coin) (by exact_mod_cast Fintype.card_ne_zero)
    (by simp)).1 ?_
  have h1 : #{z ∈ A | HitField rule z xs (.round π i)} ≤
      #{z ∈ {z ∈ A | Ready rule z xs π i} | coinOf (after rule z xs) π ∈ B z} := card_le_card fun z hz => by
    obtain ⟨a1, a2, c, a3, a4⟩ := mem_filter.1 hz
    exact mem_filter'.2 ⟨mem_filter.2 ⟨a1, a2⟩, mem_biUnion.2 ⟨c, a3, mem_filter'.2 ⟨mem_univ _, a4⟩⟩⟩
  have h2 := (Nat.mul_le_mul_right (Fintype.card p.Coin) h1).trans (le_of_eq_of_le (by congr) this)
  refine (by exact_mod_cast h2 : _ ≤ ∑ z ∈ A with Ready rule z xs π i,
    ((Fintype.card V * N ^ 2 : ℕ) * M : ℝ≥0∞)).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun z _ => by rw [mul_assoc]; gcongr

theorem behind_ready (hw : w.Ok N B ε η) {π : Pr} {i : Inbox p w.τ} (h : Ready rule z xs π i) :
    #{ρ | ((after rule z (.round π i :: xs)).mem ρ).rank < 7} + 1 ≤ #{ρ | ((after rule z xs).mem ρ).rank < 7} := by
  obtain ⟨⟨m, y⟩, ho⟩ := Option.isSome_iff_exists.1 h.goes
  have em : (after rule z (.round π i :: xs)).mem π = m := by simp [after_cons, step, ho]
  have hm : 7 ≤ m.rank := by have := (out_ext ho).2; rw [h.rank hw] at this; omega
  refine card_lt_card ⟨behind_le _, fun a => ?_⟩
  have := (mem_filter.1 (a (mem_filter.2 ⟨mem_univ π, by rw [h.rank hw]; omega⟩))).2
  rw [em] at this
  omega

theorem falseField_le (hw : w.Ok N B ε η) (real : Bool) (𝒜 : w.Adversary Y α) {o : w.Call → Bool} (n : ℕ)
    (hn : 𝒜.Calls o n) :
    (Tree.prob (rep rule real) 𝒜 fun _ z xs => Fit (after rule z xs) ∧ FalseField z (after rule z xs)).toReal ≤
      Fintype.card Pr * Fintype.card V * N ^ 2 * ε := by
  set c : ℝ≥0∞ := (Fintype.card V * N ^ 2 : ℕ) * ENNReal.ofReal ε with hc
  have key := Tree.hits_pot (rep rule real) (HitField rule)
    (fun z xs => #{ρ | ((after rule z xs).mem ρ).rank < 7} * c) o 0 (Fintype.card Pr * c)
    (fun z => by gcongr; exact card_le_univ (α := Pr) _)
    (fun xs x A hA => by
      refine le_trans ?_ le_self_add
      by_cases hx : ∃ π i, x = .round π i
      · obtain ⟨π, i, rfl⟩ := hx
        refine (add_le_add (field_le hw real π i A hA) le_rfl).trans ?_
        rw [sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun z _ => ?_
        split_ifs with h
        · rw [← hc, add_comm, ← add_one_mul]
          gcongr
          exact_mod_cast behind_ready hw h
        · rw [zero_add]
          exact mul_le_mul_left (Nat.cast_le.2 (card_le_card (behind_le (rule := rule) (z := z) _))) _
      · rw [filter_false_of_mem fun z _ h => by cases x <;> first | exact h | exact hx ⟨_, _, rfl⟩, card_empty,
          Nat.cast_zero, zero_add]
        exact sum_le_sum fun z _ =>
          mul_le_mul_left (Nat.cast_le.2 (card_le_card (behind_le (rule := rule) (z := z) _))) _) 𝒜 n hn
  have := (Tree.prob_mono (rep rule real) 𝒜 (E := fun _ z xs => Fit (after rule z xs) ∧ FalseField z (after rule z xs))
    fun _ z xs h => hit_of_field hw h.1 h.2).trans key
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hw.setup.1) (this.trans (le_of_eq ?_))
  rw [mul_zero, add_zero, hc, ← mul_assoc, ← Nat.cast_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring
end Seed.Session.Frame
