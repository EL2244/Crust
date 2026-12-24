import Pingo.Relation.Statement.Entries

/-! # Entries: their order, points and bounds -/
noncomputable section
namespace Pingo.Relation
open Finset Coin

theorem card_leaf : Fintype.card Leaf = 258 := by
  have e : Leaf ≃ Option (Fin 257) :=
    ⟨fun | .dir t => some t | .u => none, fun | some t => .dir t | none => .u, fun x => by cases x <;> rfl,
      fun x => by cases x <;> rfl⟩
  rw [Fintype.card_congr e]; simp

theorem card_later : Fintype.card Later = 53 := by decide +kernel

theorem leaf_index_inj : Function.Injective Leaf.index := by
  rintro (a | _) (b | _) h <;> simp only [Leaf.index] at h
  · rw [Fin.ext h]
  · have := a.2; omega
  · have := b.2; omega
  · rfl

theorem leaf_index_lt (e : Leaf) : e.index < 258 := by
  rcases e with a | _ <;> simp only [Leaf.index] <;> omega

theorem later_index_inj : Function.Injective Later.index := by
  unfold Function.Injective; decide +kernel

theorem later_index_mem : ∀ e : Later, 258 ≤ e.index ∧ e.index < 311 := by decide +kernel

theorem bijOn_of_card {α : Type} [Fintype α] (g : α → ℕ) (n : ℕ) (hi : Function.Injective g) (hl : ∀ a, g a < n)
    (hc : Fintype.card α = n) : Set.BijOn g Set.univ (Set.Iio n) := by
  refine ⟨fun a _ => hl a, hi.injOn, fun k hk => ?_⟩
  have hb : Function.Bijective (fun a => (⟨g a, hl a⟩ : Fin n)) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => hi (congrArg Fin.val h), by simp [hc]⟩
  obtain ⟨a, ha⟩ := hb.2 ⟨k, hk⟩
  exact ⟨a, trivial, congrArg Fin.val ha⟩

theorem order_holds : Order := by
  have c : Fintype.card Entry = 311 := by rw [Fintype.card_sum, card_leaf, card_later]
  refine ⟨bijOn_of_card _ _ ?_ ?_ c, bijOn_of_card _ _ leaf_index_inj leaf_index_lt card_leaf, c, card_leaf, card_later⟩
  · rintro (a | a) (b | b) h <;> simp only [Entry.index, Sum.elim_inl, Sum.elim_inr] at h
    · rw [leaf_index_inj h]
    · have := leaf_index_lt a; have := later_index_mem b; omega
    · have := leaf_index_lt b; have := later_index_mem a; omega
    · rw [later_index_inj h]
  · rintro (a | a)
    · have := leaf_index_lt a; simp only [Entry.index, Sum.elim_inl]; omega
    · exact (later_index_mem a).2

theorem undone_holds : Undone := fun T f i p x h => by
  ext <;> simp only [values, Sent.unmasked, Shared.masked, h, Int.cast_id] <;> ring

section Shares
variable {T f : ℕ} {F : Type} [Field F] (π : Places T F) {S : Finset (Fin T)} {d : ℕ}

theorem shares_const (v : F) : π.Shares S d (fun _ => v) v :=
  ⟨Polynomial.C v, Polynomial.degree_C_le.trans (by exact_mod_cast Nat.zero_le d), by simp, by simp⟩

theorem shares_sub {y y' : Fin T → F} {v v' : F} (h : π.Shares S d y v) (h' : π.Shares S d y' v') :
    π.Shares S d (fun j => y j - y' j) (v - v') := by
  obtain ⟨g, a, b, c⟩ := h
  obtain ⟨g', a', b', c'⟩ := h'
  exact ⟨g - g', (Polynomial.degree_sub_le _ _).trans (max_le a a'), by simp [b, b'],
    fun j hj => by simp [c j hj, c' j hj]⟩

/-- The points of a list of pieces lie on one polynomial of degree `f` with the sum of the pieces at 0. -/
theorem shares_point (p : Sets T f → F) : π.Shares univ f (π.point p) (value p) := by
  classical
  refine ⟨∑ U : Sets T f, Polynomial.C (p U) *
    ∏ u ∈ U.1, (Polynomial.C (π.x u)⁻¹ * (Polynomial.C (π.x u) - Polynomial.X)), ?_, ?_, fun j _ => ?_⟩
  · refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun U _ => ?_)
    refine Polynomial.degree_le_of_natDegree_le ((Polynomial.natDegree_C_mul_le _ _).trans ?_)
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ 1 fun u _ => (Polynomial.natDegree_C_mul_le _ _).trans ?_).trans (by simp [U.2])
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, sub_zero, value]
    refine sum_congr rfl fun U _ => ?_
    rw [prod_eq_one fun u _ => inv_mul_cancel₀ (π.ne u), mul_one]
  · simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Places.point, Places.phi, sum_filter]
    refine sum_congr rfl fun U _ => ?_
    split_ifs with h
    · rw [prod_eq_zero h (by simp), mul_zero]
    · rw [mul_comm]; congr 1; exact prod_congr rfl fun u _ => by rw [div_eq_inv_mul]

theorem cast_value (i : Fin T) (q : Sets T f → ℤ) :
    ((value (without i q) : ℤ) : F) = value (without i fun U => (q U : F)) := by
  simp only [value, without, Int.cast_sum]
  exact sum_congr rfl fun U _ => by split_ifs <;> simp
end Shares

theorem pointsShare_holds : PointsShare := fun T f F _ π i p v => by
  refine ⟨fun t => ?_, fun e => ?_, fun e => ?_, fun l => ?_⟩ <;>
    simp only [points, values, masks, Sent.unmasked, Shared.map, Int.cast_sub, Int.cast_add, Int.cast_id, cast_value]
  · exact shares_sub π (shares_const π _) (shares_point π _)
  · exact shares_sub π (shares_const π _) (shares_point π _)
  · exact shares_sub π (shares_const π _) (shares_point π _)
  · exact shares_point π _

/-- The number of sets of `f` signers without `i`. -/
theorem card_without {T f : ℕ} (i : Fin T) : #{U : Sets T f | i ∉ U.1} = (T - 1).choose f := by
  have : (T - 1).choose f = #(powersetCard f (univ.erase i)) := by simp [card_powersetCard]
  rw [this]
  refine card_bij (fun U _ => U.1) (fun U h => ?_) (fun U _ V _ h => Subtype.ext h) fun W h => ?_
  · simp only [mem_filter, mem_univ, true_and] at h
    exact mem_powersetCard.2 ⟨fun a ha => mem_erase.2 ⟨fun e => h (e ▸ ha), mem_univ _⟩, U.2⟩
  · obtain ⟨h1, h2⟩ := mem_powersetCard.1 h
    exact ⟨⟨W, h2⟩, by simpa using fun hi => (mem_erase.1 (h1 hi)).1 rfl, rfl⟩

theorem value_without {T f : ℕ} {M : Type} [AddCommMonoid M] (i : Fin T) (p : Sets T f → M) :
    value (without i p) = ∑ U with i ∉ U.1, p U := by
  simp only [value, without, sum_filter, ite_not]

theorem abs_mask_le {T f : ℕ} {i : Fin T} {p : Sets T f → ℤ} {k : ℤ} (h : ∀ U, i ∉ U.1 → |p U| ≤ k) :
    |value (without i p)| ≤ (T - 1).choose f * k := by
  rw [value_without, ← card_without i, ← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun U hU => h U (mem_filter.1 hU).2)

theorem entryBound_holds : EntryBound := fun T f i m b v p hv hp => by
  have h1 : |v| ≤ 2 ^ (b - 1) := abs_le.2 ⟨hv.1, hv.2.le⟩
  have h2 := abs_mask_le (k := 17 * step m - 1) fun U hU => Int.le_sub_one_of_lt (hp U hU)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem span_bound (r : Row) (h : 1 ≤ r.extra) (i : Fin r.T) (m : ℕ) (v : ℤ) (p : Sets r.T r.f → ℤ)
    (hv : Fits (m + r.extra) v) (hp : Short i m p) : |v - value (without i p)| ≤ span r * 2 ^ m := by
  refine (entryBound_holds _ _ i m _ v p hv hp).trans ?_
  have e : m + r.extra - 1 = r.extra - 1 + m := by omega
  have : (0 : ℤ) ≤ (r.T - 1).choose r.f := Int.natCast_nonneg _
  rw [e, pow_add, span, Row.sets, step, pow_add]
  nlinarith

theorem bounded_holds : Bounded := fun r i b p v h hp hv => by
  have hs (l) : (values i p v).sums l = bitSum i (b l) := by
    simp only [values, masks, Sent.unmasked, Shared.map, bitSum, value_without, Nat.cast_sum]
    exact sum_congr rfl fun U hU => hp.sums l U (mem_filter.1 hU).2
  refine ⟨⟨fun t => span_bound r h i _ _ _ (hv.kappa t) (hp.kappa t), fun e => ?_, fun e => ?_, fun l => ?_⟩, hs⟩
  · have := span_bound r h i _ _ _ (hv.leaf e) (hp.leaf e)
    simpa [values, masks, Sent.unmasked, Shared.map, add_sub_right_comm] using this
  · have := span_bound r h i _ _ _ (hv.later e) (hp.later e)
    simpa [values, masks, Sent.unmasked, Shared.map, add_sub_right_comm] using this
  · rw [hs, bitSum, value_without, Row.sets, ← card_without i]
    refine ⟨Int.natCast_nonneg _, Int.ofNat_le.2 ?_⟩
    simpa using sum_le_card_nsmul _ (fun U => (b l U).toNat) 1 fun U _ => Bool.toNat_le _

end Pingo.Relation
