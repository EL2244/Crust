import Aggregate.RandomSet.Statement
import Common.Tools.Mean
/-! The random set: conditioning on one place, missing a set of places, and tables shifted at many places. -/
noncomputable section
namespace Aggregate.RandomSet.Proof
open Classical Common Function Finset
open scoped ENNReal
variable {Place : Type} (coin : PMF Bool)

theorem coin_sum : coin true + coin false = 1 := by rw [← coin.tsum_coe, tsum_bool, add_comm]
theorem mean_cons (α : Place) (l : List Place) (g : Finset Place → ℝ≥0∞) : mean (thin coin (α :: l)) g =
    mean (thin coin l) fun P => coin true * g (insert α P) + coin false * g (P.erase α) := by
  simp only [thin, mean_bind', mean_pure']
  exact congrArg _ (funext fun P => by simp [mean, add_comm])

/-- Given that it holds a place of the list, the set is a free set with that place added. -/
theorem mean_mem {α : Place} {l : List Place} (h : α ∈ l) (g : Finset Place → ℝ≥0∞) :
    mean (thin coin l) (fun P => Common.ind (α ∈ P) * g P) = coin true * mean (thin coin l) fun P => g (insert α P) := by
  induction l generalizing g with
  | nil => cases h
  | cons a l ih =>
    rw [mean_cons, mean_cons]
    by_cases e : α = a
    · subst e
      have : ∀ P : Finset Place, insert α (P.erase α) = insert α P := fun P => by ext; simp
      simp only [mem_insert_self, Common.ind_true, one_mul, notMem_erase, Common.ind_false, zero_mul, mul_zero, add_zero,
        insert_idem, this, ← add_mul, coin_sum, mean_mul]
    · have h1 : ∀ P : Finset Place, insert a (insert α P) = insert α (insert a P) := fun P => insert_comm ..
      have h2 : ∀ P : Finset Place, (insert α P).erase a = insert α (P.erase a) := fun P => erase_insert_of_ne e
      have := ih ((List.mem_cons.1 h).resolve_left e) fun P => coin true * g (insert a P) + coin false * g (P.erase a)
      simp only [h1, h2] at this
      rw [← this]
      exact congrArg _ (funext fun P => by simp only [mem_insert, e, false_or, mem_erase, ne_eq, not_false_eq_true, true_and]; ring)

theorem mean_disjoint (l : List Place) (s : Finset Place) :
    mean (thin coin l) (fun P => Common.ind (Disjoint P s)) = coin false ^ #(s ∩ l.toFinset) := by
  induction l generalizing s with
  | nil => simp [thin]
  | cons a l ih =>
    have h1 : ∀ P : Finset Place, Disjoint (P.erase a) s ↔ Disjoint P (s.erase a) := fun P => by
      simp only [disjoint_left, mem_erase]; exact forall_congr' fun x => by tauto
    rw [mean_cons, List.toFinset_cons]
    by_cases h : a ∈ s
    · have : s ∩ insert a l.toFinset = insert a (s.erase a ∩ l.toFinset) := by
        ext x; by_cases e : x = a <;> simp [e, h]
      simp only [disjoint_insert_left, h, not_true_eq_false, false_and, Common.ind_false, mul_zero, zero_add, h1, mean_mul, ih,
        this]
      rw [card_insert_of_notMem (by simp), pow_succ']
    · simp only [disjoint_insert_left, h, not_false_eq_true, true_and, h1, erase_eq_of_notMem h, ← add_mul, coin_sum, one_mul,
        ih, inter_insert_of_notMem h]

theorem alone_eq {α : Place} {l : List Place} (h : α ∈ l) (s : Finset Place) :
    mean (thin coin l) (fun P => Common.ind (α ∈ P ∧ ∀ β ∈ s, β ∈ P → β = α)) =
      coin true * coin false ^ #(s.erase α ∩ l.toFinset) := by
  have : ∀ P : Finset Place, (∀ β ∈ s, β ∈ insert α P → β = α) ↔ Disjoint P (s.erase α) := fun P => by
    simp only [disjoint_left, mem_erase, mem_insert]; exact forall_congr' fun x => by tauto
  simp only [ind_and, mean_mem coin h, this, mean_disjoint]
theorem alone_ge {α : Place} {l : List Place} {s : Finset Place} {W : ℕ} (h : α ∈ l) (hs : α ∈ s) (hW : #s ≤ W) :
    coin true * coin false ^ (min W l.length - 1) ≤
      mean (thin coin l) fun P => Common.ind (α ∈ P ∧ ∀ β ∈ s, β ∈ P → β = α) := by
  rw [alone_eq coin h]
  refine mul_le_mul_right (pow_le_pow_of_le_one zero_le (coin.coe_le_one _) ?_) _
  have h1 : #(s.erase α ∩ l.toFinset) ≤ #(s.erase α) := card_le_card inter_subset_left
  have h2 : #(s.erase α ∩ l.toFinset) ≤ #(l.toFinset.erase α) := card_le_card fun x hx => by
    simp only [mem_inter, mem_erase] at hx ⊢; exact ⟨hx.1.1, hx.2⟩
  rw [card_erase_of_mem hs] at h1
  rw [card_erase_of_mem (List.mem_toFinset.2 h)] at h2
  have := l.toFinset_card_le
  omega

variable {D : DigestScheme Place}
theorem shifts_apply {σ : Place → D.Entry → D.Entry}
    (h : ∀ α T, D.shift α T α = σ α (T α) ∧ ∀ β ≠ α, D.shift α T β = T β) {l : List Place} (hl : l.Nodup)
    (T β) : (l.map D.shift).prod T β = if β ∈ l then σ β (T β) else T β := by
  induction l generalizing β with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    by_cases e : β = a
    · subst e; simp [(h _ _).1, ih hl', ha]
    · simp [(h _ _).2 β e, ih hl', e]
/-- On a set that holds one planted place, the table is the one planted there alone. -/
theorem binds (hl : Local D) {narrow} (hb : D.Binds narrow) {K T₀ P α s d X} (hz : (K, T₀) ∈ D.world.support)
    (hn : narrow K T₀) (h1 : α ∈ s) (h2 : #s ≤ D.limit) (hP : α ∈ P) (ha : ∀ β ∈ s, β ∈ P → β = α)
    (hX : D.Opens (shifts D P T₀) s d X) : D.decode K (shifts D P T₀) s d = X α := by
  obtain ⟨⟨σ, hσ⟩, hl⟩ := hl
  have := hl (shifts D P T₀) (D.shift α T₀) s (fun β hβ => by
    rw [shifts, shifts_apply hσ P.nodup_toList]
    by_cases e : β = α
    · subst e; simp [hP, (hσ _ _).1]
    · simp [(hσ _ _).2 β e, mt (ha β hβ) e]) d
  rw [this.2, hb K T₀ α s d X hz hn h1 h2 (this.1 X hX)]

theorem loss_ge (W U : ℕ) {ϱ : ℝ} (h0 : 0 < ϱ) (h1 : ϱ < 1) : (min W U : ℕ) ≤ loss ϱ W U ∧ 1 ≤ loss ϱ W U * ϱ := by
  have hx : 0 < 1 - ϱ := sub_pos.2 h1
  have hx1 : 1 - ϱ ≤ 1 := by linarith
  constructor
  · rw [loss, le_div_iff₀ (by positivity)]
    generalize min W U = m
    have a : ∑ _i ∈ range m, (1 - ϱ) ^ (m - 1) ≤ ∑ i ∈ range m, (1 - ϱ) ^ i :=
      sum_le_sum fun i hi => pow_le_pow_of_le_one hx.le hx1 (by have := mem_range.1 hi; omega)
    have b := mul_neg_geom_sum (1 - ϱ) m
    rw [sum_const, card_range, nsmul_eq_mul] at a
    rw [sub_sub_cancel] at b
    nlinarith [mul_le_mul_of_nonneg_left a h0.le, pow_pos hx m]
  · rw [show loss ϱ W U * ϱ = 1 / (1 - ϱ) ^ (min W U - 1) by unfold loss; field_simp, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ hx.le hx1
theorem rates : Rates := fun W U => by
  refine ⟨fun c hc hW => ?_, fun _ => loss_ge W U⟩
  have h0 : 0 < c * W := by linarith
  have hW0 : (0 : ℝ) < W := (pos_iff_pos_of_mul_pos h0).1 (by linarith)
  have hq : 0 < 1 - 1 / (c * W) := by rw [sub_pos, div_lt_one h0]; exact hW
  have h1 : 1 / (1 - 1 / (c * W)) ≤ Real.exp (1 / (c * W - 1)) := by
    have : 1 / (1 - 1 / (c * W)) = 1 / (c * W - 1) + 1 := by
      have : c * W - 1 ≠ 0 := by linarith
      field_simp; ring
    exact this ▸ Real.add_one_le_exp _
  have h2 : 1 / (1 - 1 / (c * W)) ^ (min W U - 1) ≤ Real.exp (1 / c) := by
    rw [← one_div_pow]
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    have : ((min W U - 1 : ℕ) : ℝ) ≤ W - 1 := by
      have hW1 : 1 ≤ W := by exact_mod_cast Nat.cast_pos.1 hW0
      exact (Nat.cast_le.2 (show _ ≤ W - 1 by omega)).trans (by rw [Nat.cast_sub hW1, Nat.cast_one])
    nlinarith
  have e : loss (1 / (c * W)) W U = c * W * (1 / (1 - 1 / (c * W)) ^ (min W U - 1)) := by
    unfold loss; field_simp
  refine ⟨e ▸ mul_le_mul_of_nonneg_left h2 h0.le, le_trans (le_of_eq ?_) h2⟩
  rw [e]; field_simp
end Aggregate.RandomSet.Proof
