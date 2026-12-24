import Quantum.Witness.RangeBorn
import Common.OracleGames.Witness.Rule
import Common.Prog
import Common.Oracle
/-! # The chances of a player with two calls in the game SmallRange -/
noncomputable section
namespace Quantum.Range.Wit
open Classical Common Function
open scoped ENNReal
variable {Y Z : Type} [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]

/-- Two calls at unequal points, and then a draw from a law on bits that reads both answers. -/
def two (x x' : Bool) (μ : Y × Z → Y × Z → PMF (Fin 2)) : SmallRange.Player (fun _ : Bool => ()) Y fun _ => Z :=
  .ask (.ask x) fun r => .ask (.ask x') fun r' => .draw (μ r r') fun o => .ret (decide (o = 0))
theorem last_draw {Q : Type} {V : Q → Type} (ν : (z : Q) → PMF (V z)) (p : PMF (Fin 2)) (T) :
    lazy ν (.draw p fun o => .ret (decide (o = 0))) T true = p 0 := by
  simp [lazy, tsum_fintype]
section
variable {Q α : Type} {V : Q → Type} {ν : (z : Q) → PMF (V z)} {T : (z : Q) → Option (V z)} {z z' : Q}
/-- The table with one more value. -/
def up (T : (z : Q) → Option (V z)) (z : Q) (v : V z) : (z : Q) → Option (V z) := update T z (some v)
theorem up_ne (h : z' ≠ z) (v : V z) : up T z v z' = T z' := update_of_ne h _ _
theorem up_self (v : V z) : up T z v z = some v := update_self ..
theorem lazy_new (h : T z = none) (k : V z → Prog Q V α) (a : α) :
    lazy ν (.ask z k) T a = ∑' v, ν z v * lazy ν (k v) (up T z v) a := by rw [lazy.eq_3, h]; rfl
theorem lazy_old {v : V z} (h : T z = some v) (k : V z → Prog Q V α) : lazy ν (.ask z k) T = lazy ν (k v) T := by
  rw [lazy.eq_3, h]
end
theorem two_false {x x' : Bool} (h : x' ≠ x) (μ : Y × Z → Y × Z → PMF (Fin 2)) : SmallRange.chance _ false (two x x' μ) =
    (∑ r, (Fintype.card (Y × Z) : ℝ≥0∞)⁻¹ * ∑ r', (Fintype.card (Y × Z) : ℝ≥0∞)⁻¹ * μ r r' 0).toReal := by
  change (lazy (V := fun _ : Bool => Y × Z) (fun _ => unif _) (.ask x fun r => .ask x' fun r' =>
    .draw (μ r r') fun o => .ret (decide (o = 0))) (fun _ => none) true).toReal = _
  rw [lazy_new rfl, tsum_fintype]
  refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
  rw [lazy_new (up_ne h _), tsum_fintype]
  simp only [last_draw, PMF.uniformOfFintype_apply]
theorem two_true {x x' : Bool} (h : x' ≠ x) (μ : Y × Z → Y × Z → PMF (Fin 2)) : SmallRange.chance _ true (two x x' μ) =
    (∑ y, (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ z, (Fintype.card Z : ℝ≥0∞)⁻¹ * ∑ y', (Fintype.card Y : ℝ≥0∞)⁻¹ *
      if y' = y then μ (y, z) (y', z) 0 else ∑ z', (Fintype.card Z : ℝ≥0∞)⁻¹ * μ (y, z) (y', z') 0).toReal := by
  have key (ν : (c : Bool ⊕ Unit × Y) → PMF (SmallRange.Cell Bool Y (fun _ : Unit => Z) c))
      (h1 : ∀ x, ν (.inl x) = unif Y) (h2 : ∀ c, ν (.inr c) = unif Z) : lazy ν (.ask (.inl x) fun y : Y =>
      .ask (.inr ((), y)) fun z : Z => .ask (.inl x') fun y' : Y => .ask (.inr ((), y')) fun z' : Z =>
      .draw (μ (y, z) (y', z')) fun o => .ret (decide (o = 0))) (fun _ => none) true =
      ∑ y, (Fintype.card Y : ℝ≥0∞)⁻¹ * ∑ z, (Fintype.card Z : ℝ≥0∞)⁻¹ * ∑ y', (Fintype.card Y : ℝ≥0∞)⁻¹ *
      if y' = y then μ (y, z) (y', z) 0 else ∑ z', (Fintype.card Z : ℝ≥0∞)⁻¹ * μ (y, z) (y', z') 0 := by
    have n1 : (Sum.inl x' : Bool ⊕ Unit × Y) ≠ .inl x := by simpa using h
    have u1 (x) (y : Y) : ν (.inl x) y = (Fintype.card Y : ℝ≥0∞)⁻¹ := by rw [h1]; exact PMF.uniformOfFintype_apply _
    have u2 (c) (z : Z) : ν (.inr c) z = (Fintype.card Z : ℝ≥0∞)⁻¹ := by rw [h2]; exact PMF.uniformOfFintype_apply _
    refine (lazy_new rfl _ _).trans ((tsum_fintype (α := ℝ≥0∞) (β := Y) _).trans (Finset.sum_congr rfl fun y _ => ?_))
    refine congr (congrArg _ (u1 _ _)) ((lazy_new (up_ne (by simp) _) _ _).trans
      ((tsum_fintype (α := ℝ≥0∞) (β := Z) _).trans (Finset.sum_congr rfl fun z _ => ?_)))
    refine congr (congrArg _ (u2 _ _)) ((lazy_new ((up_ne (by simp) _).trans (up_ne n1 _)) _ _).trans
      ((tsum_fintype (α := ℝ≥0∞) (β := Y) _).trans (Finset.sum_congr rfl fun y' _ => ?_)))
    refine congr (congrArg _ (u1 _ _)) ?_
    split_ifs with e
    · subst e
      rw [lazy_old ((up_ne (by simp) _).trans (up_self _))]; exact last_draw _ _ _
    · refine (lazy_new ((up_ne (by simp) _).trans ((up_ne (by simpa using e) _).trans (up_ne (by simp) _))) _ _).trans
        ((tsum_fintype (α := ℝ≥0∞) (β := Z) _).trans (Finset.sum_congr rfl fun z' _ => ?_))
      exact congr (congrArg _ (u2 _ _)) (last_draw _ _ _)
  unfold SmallRange.chance
  exact congrArg ENNReal.toReal (key _ (fun _ => rfl) fun _ => rfl)
/-- A law whose chance of 0 is c on equal answers and c' on others. -/
theorem two_gap {x x' : Bool} (h : x' ≠ x) (μ : Y × Z → Y × Z → PMF (Fin 2)) (c c' : ℝ) (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hμ : ∀ r r', μ r r' 0 = .ofReal (if r = r' then c else c')) :
    SmallRange.chance _ false (two x x' μ) = c' + (c - c') / (Fintype.card Y * Fintype.card Z) ∧
    SmallRange.chance _ true (two x x' μ) = c' + (c - c') / Fintype.card Y := by
  have y0 : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have z0 : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have inv (n : ℕ) (hn : n ≠ 0) : (n : ℝ≥0∞)⁻¹ = .ofReal (n : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  have pick {A : Type} [Fintype A] [Nonempty A] (a : A) :
      ∑ a', (Fintype.card A : ℝ≥0∞)⁻¹ * .ofReal (if a' = a then c else c') = .ofReal (c' + (c - c') / Fintype.card A) := by
    have a0 : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> assumption),
      inv _ Fintype.card_ne_zero, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have (a' : A) : (if a' = a then c else c') = c' + if a' = a then c - c' else 0 := by split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  have flat {A : Type} [Fintype A] [Nonempty A] (w : ℝ≥0∞) : ∑ _ : A, (Fintype.card A : ℝ≥0∞)⁻¹ * w = w := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have nn {n : ℝ} (hn : 1 ≤ n) : 0 ≤ c' + (c - c') / n := by
    have : c' / n ≤ c' := div_le_self hc' hn
    have : 0 ≤ c / n := by positivity
    rw [sub_div]; linarith
  have y1 : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have p1 : (1 : ℝ) ≤ Fintype.card (Y × Z) := by exact_mod_cast Fintype.card_pos
  constructor
  · rw [two_false h]
    have (r : Y × Z) : ∑ r', (Fintype.card (Y × Z) : ℝ≥0∞)⁻¹ * μ r r' 0 = .ofReal (c' + (c - c') / Fintype.card (Y × Z)) := by
      rw [← pick r]; refine Finset.sum_congr rfl fun r' _ => ?_
      rw [hμ]; by_cases e : r' = r
      · simp [e]
      · simp [e, Ne.symm e]
    simp only [this, flat]
    rw [ENNReal.toReal_ofReal (nn p1), Fintype.card_prod, Nat.cast_mul]
  · rw [two_true h]
    have (y : Y) (z : Z) : (∑ y', (Fintype.card Y : ℝ≥0∞)⁻¹ * if y' = y then μ (y, z) (y', z) 0 else
        ∑ z', (Fintype.card Z : ℝ≥0∞)⁻¹ * μ (y, z) (y', z') 0) = .ofReal (c' + (c - c') / Fintype.card Y) := by
      rw [← pick y]; refine Finset.sum_congr rfl fun y' _ => congrArg _ ?_
      by_cases e : y' = y
      · subst e; simp [hμ]
      · have (z' : Z) : (y, z) ≠ (y', z') := fun h => e (congrArg Prod.fst h).symm
        simp only [if_neg e, hμ, if_neg (this _), flat]
    simp only [this, flat]
    rw [ENNReal.toReal_ofReal (nn y1)]
end Quantum.Range.Wit
