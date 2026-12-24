import Pingo.Engine.Statement.Check
import Common.Tools.Mean
/-! One level of the check as a polynomial, and coins read at one position. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Polynomial
open scoped ENNReal
variable {F : Type} [Field F] {ν : ℕ → F}

theorem eval_basis (ν : ℕ → F) (b m : ℕ) (z : F) : (Lagrange.basis (range b) ν m).eval z = lag ν b m z := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, lag, eval_mul, eval_C, eval_sub, eval_X]
  exact prod_congr rfl fun _ _ => by rw [div_eq_inv_mul]

theorem inj_range (hν : Set.InjOn ν (Set.Iio 15)) {b : ℕ} (hb : b ≤ 15) : Set.InjOn ν (range b : Finset ℕ) :=
  hν.mono fun k hk => by simp only [coe_range, Set.mem_Iio] at hk ⊢; omega

/-- The polynomial through the values `y` at the first `b` nodes. -/
def through (ν : ℕ → F) (b : ℕ) (y : ℕ → F) : F[X] := Lagrange.interpolate (range b) ν y

theorem eval_through (ν : ℕ → F) (b : ℕ) (y : ℕ → F) (z : F) :
    (through ν b y).eval z = ∑ m ∈ range b, lag ν b m z * y m := by
  simp only [through, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_basis, mul_comm]

theorem through_node (hν : Set.InjOn ν (Set.Iio 15)) {b m : ℕ} (hb : b ≤ 15) (hm : m < b) (y : ℕ → F) :
    (through ν b y).eval (ν m) = y m := Lagrange.eval_interpolate_at_node y (inj_range hν hb) (mem_range.2 hm)

theorem natDegree_through (hν : Set.InjOn ν (Set.Iio 15)) {b : ℕ} (hb : b ≤ 15) (y : ℕ → F) :
    (through ν b y).natDegree ≤ b - 1 := by
  have := Lagrange.degree_interpolate_lt y (inj_range hν hb)
  rw [card_range] at this
  by_cases z : through ν b y = 0
  · simp [z]
  · exact Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt z).2 this)

/-- `Ψ` as a polynomial. -/
def psiPoly (ν : ℕ → F) (b B : ℕ) (c : Triple F) : F[X] :=
  ∑ k ∈ range B, through ν b (fun m => c.X (m * B + k)) * through ν b fun m => c.Y (m * B + k)

theorem eval_psiPoly (ν : ℕ → F) (b B : ℕ) (c : Triple F) (z : F) : (psiPoly ν b B c).eval z = c.psi ν b B z := by
  simp only [psiPoly, eval_finsetSum, eval_mul, eval_through, Triple.psi, inner, fold]
  exact sum_congr rfl fun k hk => by rw [if_pos (mem_range.1 hk), if_pos (mem_range.1 hk)]

theorem natDegree_psiPoly (hν : Set.InjOn ν (Set.Iio 15)) {b : ℕ} (hb : b ≤ 15) (B : ℕ) (c : Triple F) :
    (psiPoly ν b B c).natDegree ≤ 2 * b - 2 :=
  natDegree_sum_le_of_forall_le _ _ fun k _ => natDegree_mul_le.trans <| by
    have h1 := natDegree_through hν hb fun m => c.X (m * B + k)
    have h2 := natDegree_through hν hb fun m => c.Y (m * B + k)
    omega

theorem sum_blocks (f : ℕ → F) (b B : ℕ) : ∑ m ∈ range b, ∑ k ∈ range B, f (m * B + k) = ∑ i ∈ range (b * B), f i := by
  induction b with
  | zero => simp
  | succ b ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

theorem sum_psi (hν : Set.InjOn ν (Set.Iio 15)) {b : ℕ} (hb : b ≤ 15) (B : ℕ) (c : Triple F) :
    ∑ m ∈ range b, c.psi ν b B (ν m) = inner (b * B) c.X c.Y := by
  rw [inner, ← sum_blocks]
  refine sum_congr rfl fun m hm => ?_
  rw [← eval_psiPoly, psiPoly, eval_finsetSum]
  exact sum_congr rfl fun k _ => by
    rw [eval_mul, through_node hν hb (mem_range.1 hm), through_node hν hb (mem_range.1 hm)]

/-- `Ψ + Ψ'`. -/
def gap (ν : ℕ → F) (b B : ℕ) (c : Triple F) (s : ℕ → F) : F[X] := psiPoly ν b B c + through ν (2 * b - 1) (c.told b s)

theorem eval_gap (ν : ℕ → F) (b B : ℕ) (c : Triple F) (s : ℕ → F) (z : F) :
    (gap ν b B c s).eval z = inner B (c.next ν b B s z).X (c.next ν b B s z).Y + (c.next ν b B s z).Z := by
  rw [gap, eval_add, eval_psiPoly, eval_through]; rfl

theorem natDegree_gap (hν : Set.InjOn ν (Set.Iio 15)) {b : ℕ} (hb : b ≤ 8) (B : ℕ) (c : Triple F) (s : ℕ → F) :
    (gap ν b B c s).natDegree ≤ 2 * b - 2 :=
  natDegree_add_le_of_degree_le (natDegree_psiPoly hν (by omega) B c)
    ((natDegree_through hν (by omega) _).trans (by omega))

variable [CharP F 2]

theorem sum_told {b : ℕ} (h1 : 1 ≤ b) (c : Triple F) (s : ℕ → F) : ∑ m ∈ range b, c.told b s m = c.Z := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot h1]
  have : ∑ k ∈ Ico (0 + 1) b, c.told b s k = ∑ k ∈ Ico 1 b, s k :=
    sum_congr rfl fun k hk => if_neg (by have := (mem_Ico.1 hk).1; omega)
  rw [this, Triple.told, if_pos rfl, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- `Ψ' = Ψ` exactly if the claim before the level holds and all shown values are true. -/
theorem gap_eq_zero (hν : Set.InjOn ν (Set.Iio 15)) {b : ℕ} (h1 : 1 ≤ b) (hb : b ≤ 8) (B : ℕ) (c : Triple F) (s : ℕ → F) :
    gap ν b B c s = 0 ↔
      inner (b * B) c.X c.Y + c.Z = 0 ∧ ∀ m, 1 ≤ m → m ≤ 2 * b - 2 → s m = c.psi ν b B (ν m) := by
  have at' : ∀ m < 2 * b - 1, (gap ν b B c s).eval (ν m) = c.psi ν b B (ν m) + c.told b s m := fun m hm => by
    rw [gap, eval_add, eval_psiPoly, through_node hν (by omega) hm]
  constructor
  · intro z
    have e : ∀ m < 2 * b - 1, c.psi ν b B (ν m) + c.told b s m = 0 := fun m hm => by rw [← at' m hm, z, eval_zero]
    refine ⟨?_, fun m a b' => ?_⟩
    · rw [← sum_psi hν (by omega), ← sum_told h1 c s, ← sum_add_distrib]
      exact sum_eq_zero fun m hm => e m (by have := mem_range.1 hm; omega)
    · have := e m (by omega)
      rw [Triple.told, if_neg (by omega)] at this
      exact (CharTwo.add_eq_zero.1 this).symm
  · rintro ⟨d, e⟩
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((range (2 * b - 1)).image ν) (fun z hz => ?_) ?_
    · obtain ⟨m, hm, rfl⟩ := mem_image.1 hz
      have hm := mem_range.1 hm
      rw [at' m hm]
      by_cases m0 : m = 0
      · subst m0
        have a := sum_psi hν (b := b) (by omega) B c
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot h1] at a
        have : ∑ k ∈ Ico 1 b, s k = ∑ k ∈ Ico (0 + 1) b, c.psi ν b B (ν k) :=
          sum_congr rfl fun k hk => e k (mem_Ico.1 hk).1 (by have := mem_Ico.1 hk; omega)
        rw [Triple.told, if_pos rfl, this, ← d, ← a]
        ring
      · rw [Triple.told, if_neg m0, e m (by omega) (by omega), CharTwo.add_self_eq_zero]
    · rw [card_image_of_injOn (inj_range hν (by omega)), card_range]
      have := natDegree_gap hν hb B c s
      omega

theorem delta_eq (c : Triple F) (x γ : F) : c.delta x γ = (γ + c.Y 0) * (c.X 0 + x) + (c.X 0 * c.Y 0 + c.Z) := by
  have : c.X 0 * c.Y 0 + c.X 0 * c.Y 0 = 0 := CharTwo.add_self_eq_zero _
  unfold Triple.delta
  linear_combination -this

omit [Field F] [CharP F 2] in
/-- An event that at most `n` values of one coin allow, whatever the other coins, has chance at most `n / |F|`. -/
theorem mean_coin {ι : Type} [Fintype ι] [Fintype F] [Nonempty F] (k : ι) (E : (ι → F) → Prop) (n : ℕ)
    (h : ∀ c, {y | E (update c k y)}.encard ≤ n) : mean (unif (ι → F)) (fun c => ind (E c)) ≤ n / Fintype.card F := by
  let e : (ι → F) × F ≃ (ι → F) × F :=
    ⟨fun p => (update p.1 k p.2, p.1 k), fun p => (update p.1 k p.2, p.1 k), fun p => by simp, fun p => by simp⟩
  have a := mean_unif_equiv e fun p => ind (E p.1)
  simp only [mean_unif_prod, mean_const] at a
  rw [← a]
  exact mean_le _ fun c _ => mean_unif_set {y | E (update c k y)} n (h c)

omit [CharP F 2] in
theorem encard_roots {p : F[X]} (hp : p ≠ 0) {n : ℕ} (h : p.natDegree ≤ n) : {y | p.eval y = 0}.encard ≤ n := by
  have : {y | p.eval y = 0} = (p.roots.toFinset : Set F) := by ext y; simp [hp]
  rw [this, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' p).trans h)

omit [CharP F 2] in
theorem encard_linear {a : F} (ha : a ≠ 0) (b : F) : {y | y * a + b = 0}.encard ≤ (1 : ℕ) := by
  refine Set.encard_le_one_iff.2 fun y y' hy hy' => mul_right_cancel₀ ha ?_
  exact add_right_cancel (hy.trans hy'.symm)

end Pingo.Engine.Proof
