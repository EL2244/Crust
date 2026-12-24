import LowerBounds.Looks.Proof.Fold
/-! # Certificates in rational numbers, and what a passed check gives -/
namespace LowerBounds.Looks
open Finset
open scoped InnerProductSpace

/-- The binomial coefficient, in a form that computes fast. -/
def ch (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem ch_eq (n k : ℕ) : ch n k = n.choose k := (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- The folded function is an eigenvector for `θ_j`. -/
def Eigen (N T j : ℕ) (f : Bool → ℕ → ℚ) : Prop :=
  ∀ a, ∀ c ∈ range (N - T + 1), around N T f a c = (((T : ℚ) - 1 - j) * (N - T + 1 - j) - j) * f a c

instance (N T j : ℕ) (f : Bool → ℕ → ℚ) : Decidable (Eigen N T j f) := by unfold Eigen; infer_instance

/-- The number `d_j / n_U`. -/
def share (N T j : ℕ) : ℚ := ((ch N j : ℚ) - if j = 0 then 0 else (ch N (j - 1) : ℚ)) / ch N (T - 1)

/-- The squared length of a folded function. -/
def square (N T : ℕ) (f : Bool → ℕ → ℚ) : ℚ :=
  ∑ c ∈ range (N - T + 1), (ch (T - 1) c * ch (N - T) c * f false c ^ 2 + ch (T - 1) (1 + c) * ch (N - T) c * f true c ^ 2)

/-- The number `g_t` of the sum of the folded functions `w j`. -/
def gainOf (N T : ℕ) (w : ℕ → Bool → ℕ → ℚ) (t : ℕ) : ℚ :=
  ch (T - 1) (t - 1) * ch (N - T) (t - 1) * (∑ j ∈ orders N T, w j false (t - 1)) / t

/-- The value of the certificate, for noise of mean variance `β_t ρ²`. -/
def valueOf (N T : ℕ) (w : ℕ → Bool → ℕ → ℚ) (β : ℕ → ℚ) : ℚ :=
  (∑ t ∈ levels N T, gainOf N T w t) ^ 2 - ∑ t ∈ levels N T, gainOf N T w t ^ 2 * β t / (ch (N - T + 1) t * ch (T - 1) (T - t))

variable {N T : ℕ} {S : Sets N T} {i : Fin N}

theorem share_eq (N T j : ℕ) : (share N T j : ℝ) = dim N j / N.choose (T - 1) := by
  unfold share dim
  split_ifs <;> simp [ch_eq]

theorem Eigen.mem (hi : i ∈ S.1) {j : ℕ} {f : Bool → ℕ → ℚ} (h : Eigen N T j f) : fold S i (fun a c => f a c) ∈ space N T j :=
  fold_mem hi fun a c hc => by
    have := congrArg (Rat.cast : ℚ → ℝ) (h a c hc)
    rw [theta]
    cases a <;> simpa [around, enter] using this

theorem norm_fold (hi : i ∈ S.1) (f : Bool → ℕ → ℚ) : ‖fold S i fun a c => f a c‖ ^ 2 = square N T f := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact (sum_kinds hi fun a c => (f a c : ℝ) ^ 2).trans (by simp [square, ch_eq])

theorem exists_certificate (hi : i ∈ S.1) {w : ℕ → Bool → ℕ → ℚ}
    (h1 : ∀ j ∈ orders N T, fold S i (fun a c => w j a c) ∈ space N T j)
    (h2 : ∀ j ∈ orders N T, 0 < share N T j ∧ square N T (w j) ≤ share N T j) :
    ∃ u, Certificate N T u ∧ ∀ t ∈ levels N T, gain u S i t = gainOf N T w t := by
  have pos : ∀ j ∈ orders N T, 0 < dim N j / N.choose (T - 1) := fun j hj => by
    rw [← share_eq]; exact_mod_cast (h2 j hj).1
  refine ⟨fun j => (√(dim N j / N.choose (T - 1)))⁻¹ • fold S i fun a c => w j a c, fun j hj => ⟨Submodule.smul_mem _ _ (h1 j hj), ?_⟩,
    fun t ht => ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine inv_mul_le_one_of_le₀ (Real.le_sqrt_of_sq_le ?_) (Real.sqrt_nonneg _)
    rw [norm_fold hi, ← share_eq]
    exact_mod_cast (h2 j hj).2
  · have e : ∀ U, dual (fun j => (√(dim N j / N.choose (T - 1)))⁻¹ • fold S i fun a c => w j a c) U =
        ∑ j ∈ orders N T, (w j (decide (i ∈ U.1)) #(U.1 \ S.1) : ℝ) := fun U => by
      rw [dual, sum_congr rfl fun j hj => smul_inv_smul₀ (Real.sqrt_pos.2 (pos j hj)).ne' _]
      simp [fold]
    obtain ⟨t1, t2⟩ := mem_Icc.1 ht
    have t3 := t2.trans (min_le_right _ _)
    rw [gain_eq]
    refine Eq.trans (sum_congr rfl fun U _ => ?_) ((sum_kinds hi fun a c =>
      (∑ j ∈ orders N T, (w j a c : ℝ)) * if a = false ∧ c = t - 1 then 1 / (t : ℝ) else 0).trans ?_)
    · rw [e, (cards hi U).2.2.2]
      congr 1
      exact if_congr (and_congr (by simp) (by omega)) rfl rfl
    · rw [sum_eq_single_of_mem (t - 1) (mem_range.2 (by omega)) fun c _ ne => by simp [ne]]
      simp [gainOf, ch_eq, div_eq_mul_inv, mul_assoc]

theorem value_le (h : ClaimLooks) (hT : 1 ≤ T) (hN : T ≤ N) {w : ℕ → Bool → ℕ → ℚ}
    (h1 : ∀ (S : Sets N T), ∀ i ∈ S.1, ∀ j ∈ orders N T, fold S i (fun a c => w j a c) ∈ space N T j)
    (h2 : ∀ j ∈ orders N T, 0 < share N T j ∧ square N T (w j) ≤ share N T j) {β : ℕ → ℚ} (hβ : ∀ t ∈ levels N T, 0 < β t)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : Sharing E N T) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ t ∈ levels N T, X.blur t ≤ β t * ρ ^ 2) (hk : X.Keeps ρ) : valueOf N T w β * ρ ^ 2 ≤ X.mean := by
  obtain ⟨Z, -, hZ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := T) (by simpa using hN)
  obtain ⟨i, hi⟩ := card_pos.1 (hZ ▸ hT : 0 < #Z)
  obtain ⟨u, hu, hg⟩ := exists_certificate (S := ⟨Z, hZ⟩) hi (h1 _ i hi) h2
  have pos : ∀ t ∈ levels N T, (0 : ℝ) < β t := fun t ht => by exact_mod_cast hβ t ht
  refine le_of_eq_of_le ?_ (h E N T X ρ (fun t => 1 / (β t * ρ ^ 2)) u ⟨Z, hZ⟩ i hρ
    (fun t ht => ⟨by have := pos t ht; positivity, by rw [one_div_one_div]; exact hb t ht⟩) hk hi hu)
  rw [mul_comm, bound, sum_congr rfl hg, valueOf]
  push_cast
  congr 2
  refine sum_congr rfl fun t ht => ?_
  have := (pos t ht).ne'
  have : (sets N T t : ℝ) ≠ 0 := by exact_mod_cast (sets_pos ht).ne'
  rw [hg t ht, ch_eq, ch_eq, ← Nat.cast_mul, ← sets]
  field_simp

theorem factor_mem (hi : i ∈ S.1) {w : ℕ → Bool → ℕ → ℚ} (h1 : ∀ j ∈ orders N T, Eigen N T j (w j))
    (h2 : ∀ a, ∀ c ∈ range (N - T + 1), ∑ j ∈ orders N T, w j a c = if a then 0 else 1 / (c + 1 : ℚ)) {lo hi' : ℕ → ℚ}
    (h3 : ∀ j ∈ orders N T, 0 ≤ lo j ∧ lo j ^ 2 ≤ share N T j * square N T (w j) ∧ share N T j * square N T (w j) ≤ hi' j ^ 2 ∧
      0 ≤ hi' j) : ((∑ j ∈ orders N T, lo j) ^ 2 : ℚ) ≤ factor S i ∧ factor S i ≤ ((∑ j ∈ orders N T, hi' j) ^ 2 : ℚ) := by
  have hT := one_le hi
  have hN := le_parties S
  have e : even S i = ∑ j ∈ orders N T, fold S i fun a c => w j a c := by
    ext U
    have := congrArg (Rat.cast : ℚ → ℝ) (h2 (decide (i ∈ U.1)) #(U.1 \ S.1) (mem_range.2 (by have := (cards hi U).2.2.1; omega)))
    by_cases h : i ∈ U.1 <;> simpa [even, fold, h, (cards hi U).2.2.2] using this.symm
  have pos : (0 : ℝ) ≤ N.choose (T - 1) := Nat.cast_nonneg _
  have f : factor S i = (∑ j ∈ orders N T, √(share N T j * square N T (w j))) ^ 2 := by
    rw [factor, ← Real.sq_sqrt pos, ← div_pow, sum_div]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [e, proj_of_sum hT hN (fun j hj => (h1 j hj).mem hi) hj, ← norm_fold hi, share_eq,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_div' _ pos]
    ring
  rw [f]
  push_cast
  refine ⟨pow_le_pow_left₀ (sum_nonneg fun j hj => by exact_mod_cast (h3 j hj).1) (sum_le_sum fun j hj => ?_) 2,
    pow_le_pow_left₀ (sum_nonneg fun j _ => Real.sqrt_nonneg _) (sum_le_sum fun j hj => ?_) 2⟩
  · exact Real.le_sqrt_of_sq_le (by exact_mod_cast (h3 j hj).2.1)
  · exact Real.sqrt_le_iff.2 ⟨by exact_mod_cast (h3 j hj).2.2.2, by exact_mod_cast (h3 j hj).2.2.1⟩

/-- Two folded eigenvectors in each space, the first of them the projection of the even split, and the coefficients of the
certificates. -/
structure Table where
  N : ℕ
  T : ℕ
  first : List (List ℤ)
  scale : List ℕ
  second : List (List ℤ)
  root : List ℕ
  picks : List (List (ℤ × ℕ × ℤ × ℕ))

namespace Table
variable (A : Table)

/-- The projection of the even split. -/
def one (j : ℕ) (a : Bool) (c : ℕ) : ℚ := ((A.first.getD j []).getD (a.toNat * (A.N - A.T + 1) + c) 0 : ℤ) / (A.scale.getD j 1 : ℕ)

/-- The second eigenvector. -/
def two (j : ℕ) (a : Bool) (c : ℕ) : ℚ := ((A.second.getD j []).getD (a.toNat * (A.N - A.T + 1) + c) 0 : ℤ)

/-- The coefficients of certificate `k` in space `j`. -/
def coef (k j : ℕ) : ℚ × ℚ :=
  let p := (A.picks.getD k []).getD j (0, 0, 0, 0)
  (p.1 / (10 ^ p.2.1 : ℕ), p.2.2.1 / (10 ^ p.2.2.2 : ℕ))

/-- The part of certificate `k` in space `j`. -/
def pick (k j : ℕ) (a : Bool) (c : ℕ) : ℚ := (A.coef k j).1 * A.one j a c + (A.coef k j).2 * A.two j a c

/-- A lower value of the root of `d_j ‖P_j a‖² / n_U`. -/
def low (j : ℕ) : ℚ := (A.root.getD j 0 : ℕ) / (10 ^ 10 : ℕ)

/-- The checks that read no certificate. -/
def Ok : Prop :=
  (∀ j ∈ orders A.N A.T, Eigen A.N A.T j (A.one j) ∧ Eigen A.N A.T j (A.two j)) ∧
    (∀ a, ∀ c ∈ range (A.N - A.T + 1), ∑ j ∈ orders A.N A.T, A.one j a c = if a then 0 else 1 / (c + 1 : ℚ)) ∧
    ∀ j ∈ orders A.N A.T, 0 ≤ A.low j ∧ A.low j ^ 2 ≤ share A.N A.T j * square A.N A.T (A.one j) ∧
      share A.N A.T j * square A.N A.T (A.one j) ≤ (A.low j + 1 / (10 ^ 10 : ℕ)) ^ 2 ∧ 0 ≤ A.low j + 1 / (10 ^ 10 : ℕ)

instance : Decidable A.Ok := by unfold Ok; infer_instance

/-- Certificate `k` is short, and has at least the value `f`. -/
def Gives (k : ℕ) (β : ℕ → ℚ) (f : ℚ) : Prop :=
  (∀ j ∈ orders A.N A.T, 0 < share A.N A.T j ∧ square A.N A.T (A.pick k j) ≤ share A.N A.T j) ∧
    (∀ t ∈ levels A.N A.T, 0 < β t) ∧ f ≤ valueOf A.N A.T (A.pick k) β

instance (k : ℕ) (β : ℕ → ℚ) (f : ℚ) : Decidable (A.Gives k β f) := by unfold Gives; infer_instance

theorem le_mean (h : ClaimLooks) (hT : 1 ≤ A.T) (hN : A.T ≤ A.N) (ok : A.Ok) {k : ℕ} {β : ℕ → ℚ} {f : ℚ} (hg : A.Gives k β f)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : Sharing E A.N A.T) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ t ∈ levels A.N A.T, X.blur t ≤ β t * ρ ^ 2) (hk : X.Keeps ρ) : f * ρ ^ 2 ≤ X.mean := by
  refine le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg.2.2) (sq_nonneg ρ))
    (value_le h hT hN (fun S i hi j hj => ?_) hg.1 hg.2.1 X hρ hb hk)
  have e : (fold S i fun a c => A.pick k j a c) =
      ((A.coef k j).1 : ℝ) • (fold S i fun a c => A.one j a c) + ((A.coef k j).2 : ℝ) • fold S i fun a c => A.two j a c := by
    ext U; simp [fold, pick]
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ ((ok.1 j hj).1.mem hi)) (Submodule.smul_mem _ _ ((ok.1 j hj).2.mem hi))

theorem factor_between (ok : A.Ok) {lo hi' : ℚ} (h1 : lo ≤ (∑ j ∈ orders A.N A.T, A.low j) ^ 2)
    (h2 : (∑ j ∈ orders A.N A.T, (A.low j + 1 / (10 ^ 10 : ℕ))) ^ 2 ≤ hi') {S : Sets A.N A.T} {i : Fin A.N} (hi : i ∈ S.1) :
    (lo : ℝ) ≤ factor S i ∧ factor S i ≤ hi' := by
  obtain ⟨a, b⟩ := factor_mem hi (fun j hj => (ok.1 j hj).1) ok.2.1 ok.2.2
  exact ⟨le_trans (by exact_mod_cast h1) a, b.trans (by exact_mod_cast h2)⟩

end Table
end LowerBounds.Looks
