import IncrementalProofs.PublicCoinFragments
/-! Finite laws and the counting lemmas for fresh points and decoys. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs

/-- a law on a finite type -/
structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nn : ∀ ω, 0 ≤ w ω
  one : ∑ ω, w ω = 1

namespace Law
variable {Ω Ω' P : Type} [Fintype Ω] [Fintype Ω']
noncomputable def pr (μ : Law Ω) (p : Ω → Prop) : ℝ := ∑ ω, if p ω then μ.w ω else 0
noncomputable def unif (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω :=
  ⟨fun _ => 1 / Fintype.card Ω, fun _ => by positivity, by simp⟩
theorem pr_unif [Nonempty Ω] (p : Ω → Prop) : (unif Ω).pr p = dens p := by
  simp [pr, unif, dens, ← Finset.sum_filter, div_eq_mul_inv]
noncomputable def prod (μ : Law Ω) (ν : Law Ω') : Law (Ω × Ω') :=
  ⟨fun x => μ.w x.1 * ν.w x.2, fun _ => mul_nonneg (μ.nn _) (ν.nn _), by
    rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum, ν.one, μ.one]⟩
noncomputable def iid (μ : Law Ω) (N : ℕ) : Law (Fin N → Ω) :=
  ⟨fun x => ∏ i, μ.w (x i), fun _ => Finset.prod_nonneg fun _ _ => μ.nn _, by
    rw [← Fintype.prod_sum (fun (_ : Fin N) x => μ.w x)]; simp [μ.one]⟩
variable (μ : Law Ω)
theorem pr_nonneg (p : Ω → Prop) : 0 ≤ μ.pr p :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [μ.nn]
theorem pr_mono {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : μ.pr p ≤ μ.pr q :=
  Finset.sum_le_sum fun ω _ => by
    by_cases hp : p ω
    · simp [hp, h ω hp]
    · simp only [hp]; split_ifs <;> simp_all [μ.nn]
theorem pr_congr {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : μ.pr p = μ.pr q := by
  rw [funext fun ω => propext (h ω)]
theorem pr_equiv (ν : Law Ω') (e : Ω ≃ Ω') (h : ∀ ω, ν.w (e ω) = μ.w ω) (p : Ω' → Prop) :
    μ.pr (fun ω => p (e ω)) = ν.pr p :=
  Fintype.sum_equiv e _ _ fun ω => by rw [h]
theorem pr_not (p : Ω → Prop) : μ.pr (fun ω => ¬ p ω) = 1 - μ.pr p := by
  rw [← μ.one, pr, pr, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ω _ => by by_cases h : p ω <;> simp [h]
theorem pr_le_one (p : Ω → Prop) : μ.pr p ≤ 1 := by
  have := μ.pr_nonneg (fun ω => ¬ p ω); rw [pr_not] at this; linarith
theorem pr_or (p q : Ω → Prop) : μ.pr (fun ω => p ω ∨ q ω) ≤ μ.pr p + μ.pr q := by
  rw [pr, pr, pr, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ => by
    by_cases hp : p ω <;> by_cases hq : q ω <;> simp [hp, hq, μ.nn]
theorem pr_union {ι : Type} (s : Finset ι) (p : ι → Ω → Prop) :
    μ.pr (fun ω => ∃ i ∈ s, p i ω) ≤ ∑ i ∈ s, μ.pr (p i) := by
  induction s using Finset.induction_on with
  | empty => simp [pr]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (μ.pr_mono (q := fun ω => p i ω ∨ ∃ j ∈ s, p j ω) (by simp)).trans
      ((μ.pr_or _ _).trans (by linarith))
theorem pr_prod (ν : Law Ω') (p : Ω × Ω' → Prop) :
    (μ.prod ν).pr p = ∑ x, μ.w x * ν.pr (fun y => p (x, y)) := by
  simp only [pr, prod, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero]
/-- a bound that holds given each value of the first part holds -/
theorem pr_prod_le (ν : Law Ω') (p : Ω × Ω' → Prop) {δ : ℝ}
    (h : ∀ x, ν.pr (fun y => p (x, y)) ≤ δ) : (μ.prod ν).pr p ≤ δ := by
  rw [pr_prod]
  calc _ ≤ ∑ x, μ.w x * δ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nn x)
    _ = δ := by rw [← Finset.sum_mul, μ.one, one_mul]
theorem pr_iid_all (N : ℕ) (p : Ω → Prop) : (μ.iid N).pr (fun x => ∀ i, p (x i)) = μ.pr p ^ N := by
  have := Fintype.prod_sum (fun (_ : Fin N) x => if p x then μ.w x else 0)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [pr, pr, this]
  exact Finset.sum_congr rfl fun x _ => by simp [iid, Fintype.prod_ite_zero]

/-- disjoint sets B_j, at most v points asked: sum_j Pr[V asks B_j] ≤ v -/
theorem sum_hit_le {ι : Type} [Fintype ι] (A : Ω → Finset P) (B : Ω → ι → Set P) (v : ℕ)
    (hA : ∀ ω, (A ω).card ≤ v) (hB : ∀ ω i j x, x ∈ B ω i → x ∈ B ω j → i = j) :
    ∑ j, μ.pr (fun ω => ∃ x ∈ A ω, x ∈ B ω j) ≤ v := by
  simp only [pr]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ ω, (v:ℝ) * μ.w ω := Finset.sum_le_sum fun ω _ => ?_
    _ = v := by rw [← Finset.mul_sum, μ.one, mul_one]
  refine le_trans (le_of_eq (b := ∑ _j ∈ Finset.univ.filter (fun j => ∃ x ∈ A ω, x ∈ B ω j), μ.w ω)
    (by rw [Finset.sum_filter]; congr!)) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (μ.nn ω)
  norm_cast
  refine le_trans (Finset.card_le_card_of_forall_subsingleton (fun j x => x ∈ B ω j) ?_ ?_) (hA ω)
  · intro j hj; exact (Finset.mem_filter.1 hj).2
  · intro x _ i hi j hj; exact hB ω i j x hi.2 hj.2

/-- the same for a uniform slot j -/
theorem unif_hit_le {K : ℕ} [NeZero K] (A : Ω → Finset P) (B : Ω → Fin K → Set P) (v : ℕ)
    (hA : ∀ ω, (A ω).card ≤ v) (hB : ∀ ω i j x, x ∈ B ω i → x ∈ B ω j → i = j) :
    ((unif (Fin K)).prod μ).pr (fun z => ∃ x ∈ A z.2, x ∈ B z.2 z.1) ≤ v / K := by
  rw [pr_prod]
  simp only [unif, ← Finset.mul_sum, Fintype.card_fin]
  rw [div_mul_eq_mul_div, one_mul]
  gcongr
  exact μ.sum_hit_le A B v hA hB
end Law
open Law

/-- B_j ⊆ C_(j+1) \ C_j with C increasing -/
theorem first_time_unique {P : Type} (C B : ℕ → Set P) (hC : Monotone C) (h : ∀ j, B j ⊆ C (j+1) \ C j)
    (i j : ℕ) (x : P) (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by
  rcases lt_trichotomy i j with e | e | e
  · exact absurd (hC e (h i hi).1) (h j hj).2
  · exact e
  · exact absurd (hC e (h j hj).1) (h i hi).2

theorem d_bound {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) {N : ℕ} (hN : 0 < N) :
    d * (1 - d) ^ N < 1 / (Real.exp 1 * N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rcases h0.eq_or_lt with rfl | hd
  · simp; positivity
  have a1 : 1 - d < Real.exp (-d) := by
    have := Real.add_one_lt_exp (x := -d) (by linarith); linarith
  have a2 : (1 - d) ^ N < Real.exp (-d) ^ N := pow_lt_pow_left₀ a1 (by linarith) hN.ne'
  have a3 : N * d ≤ Real.exp (N * d - 1) := by have := Real.add_one_le_exp (N * d - 1); linarith
  rw [lt_div_iff₀ (by positivity)]
  calc d * (1 - d) ^ N * (Real.exp 1 * N) < d * Real.exp (-d) ^ N * (Real.exp 1 * N) := by gcongr
    _ = (N * d) * (Real.exp (-d) ^ N * Real.exp 1) := by ring
    _ ≤ Real.exp (N * d - 1) * (Real.exp (-d) ^ N * Real.exp 1) := by gcongr
    _ = 1 := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; simp

variable {Ω Om P : Type} [Fintype Ω] [Fintype Om]

/-- the real run and N decoys iid: some point of S is asked by the real run and by no decoy -/
theorem decoy_miss (ν : Law Om) (asks : Om → Set P) (S : Finset P) {m N : ℕ} (hS : S.card ≤ m)
    (hN : 0 < N) :
    (ν.prod (ν.iid N)).pr (fun z => ∃ x ∈ S, x ∈ asks z.1 ∧ ∀ i, x ∉ asks (z.2 i))
      ≤ m / (Real.exp 1 * N) := by
  refine (pr_union _ S _).trans ?_
  calc _ ≤ ∑ x ∈ S, 1 / (Real.exp 1 * N) := Finset.sum_le_sum fun x _ => ?_
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]; gcongr
  refine le_trans (le_of_eq ?_) (d_bound (ν.pr_nonneg fun o => x ∈ asks o) (ν.pr_le_one _) hN).le
  rw [pr_prod, ← pr_not, ← pr_iid_all, pr, Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases h : x ∈ asks o
  · simp [h]
  · simp [h, pr]

/-- V asks a point of D_j that is in no public run (Pub j ⊇ D_k, k < j) -/
theorem decoy_miss_core {K : ℕ} [NeZero K] (μ : Law Ω) (A : Ω → Finset P) (v : ℕ)
    (hA : ∀ ω, (A ω).card ≤ v) (D Pub : Ω → Fin K → Set P)
    (hP : ∀ ω j k, k < j → D ω k ⊆ Pub ω j) :
    ((unif (Fin K)).prod μ).pr (fun z => ∃ x ∈ A z.2, x ∈ D z.2 z.1 \ Pub z.2 z.1) ≤ v / K := by
  refine μ.unif_hit_le A (fun ω j => D ω j \ Pub ω j) v hA fun ω i j x hi hj => ?_
  rcases lt_trichotomy i j with e | e | e
  · exact absurd (hP ω j i e hi.1) hj.2
  · exact e
  · exact absurd (hP ω i j e hj.1) hi.2

/-- hk is decoy_miss given (O, xi, D_j) with S = D_j, m = Mt, N = N0 -/
theorem decoy_count_core {K : ℕ} [NeZero K] (μ : Law Ω) (A : Ω → Finset P) (v : ℕ)
    (hA : ∀ ω, (A ω).card ≤ v) (D Pub : Ω → Fin K → Set P) (Mt N0 : ℕ) (e : ℝ) (he : 0 < e)
    (hN : K * Mt / e ≤ N0) (hN0 : 0 < N0)
    (hk : ∀ j k, k ≠ j → μ.pr (fun ω => ∃ x ∈ D ω j, x ∈ D ω k ∧ x ∉ Pub ω j)
      ≤ Mt / (Real.exp 1 * N0)) :
    ((unif (Fin K)).prod μ).pr (fun z => ∃ x ∈ A z.2, x ∈ D z.2 z.1 \ Pub z.2 z.1)
      ≤ v / K + e := by
  have h1 := μ.unif_hit_le A (fun ω j => {x | x ∈ D ω j ∧ ∀ k, k ≠ j → x ∉ D ω k}) v hA
    fun ω i j x hi hj => by_contra fun e => hj.2 i e hi.1
  have h2 : ((unif (Fin K)).prod μ).pr (fun z => ∃ k ∈ Finset.univ.erase z.1,
      ∃ x ∈ D z.2 z.1, x ∈ D z.2 k ∧ x ∉ Pub z.2 z.1) ≤ e := by
    refine pr_prod_le _ _ _ fun j => (μ.pr_union (Finset.univ.erase j)
      fun k ω => ∃ x ∈ D ω j, x ∈ D ω k ∧ x ∉ Pub ω j).trans ?_
    have hN' : (0:ℝ) < N0 := by exact_mod_cast hN0
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    calc _ ≤ ∑ k ∈ Finset.univ.erase j, (Mt:ℝ) / (Real.exp 1 * N0) :=
          Finset.sum_le_sum fun k hk' => hk j k (Finset.ne_of_mem_erase hk')
      _ ≤ K * (Mt / (1 * N0)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          simpa using Finset.card_le_univ (Finset.univ.erase j)
      _ ≤ e := by
          rw [div_le_iff₀ he] at hN
          rw [one_mul, ← mul_div_assoc, div_le_iff₀ hN']; linarith
  refine le_trans (pr_mono _ ?_) ((pr_or _ _ _).trans (add_le_add h1 h2))
  rintro ⟨j, ω⟩ ⟨x, hx, hD, hP⟩
  by_cases h : ∀ k, k ≠ j → x ∉ D ω k
  · exact Or.inl ⟨x, hx, hD, h⟩
  · push Not at h
    obtain ⟨k, hk, hx⟩ := h
    exact Or.inr ⟨k, by simp [hk], x, hD, hx, hP⟩

/-- non-vacuity: iid laws are exchangeable -/
example (ν : Law Om) (N : ℕ) (σ : Equiv.Perm (Fin (N+1))) (x) :
    (ν.iid (N+1)).w (x ∘ σ) = (ν.iid (N+1)).w x := Equiv.prod_comp σ (fun i => ν.w (x i))

#print axioms Law.unif_hit_le
#print axioms first_time_unique
#print axioms d_bound
#print axioms decoy_miss
#print axioms decoy_miss_core
#print axioms decoy_count_core
end IncrementalProofs
