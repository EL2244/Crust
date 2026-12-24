import IncrementalProofs.PublicCoinFragments
/-! Tables, multilinear extension, vector polynomials, root bounds. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {a : ℕ}

def eqw (r : Fin a → K) (y : Fin a → Bool) : K := ∏ i, (if y i then r i else 1 - r i)
def ext (u : (Fin a → Bool) → V) (r : Fin a → K) : V := ∑ y, eqw r y • u y
/-- a Boolean row as a point of K^a -/
def bv (y : Fin a → Bool) : Fin a → K := fun i => if y i then 1 else 0
/-- fold of the first coordinate at c -/
def fold1 (c : K) (u : (Fin (a+1) → Bool) → V) : (Fin a → Bool) → V :=
  fun y => (1 - c) • u (Fin.cons false y) + c • u (Fin.cons true y)

theorem sum_cons {M : Type} [AddCommMonoid M] (f : (Fin (a+1) → Bool) → M) :
    ∑ y, f y = ∑ y : Fin a → Bool, (f (Fin.cons false y) + f (Fin.cons true y)) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type_right]
  simp [Fin.consEquiv, add_comm]

theorem eqw_cons (c : K) (r : Fin a → K) (b : Bool) (y : Fin a → Bool) :
    eqw (Fin.cons c r : Fin (a+1) → K) (Fin.cons b y) = (if b then c else 1 - c) * eqw r y := by
  simp [eqw, Fin.prod_univ_succ]

theorem bv_cons (b : Bool) (y : Fin a → Bool) :
    (bv (Fin.cons b y) : Fin (a+1) → K) = Fin.cons (if b then 1 else 0) (bv y) := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [bv]

theorem ext_cons (u : (Fin (a+1) → Bool) → V) (c : K) (r : Fin a → K) :
    ext u (Fin.cons c r : Fin (a+1) → K) = ext (fold1 c u) r := by
  unfold ext fold1
  rw [sum_cons]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [eqw_cons, smul_add, smul_smul, mul_comm]; simp [mul_comm]

theorem ext_zero_dim (u : (Fin 0 → Bool) → V) (r : Fin 0 → K) (y) : ext u r = u y := by
  unfold ext eqw; simp; congr; exact Subsingleton.elim _ _

theorem eqw_bv (x y : Fin a → Bool) : eqw (bv x : Fin a → K) y = if y = x then 1 else 0 := by
  unfold eqw bv
  split_ifs with h
  · subst h; exact Finset.prod_eq_one fun i _ => by cases y i <;> simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all

theorem ext_bv (u : (Fin a → Bool) → V) (x : Fin a → Bool) : ext u (bv x : Fin a → K) = u x := by
  simp [ext, eqw_bv]

theorem sum_eqw (r : Fin a → K) : ∑ y, eqw r y = 1 := by
  unfold eqw
  have := Finset.prod_univ_sum (fun _ : Fin a => (Finset.univ : Finset Bool))
    (fun i b => if b then r i else 1 - r i)
  simp only [Fintype.piFinset_univ] at this
  rw [← this]; simp

/-- a V-valued polynomial message of degree < n, by coefficients -/
def ev {n : ℕ} (p : Fin n → V) (X : K) : V := ∑ i : Fin n, X ^ (i : ℕ) • p i

/-- two different messages of degree ≤ d agree on at most d points -/
theorem card_ev_eq [Fintype K] {d : ℕ} {p q : Fin (d+1) → V} (h : p ≠ q) :
    (Finset.univ.filter fun X : K => ev p X = ev q X).card ≤ d := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K (sub_ne_zero.2 hi)
  let P : Polynomial K := ∑ j : Fin (d+1), Polynomial.monomial (j : ℕ) (φ (p j - q j))
  have hc : P.coeff i = φ (p i - q i) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i] <;> simp +contextual [Fin.val_inj]
  have hP : P ≠ 0 := fun e => hφ (by rw [← hc, e]; simp)
  have hd : P.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 j.2)
  refine le_trans (Finset.card_le_card (t := P.roots.toFinset) fun X hX => ?_)
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hd))
  have e := (Finset.mem_filter.1 hX).2
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
  have : φ (ev p X - ev q X) = 0 := by rw [e]; simp
  rw [← this]
  simp [P, ev, Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib, mul_comm, mul_sub]

theorem dens_ev_eq [Fintype K] {d : ℕ} {p q : Fin (d+1) → V} (h : p ≠ q) :
    dens (fun X : K => ev p X = ev q X) ≤ (d : ℝ) / Fintype.card K := by
  unfold dens; gcongr; convert card_ev_eq h

theorem dens_cons [Fintype K] (p : (Fin (a+1) → K) → Prop) :
    dens p = (∑ c : K, dens (fun r : Fin a → K => p (Fin.cons c r))) / Fintype.card K := by
  unfold dens
  rw [← Finset.sum_div, div_div]
  congr 1
  · simp only [Finset.card_filter]; push_cast
    rw [← (Fin.consEquiv (fun _ => K)).sum_comp, Fintype.sum_prod_type]; rfl
  · simp [pow_succ]

theorem dens_le_one {C : Type} [Fintype C] (p : C → Prop) : dens p ≤ 1 := by
  unfold dens
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (by positivity)

/-- Schwartz-Zippel for multilinear extensions: different tables agree on ≤ a/|K| of the points -/
theorem dens_ext_eq [Fintype K] : ∀ {a : ℕ} {u v : (Fin a → Bool) → V}, u ≠ v →
    dens (fun r : Fin a → K => ext u r = ext v r) ≤ (a : ℝ) / Fintype.card K
  | 0, u, v, h => by
      rw [dens_false]; · simp
      intro r e; apply h; funext y; rwa [ext_zero_dim _ _ y, ext_zero_dim _ _ y] at e
  | a+1, u, v, h => by
      have hK : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
      rw [dens_cons]; gcongr
      have uniq : ∀ c c' : K, fold1 c u = fold1 c v → fold1 c' u = fold1 c' v → c = c' := by
        intro c c' e e'
        by_contra hn; apply h
        have key : ∀ y, u (Fin.cons false y) = v (Fin.cons false y) ∧
            u (Fin.cons true y) = v (Fin.cons true y) := by
          intro y
          have e1 := congrFun e y; have e2 := congrFun e' y
          simp only [fold1] at e1 e2
          have hn' : c - c' ≠ 0 := sub_ne_zero.2 hn
          constructor
          · apply smul_right_injective V hn'
            linear_combination (norm := module) c • e2 - c' • e1
          · apply smul_right_injective V hn'
            linear_combination (norm := module) (1 - c') • e1 - (1 - c) • e2
        funext y
        rw [← Fin.cons_self_tail y]
        cases y 0
        · exact (key _).1
        · exact (key _).2
      have : ∀ c : K, dens (fun r : Fin a → K => ext u (Fin.cons c r : Fin (a+1) → K) = ext v (Fin.cons c r : Fin (a+1) → K))
          ≤ (if fold1 c u = fold1 c v then 1 else 0) + (a:ℝ) / Fintype.card K := by
        intro c
        simp only [ext_cons]
        split_ifs with e
        · exact (dens_le_one _).trans (le_add_of_nonneg_right (by positivity))
        · simpa using dens_ext_eq e
      refine (Finset.sum_le_sum fun c _ => this c).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_boole]
      have h1 : ((Finset.univ.filter fun c : K => fold1 c u = fold1 c v).card : ℝ) ≤ 1 := by
        exact_mod_cast Finset.card_le_one.2 fun c hc c' hc' =>
          uniq c c' (Finset.mem_filter.1 hc).2 (Finset.mem_filter.1 hc').2
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hK.ne']; push_cast; linarith

#print axioms dens_ev_eq
#print axioms dens_ext_eq
end IncrementalProofs
