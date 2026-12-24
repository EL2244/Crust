import Moulin.Statement.Locks
import Moulin.Proof.CoverAlgebra
import Moulin.Proof.Select
/-! # The algebra of the locks

`Ext` has at most two roots among distinct points, so `2m` of the `2m + 2` rows of a lock carry a unit whenever the check
value is not 0, and all rows do when the value of the polynomial is not 0. On those rows the lock is a Vandermonde matrix
times an invertible diagonal, so it takes every value equally often. -/
noncomputable section
namespace Moulin.Locks
open Classical Common Finset Function Polynomial Moulin.Proof

theorem point_inj' {i j : ℕ} (hi : i + 1 < P) (hj : j + 1 < P) (h : point i = point j) : i = j := by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  omega
theorem point_rows {m : ℕ} (hm : m ≤ 2 ^ 32) : Injective fun i : Fin (2 * m + 2) => point i := fun i j e =>
  Fin.ext (point_inj' (by have := i.2; unfold P; omega) (by have := j.2; unfold P; omega) e)

theorem extend_sub (a b : F) (x : Fp) : extend (a - b) x = extend a x - extend b x := by
  simp only [extend, map_sub, Pi.sub_apply, mul_sub, sum_sub_distrib]
theorem extend_smul (c : Fp) (a : F) (x : Fp) : extend (algebraMap Fp F c * a) x = c * extend a x := by
  simp only [extend, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun b _ => by ring

/-- If `Ext` of `v` vanishes at three distinct points, `v` is 0. -/
theorem eq_zero_of_three' {ι : Type} (pt : ι → Fp) (hpt : Injective pt) {v : F} (Z : Finset ι) (hZ : 3 ≤ #Z)
    (h : ∀ i ∈ Z, extend v (pt i) = 0) : v = 0 := by
  have hp : Cover.extPoly v = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero Z hpt.injOn ?_ fun i hi =>
      (Cover.extend_eq_eval _ _).symm.trans (h i hi)
    refine (Lagrange.degree_interpolate_lt _ Cover.point_three.injOn).trans_le ?_
    rw [card_univ, Fintype.card_fin]; exact_mod_cast hZ
  refine coords.map_eq_zero_iff.1 (funext fun i => ?_)
  rw [← Cover.extend_point v i, Cover.extend_eq_eval, hp, eval_zero]; rfl

theorem element_coords (δ : F) (f : Fp) (j : ℕ) : coords (element δ f j) = ![extend δ (point j), f, 0] := by
  rw [← LinearEquiv.eq_symm_apply, Cover.coords_symm]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Algebra.smul_def, element, Y, mul_comm]
  rw [map_zero]; ring
theorem element_eq_zero {δ : F} {f : Fp} {j : ℕ} : element δ f j = 0 ↔ extend δ (point j) = 0 ∧ f = 0 := by
  rw [← coords.map_eq_zero_iff, element_coords]
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]

/-- Unless both parts are 0, `2m` distinct rows have an element other than 0. -/
theorem exists_rows {m : ℕ} (hm : m ≤ 2 ^ 32) {δ : F} {f : Fp} (h : δ ≠ 0 ∨ f ≠ 0) :
    ∃ e : Fin (2 * m) → Fin (2 * m + 2), Injective e ∧ ∀ j, element δ f (e j) ≠ 0 := by
  have h1 : #{i : Fin (2 * m + 2) | element δ f i = 0} < 3 := by
    refine not_le.1 fun h3 => ?_
    rcases h with hδ | hf
    · exact hδ (eq_zero_of_three' _ (point_rows hm) _ h3 fun i hi => (element_eq_zero.1 (mem_filter.1 hi).2).1)
    · obtain ⟨i, hi⟩ : ({i : Fin (2 * m + 2) | element δ f i = 0} : Finset _).Nonempty := card_pos.1 (by omega)
      exact hf (element_eq_zero.1 (mem_filter.1 hi).2).2
  have h2 := card_filter_add_card_filter_not (s := univ) fun i : Fin (2 * m + 2) => element δ f i = 0
  rw [card_univ, Fintype.card_fin] at h2
  have h3 : 2 * m ≤ #{i : Fin (2 * m + 2) | ¬ element δ f i = 0} := by omega
  exact ⟨fun j => orderEmbOfCardLe _ h3 j, (orderEmbOfCardLe _ h3).injective,
    fun j => (mem_filter.1 (orderEmbOfCardLe_mem _ h3 j)).2⟩

theorem gather_add (m : ℕ) (x x' : Fin (2 * m + 2) → F) : gather m (x + x') = gather m x + gather m x' := by
  funext ι; simp only [gather, Pi.add_apply, mul_add, sum_add_distrib]

theorem gather_onto {m : ℕ} (hm : m ≤ 2 ^ 32) {δ : F} {f : Fp} (h : δ ≠ 0 ∨ f ≠ 0) :
    Surjective fun Δ : Fin (2 * m + 2) → F => gather m fun j => Δ j * element δ f j := fun τ => by
  obtain ⟨e, he, hne⟩ := exists_rows hm h
  have hpt : Injective ((fun i : Fin (2 * m + 2) => algebraMap Fp F (point i)) ∘ e) :=
    ((algebraMap Fp F).injective.comp (point_rows hm)).comp he
  obtain ⟨β, hβ⟩ := Cover.powers_onto (fun i : Fin (2 * m + 2) => algebraMap Fp F (point i))
    (fun i => element δ f i) e hpt hne τ
  refine ⟨β, funext fun ι => ?_⟩
  simp only [gather, map_pow]
  rw [← hβ ι]; exact sum_congr rfl fun i _ => by ring
theorem gather_zero_element {m : ℕ} (Δ : Fin (2 * m + 2) → F) : gather m (fun j => Δ j * element 0 0 j) = 0 := by
  have (j : ℕ) : element 0 0 j = 0 := element_eq_zero.2 ⟨Cover.extend_zero _, rfl⟩
  funext ι; simp [gather, this]
theorem hides : Hides := fun m hm δ f => by
  refine ⟨fun hδ hf Δ => by subst hδ hf; exact gather_zero_element Δ, fun h => ?_⟩
  refine map_unif_onto (AddMonoidHom.mk' (fun Δ : Fin (2 * m + 2) → F => gather m fun j => Δ j * element δ f j)
    fun a b => ?_) (gather_onto hm h)
  funext ι; simp only [gather, Pi.add_apply, add_mul, mul_add, sum_add_distrib]

theorem vanishes : Vanishes := fun J x hJ hx => by
  rw [lockPoly, eval_list_prod, List.prod_eq_zero_iff, List.map_map, List.mem_map]
  constructor
  · rintro ⟨j, hj, e⟩
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero] at e
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt (by unfold P; omega), Nat.mod_eq_of_lt (by have := hJ j hj; unfold P; omega)] at this
    exact this ▸ hj
  · intro h; exact ⟨x, h, by simp⟩

theorem check : Check := fun v v' δ₂ u h => by
  have hc : algebraMap Fp F (v - v') ≠ 0 := (map_ne_zero_iff _ (algebraMap Fp F).injective).2 (sub_ne_zero.2 h)
  let e : F ≃ F := (Equiv.mulLeft₀ _ hc).trans (Equiv.addRight (δ₂ - u))
  have : (fun Δ => (algebraMap Fp F v * Δ - u) + δ₂ - algebraMap Fp F v' * Δ) = e := funext fun Δ => by
    change _ = algebraMap Fp F (v - v') * Δ + (δ₂ - u); rw [map_sub]; ring
  rw [this]; ext b
  rw [← mean_point, mean_map, mean_unif_equiv e (fun x => if x = b then (1 : ENNReal) else 0), mean_point]

theorem oneOpens : OneOpens := fun ρ hρ v cel hcel l => by
  have : Fact (Intervals.Wide ρ) := ⟨by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl <;> norm_num [Intervals.Wide, Row.small, Row.large]⟩
  obtain ⟨m', n, l', ml, hn, tot, n6, m7, l1, l2, s1, s2, adm⟩ := Select.shape (ρ := ρ) v
  have ha := (Select.top_run (ρ := ρ) v).1
  obtain ⟨-, apart, len1, len2, -⟩ := Select.holds (ρ := ρ) v
  have o0 : Select.Opens ρ v 0 cel ↔ arg cel 0 ∈ set ρ v 0 := by simp [Select.Opens, arg, set]
  have o1 : Select.Opens ρ v 1 cel ↔ arg cel 1 ∈ set ρ v 1 := by simp [Select.Opens, arg, set]
  have no : ¬ (Select.Opens ρ v 0 cel ∧ Select.Opens ρ v 1 cel) := fun h => by
    have := apart 0 1 cel h.1 h.2; exact absurd this (by decide)
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · fin_cases l
    · show arg cel 0 ∈ set ρ v 0 ↔ _
      rw [← o0, outcome]; by_cases h0 : Select.Opens ρ v 0 cel <;> simp [h0]
    · show arg cel 1 ∈ set ρ v 1 ↔ _
      rw [← o1, outcome]
      by_cases h0 : Select.Opens ρ v 0 cel <;> by_cases h1 : Select.Opens ρ v 1 cel <;> simp [h0, h1]
      exact no ⟨h0, h1⟩
  · fin_cases l <;> simpa [set] using ‹_›
  · fin_cases l
    · simp only [set] at hj
      obtain ⟨i, -, rfl⟩ := (s1 j).1 hj
      exact Nat.mod_lt _ (by norm_num)
    · simp only [set] at hj
      obtain ⟨i, -, rfl⟩ := (s2 j).1 hj
      have : Select.down (Select.top ρ v) (m' + 8 * i) < 120 := Nat.mod_lt _ (by norm_num)
      omega

theorem check_add {κ : Type} [Fintype κ] (c : Claim κ) (S S' : RowShare κ) : c.check (S + S') = c.check S + c.check S' := by
  simp only [Claim.check, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib]; ring
theorem lock_add {m : ℕ} (ρ : Row) (v' : Fp) (δ₂ : F) (l : Fin 2) (S S' : Shares m) :
    (S + S').lock ρ v' δ₂ l = S.lock ρ v' δ₂ l + S'.lock ρ v' δ₂ l := by
  funext ι; simp only [Shares.lock, gather, Prod.snd_add, Pi.add_apply, check_add, mul_add, sum_add_distrib]
theorem second_add {m : ℕ} (S S' : Shares m) : (S + S').second = S.second + S'.second := by
  simp only [Shares.second, Prod.fst_add, Prod.snd_add]; abel
theorem lock_sub {m : ℕ} (ρ : Row) (v' : Fp) (δ₂ : F) (l : Fin 2) (S S' : Shares m) :
    (S - S').lock ρ v' δ₂ l = S.lock ρ v' δ₂ l - S'.lock ρ v' δ₂ l := by
  rw [eq_sub_iff_add_eq, ← lock_add, sub_add_cancel]
theorem second_sub {m : ℕ} (S S' : Shares m) : (S - S').second = S.second - S'.second := by
  rw [eq_sub_iff_add_eq, ← second_add, sub_add_cancel]

theorem natDegree_lockPoly (J : List ℕ) : (lockPoly J).natDegree ≤ J.length := by
  refine (natDegree_list_prod_le _).trans (le_of_eq ?_)
  simp only [List.map_map, Function.comp_def, natDegree_X_sub_C, List.map_const', List.sum_replicate, smul_eq_mul,
    mul_one]
theorem eval_lockPoly {J : List ℕ} (hJ : J.length ≤ 7) (x : Fp) :
    (lockPoly J).eval x = (lockPoly J).coeff 0 + ∑ e : Fin 7, (lockPoly J).coeff (e.val + 1) * x ^ (e.val + 1) := by
  rw [eval_eq_sum_range' (n := 8) (by have := natDegree_lockPoly J; omega), sum_range_succ', Fin.sum_univ_eq_sum_range
    (fun e => (lockPoly J).coeff (e + 1) * x ^ (e + 1)) 7]
  simp only [pow_zero, mul_one, add_comm]

/-- The check share of a lock row, on the total, is the key times the row's element. -/
theorem check_total {m : ℕ} (ρ : Row) (v' : Fp) (δ₂ : F) (l : Fin 2) (v : Fp) (cel : ℕ) (K : Keys m)
    (h7 : (set ρ v' l).length ≤ 7) (j : Fin (2 * m + 2)) :
    (claim ρ v' δ₂ l j).check ((total v cel K).2.2 l j) =
      K.2.2 l j * element (K.2.1 + δ₂ - algebraMap Fp F v' * K.1) ((lockPoly (set ρ v' l)).eval (arg cel l : Fp)) j := by
  simp only [Claim.check, claim, total, masks]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, element, eval_lockPoly h7, extend_sub, extend_smul, Cover.extend_add, map_add,
    map_sub, map_mul, map_sum, map_pow]
  have key : ∀ a b : Fin 7 → F, ∑ i, Y * a i * (b i * K.2.2 l j) = K.2.2 l j * Y * ∑ i, a i * b i := fun a b => by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [key]
  ring

theorem sums : Sums := fun m ρ v' δ₂ l =>
  ⟨fun S S' => ⟨second_add S S', lock_add ρ v' δ₂ l S S'⟩, fun v cel K h7 =>
    ⟨rfl, funext fun ι => by simp only [Shares.lock, gather, check_total ρ v' δ₂ l v cel K h7]⟩⟩

theorem figure : Figure := fun n q hn hq => by
  have hn' : (n : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hn
  have hq' : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  calc (n : ℝ) / P ^ 3 + q / P ^ 6 ≤ 2 ^ 60 / P ^ 3 + 2 ^ 180 / P ^ 6 := by gcongr
    _ ≤ 1.22 / 2 ^ 72 := by norm_num [P]
end Moulin.Locks
