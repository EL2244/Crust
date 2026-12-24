import Graupel.Seeded.Statement
/-! # Places, the polynomials of the pieces, and unique decoding over a ring -/
noncomputable section
namespace Graupel.Seeded
open Classical Finset Matrix Polynomial
variable {N M e f n : ℕ}

theorem Large.isUnit (h : Large N M) {k : ℕ} (h0 : 0 < k) (hk : k ≤ N) : IsUnit (k : ZMod M) := by
  rw [ZMod.isUnit_iff_coprime]
  refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
  have := h p hp h2
  have := Nat.le_of_dvd h0 h1
  omega

theorem Large.place_unit (h : Large N M) (i : Fin N) : IsUnit (place i : ZMod M) := by
  have := h.isUnit (k := i + 1) (by omega) (by omega)
  simpa [place] using this

theorem Large.sub_unit (h : Large N M) {i j : Fin N} (hij : i ≠ j) : IsUnit (place i - place j : ZMod M) := by
  have key : ∀ a b : Fin N, (b : ℕ) < a → IsUnit (place a - place b : ZMod M) := fun a b hab => by
    have := h.isUnit (k := a - b) (by omega) (by omega)
    rw [Nat.cast_sub hab.le] at this
    simpa [place] using this
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h1
  · rw [← neg_sub]; exact (key j i h1).neg
  · exact key i j h1

/-- A polynomial of degree below the number of its roots is zero, if the differences of the roots are units. -/
theorem zero_of_roots {R ι : Type} [CommRing R] (x : ι → R) (D : Finset ι) :
    ∀ p : R[X], (∀ i ∈ D, ∀ j ∈ D, i ≠ j → IsUnit (x i - x j)) → p.degree < #D → (∀ i ∈ D, p.eval (x i) = 0) → p = 0 := by
  induction D using Finset.induction_on with
  | empty => intro p _ hp _; simpa using hp
  | insert a D ha ih =>
    intro p hu hp hr
    by_contra h0
    have : Nontrivial R := Nontrivial.of_polynomial_ne h0
    have hm : (X - C (x a)).Monic := monic_X_sub_C _
    have hroot : p.IsRoot (x a) := hr a (mem_insert_self _ _)
    have hfac := mul_divByMonic_eq_iff_isRoot.2 hroot
    have hlt : (p /ₘ (X - C (x a))).degree < p.degree :=
      degree_divByMonic_lt p (X - C (x a)) h0 (by rw [degree_X_sub_C]; exact zero_lt_one)
    have hq : p /ₘ (X - C (x a)) = 0 := by
      refine ih _ (fun i hi j hj => hu i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) ?_ fun i hi => ?_
      · rw [card_insert_of_notMem ha, degree_eq_natDegree h0] at hp
        have h1 : p.natDegree ≤ #D := by
          have : p.natDegree < #D + 1 := by exact_mod_cast hp
          omega
        rw [degree_eq_natDegree h0] at hlt
        exact hlt.trans_le (by exact_mod_cast h1)
      · have h1 := hr i (mem_insert_of_mem hi)
        rw [← hfac, eval_mul, eval_sub, eval_X, eval_C] at h1
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        exact (hu i (mem_insert_of_mem hi) a (mem_insert_self _ _) hne).mul_right_eq_zero.1 h1
    exact h0 (by rw [← hfac, hq, mul_zero])

/-- Two polynomials of degree at most `e` that agree at `e + 1` places are equal. -/
theorem Large.eq_of_places (h : Large N M) {p p' : (ZMod M)[X]} (hp : p.natDegree ≤ e) (hp' : p'.natDegree ≤ e)
    (D : Finset (Fin N)) (hD : e + 1 ≤ #D) (hv : ∀ i ∈ D, p.eval (place i) = p'.eval (place i)) : p = p' := by
  refine sub_eq_zero.1 (zero_of_roots place D _ (fun i _ j _ hij => h.sub_unit hij) ?_ fun i hi => ?_)
  · have h1 : (p - p').natDegree ≤ e := (natDegree_sub_le _ _).trans (max_le hp hp')
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : (p - p').natDegree < #D))
  · rw [eval_sub, hv i hi, sub_self]

theorem g_zero (B : Finset (Fin N)) : (g M B).eval 0 = 1 := by simp [g, eval_prod]

theorem g_mem (h : Large N M) {B : Finset (Fin N)} {i : Fin N} (hi : i ∈ B) : (g M B).eval (place i) = 0 := by
  rw [g, eval_prod]
  exact prod_eq_zero hi (by simp [ZMod.inv_mul_of_unit _ (h.place_unit i)])

theorem g_natDegree (B : Finset (Fin N)) : (g M B).natDegree ≤ #B := by
  unfold g
  refine (natDegree_prod_le _ _).trans ?_
  rw [card_eq_sum_ones]
  refine sum_le_sum fun b _ => (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

namespace Scheme
variable {S : Scheme N e f} (m : S.Messages)

theorem point_eq (s : S.Step) (i : Fin N) (t : S.Values) :
    point m s i t = ∑ B ∈ S.sets, (g (S.modulus s) B).eval (place i) • m s B t := by
  rw [point, sum_filter]
  refine sum_congr rfl fun B _ => ?_
  by_cases hi : i ∈ B
  · simp [hi, g_mem (S.large s) hi]
  · simp [hi]

/-- The polynomials on which the images of the points lie. -/
def curve (s : S.Step) (F : S.Map s n) (t : S.Values) : Fin n → (ZMod (S.modulus s))[X] :=
  fun a => ∑ B ∈ S.sets, C ((F *ᵥ m s B t) a) * g (S.modulus s) B

theorem curve_natDegree (s : S.Step) (F : S.Map s n) (t : S.Values) (a : Fin n) : (curve m s F t a).natDegree ≤ e :=
  natDegree_sum_le_of_forall_le _ _ fun B hB =>
    (natDegree_C_mul_le _ _).trans ((g_natDegree B).trans (S.small B hB))

theorem curve_place (s : S.Step) (F : S.Map s n) (t : S.Values) (i : Fin N) :
    valueAt (curve m s F t) (place i) = F *ᵥ point m s i t := by
  funext a
  rw [point_eq, mulVec_sum]
  simp [valueAt, curve, eval_finsetSum, mulVec_smul, mul_comm]

theorem curve_zero (s : S.Step) (F : S.Map s n) (t : S.Values) :
    valueAt (curve m s F t) 0 = F *ᵥ ∑ B ∈ S.sets, m s B t := by
  funext a
  rw [mulVec_sum]
  simp [valueAt, curve, eval_finsetSum, g_zero]

variable {m}
theorem Reads.point (h : Reads m) {s D t t'} (hr : S.ready s D t) (ht : ∀ k ∈ D, t' k = t k) (i : Fin N) :
    point m s i t' = point m s i t :=
  sum_congr rfl fun B _ => by rw [h s D t t' hr ht B]
end Scheme

theorem pointSplits : PointSplits := by
  intro N e f S m B hB s i t
  refine ⟨?_, g_mem (S.large s)⟩
  rw [Scheme.point_eq, Scheme.point_eq, ← add_sum_erase _ _ hB, ← add_sum_erase _ _ hB, if_pos rfl, smul_zero, zero_add,
    add_comm]
  congr 1
  exact sum_congr rfl fun B' hB' => by rw [if_neg (ne_of_mem_erase hB')]

theorem trueValues : TrueValues := by
  intro N e f S m rank h
  let step : ℕ → S.Values := fun n => (fun t s => ∑ B ∈ S.sets, m s B t)^[n] fun _ => 0
  have next : ∀ n s, step (n + 1) s = ∑ B ∈ S.sets, m s B (step n) := fun n s => by
    simp only [step, Function.iterate_succ_apply']
  have stable : ∀ r s, rank s < r → ∀ n, r ≤ n → step n s = step r s := by
    intro r
    induction r with
    | zero => intro s hs; omega
    | succ r ih =>
      intro s hs n hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [next, next]
      exact sum_congr rfl fun B _ => h s B _ _ fun k hk => ih k (by omega) n (by omega)
  refine ⟨fun s => step (rank s + 1) s, fun s => ?_, fun t ht => ?_⟩
  · show step (rank s + 1) s = _
    rw [next]
    exact sum_congr rfl fun B _ => h s B _ _ fun k hk => stable _ k (by omega) _ (by omega)
  · have : ∀ r s, rank s < r → t s = step (rank s + 1) s := by
      intro r
      induction r with
      | zero => intro s hs; omega
      | succ r ih =>
        intro s hs
        rw [ht s, next]
        refine sum_congr rfl fun B _ => h s B _ _ fun k hk => ?_
        rw [ih k (by omega)]
        exact (stable _ k (by omega) _ (by omega)).symm
    exact funext fun s => this _ s (Nat.lt_succ_self _)
end Graupel.Seeded
