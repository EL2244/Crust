import Adaptive.Statement.Dealt

/-! Shamir sharing, weighted products and extraction by a Vandermonde matrix meet the hypotheses of the claims on masked
programs, and one corruption too many breaks them. -/

namespace Adaptive.Witness

open Finset Polynomial Classical Openings

variable {N : ℕ} (f : ℕ)

section Shamir
variable {R : Type} [CommRing R] (x : Fin N → Rˣ)

/-- The polynomial that is 1 at 0 and 0 at the points of the parties in `C`. -/
noncomputable def vanish (C : Finset (Fin N)) : R[X] := ∏ j ∈ C, (1 - Polynomial.C (↑(x j)⁻¹ : R) * X)

theorem vanish_degree (C : Finset (Fin N)) : (vanish x C).natDegree ≤ C.card := by
  unfold vanish
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.card_eq_sum_ones]
  refine sum_le_sum fun j _ => ?_
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem vanish_sum {C : Finset (Fin N)} (hC : C.card ≤ f) {i : Fin N} (hi : i ∈ C) :
    1 + ∑ m : Fin f, (vanish x C).coeff (m.val + 1) * (x i : R) ^ (m.val + 1) = 0 := by
  have h0 : (vanish x C).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp [vanish, eval_prod]
  have h1 : (vanish x C).eval (x i : R) = 0 := by
    simp only [vanish, eval_prod]; exact prod_eq_zero hi (by simp)
  rw [← h1, eval_eq_sum_range' (n := f + 1) (Nat.lt_succ_of_le ((vanish_degree x C).trans hC)), sum_range_succ', h0,
    Fin.sum_univ_eq_sum_range (fun m => (vanish x C).coeff (m + 1) * (x i : R) ^ (m + 1)) f]
  ring

/-- Shamir sharing of degree `f` at invertible points. Sets of at most `f` parties are small. -/
noncomputable def shamir : Sharing N R R (Fin f → R) R where
  plain _ := LinearMap.id
  noise i := ∑ m : Fin f, (x i : R) ^ (m.val + 1) • LinearMap.proj m
  Small C := C.card ≤ f
  small_of_subset _ _ h hD := (card_le_card h).trans hD
  cancel C := LinearMap.pi fun m => (vanish x C).coeff (m.val + 1) • LinearMap.id
  cancels C hC i hi e := by
    have := congrArg (· * e) (vanish_sum f x hC hi)
    simp only [add_mul, sum_mul, one_mul, zero_mul] at this
    rw [← this]
    simp [LinearMap.sum_apply, mul_comm, mul_left_comm]

theorem shamir_share {V : Type} (σ : V → R) (c : V → Fin f → R) (i : Fin N) (v : V) :
    (shamir f x).share σ c i v = σ v + ∑ m, c v m * (x i : R) ^ (m.val + 1) := by
  simp [Sharing.share, shamir, LinearMap.sum_apply, mul_comm]

end Shamir

section Products
variable {K V L : Type} [Field K] [Fintype V] (x : Fin N → Kˣ)

/-- A quadratic expression in the values. -/
def quadratic {S : Type} [CommRing S] [Algebra K S] (q : V → V → K) (l : V → K) (u : V → S) : S :=
  ∑ v, ∑ w, q v w • (u v * u w) + ∑ v, l v • u v

/-- Each label opens a quadratic expression among more than `2 f` parties, which weigh it by their Lagrange weights at 0. -/
noncomputable def products (hx : Function.Injective fun i => (x i : K)) (S : L → Finset (Fin N))
    (hS : ∀ ℓ, 2 * f < (S ℓ).card) (q : L → V → V → K) (l : L → V → K) : Program N V L K K (Fin f → K) K K where
  toSharing := shamir f x
  S := S
  term ℓ i u := (Lagrange.basis (S ℓ) (fun j => (x j : K)) i).eval 0 * quadratic (q ℓ) (l ℓ) u
  total ℓ σ := quadratic (q ℓ) (l ℓ) σ
  adds ℓ σ c := by
    let p : V → K[X] := fun v => Polynomial.C (σ v) + ∑ m : Fin f, Polynomial.C (c v m) * X ^ (m.val + 1)
    have hp : ∀ v, (p v).natDegree ≤ f := fun v =>
      (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun m _ =>
        (natDegree_C_mul_X_pow_le _ _).trans m.isLt))
    have hq : (quadratic (q ℓ) (l ℓ) p).natDegree ≤ 2 * f :=
      (natDegree_add_le _ _).trans (max_le
        (natDegree_sum_le_of_forall_le _ _ fun v _ => natDegree_sum_le_of_forall_le _ _ fun w _ =>
          (natDegree_smul_le _ _).trans (natDegree_mul_le.trans (by have := hp v; have := hp w; omega)))
        (natDegree_sum_le_of_forall_le _ _ fun v _ => (natDegree_smul_le _ _).trans (by have := hp v; omega)))
    have he : ∀ y, (quadratic (q ℓ) (l ℓ) p).eval y = quadratic (q ℓ) (l ℓ) fun v => (p v).eval y := by
      intro y; simp [quadratic, eval_finsetSum]
    have hi := Lagrange.eq_interpolate (s := S ℓ) (v := fun j => (x j : K)) (f := quadratic (q ℓ) (l ℓ) p) hx.injOn
      (degree_le_natDegree.trans_lt (by exact_mod_cast hq.trans_lt (hS ℓ)))
    have h0 : quadratic (q ℓ) (l ℓ) σ = (quadratic (q ℓ) (l ℓ) p).eval 0 := by
      rw [he]; congr 1; funext v; simp [p, eval_finsetSum]
    rw [h0, hi, Lagrange.interpolate_apply, eval_finsetSum]
    refine sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, mul_comm, he]
    congr 2
    funext v
    simp [shamir_share, p, eval_finsetSum]

/-- Each of `w + f` parties deals one value, and output `h` weighs the value of party `i` by the `h`-th power of its point. Outside each
set of at most `f` parties the matrix has a right inverse. -/
theorem vandermonde_reach (w : ℕ) (y : Fin (w + f) → K) (hy : Function.Injective y) :
    ∃ reach : Finset (Fin (w + f)) → Fin (w + f) → Fin w → K,
      (∀ C, C.card ≤ f → ∀ h h' : Fin w, ∑ i, y i ^ h.val * reach C i h' = if h = h' then 1 else 0) ∧
      ∀ C i, i ∈ C → reach C i = 0 := by
  have key : ∀ C : Finset (Fin (w + f)), ∃ r : Fin (w + f) → Fin w → K,
      (C.card ≤ f → ∀ h h' : Fin w, ∑ i, y i ^ h.val * r i h' = if h = h' then 1 else 0) ∧ ∀ i ∈ C, r i = 0 := by
    intro C
    by_cases hC : C.card ≤ f
    · obtain ⟨D, hD, hw⟩ := exists_subset_card_eq (s := Cᶜ) (n := w) (by rw [card_compl, Fintype.card_fin]; omega)
      let ι : Fin w → Fin (w + f) := fun k => D.orderEmbOfFin hw k
      have hι : Function.Injective ι := (D.orderEmbOfFin hw).injective
      let M := (Matrix.vandermonde fun k => y (ι k)).transpose
      have hM : IsUnit M.det := by
        rw [Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]; exact hy.comp hι
      refine ⟨fun i h' => ∑ k, if ι k = i then M⁻¹ k h' else 0, fun _ h h' => ?_, fun i hi => ?_⟩
      · have := congrFun (congrFun (Matrix.mul_nonsing_inv M hM) h) h'
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [← this]
        simp only [mul_sum, mul_ite, mul_zero]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        simp [M, Matrix.vandermonde_apply]
      · funext h'
        refine sum_eq_zero fun k _ => if_neg ?_
        rintro rfl
        exact (mem_compl.mp (hD (D.orderEmbOfFin_mem hw k))) hi
    · exact ⟨0, fun h => absurd h hC, fun _ _ => rfl⟩
  choose r h1 h2 using key
  exact ⟨r, h1, h2⟩

/-- A dealt program: `w + f` dealers, `w` outputs, and quadratic expressions in them. -/
noncomputable def dealt {L : Type} (w : ℕ) (x : Fin (w + f) → Kˣ) (hx : Function.Injective fun i => (x i : K))
    (S : L → Finset (Fin (w + f))) (hS : ∀ ℓ, 2 * f < (S ℓ).card) (q : L → Fin w → Fin w → K) (l : L → Fin w → K) :
    Dealt.Program (w + f) (Fin (w + f)) (Fin w) L K K (Fin f → K) K K where
  toProgram := products f x hx S hS q l
  dealer := id
  matrix h i := (x i : K) ^ h.val
  reach := (vandermonde_reach f w _ hx).choose
  matrix_reach C hC h h' := by convert (vandermonde_reach f w _ hx).choose_spec.1 C hC h h'
  reach_outside := (vandermonde_reach f w _ hx).choose_spec.2

end Products

/-- One value at degree 0 over the field of two elements, with no label. -/
noncomputable def bare : Program 1 Unit Empty (ZMod 2) (ZMod 2) (Fin 0 → ZMod 2) (ZMod 2) (ZMod 2) where
  toSharing := shamir 0 fun _ => 1
  S := fun ℓ => ℓ.elim
  term := fun ℓ => ℓ.elim
  total := fun ℓ => ℓ.elim
  adds := fun ℓ => ℓ.elim

/-- At degree 0 one corruption is too many: the real system shows the secret 1, and the simulator shows 0. -/
theorem one_too_many (t : Tape 1 Unit Empty (Fin 0 → ZMod 2) (ZMod 2)) :
    (∃ o, real bare (fun _ => 1) [] (.corrupt 0) t = .state (fun _ => 1) o) ∧
      ∃ o, ideal bare (fun _ => 1) [] (.corrupt 0) t = .state (fun _ => 0) o := by
  refine ⟨⟨_, congrArg (Out.state · _) ?_⟩, ⟨_, congrArg (Out.state · _) ?_⟩⟩
  · funext v; simp [bare, shamir_share]
  · funext v; simp [shown, leaks, dummy, bare, shamir_share]

end Adaptive.Witness
