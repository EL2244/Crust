import NistP.Formulas.LowerBound.Periodic

/-!
# Periodic programs: a denominator held apart from the values

A run may hold a further value `Z`, updated as `Z' = v Z` with `v` a combination of values of one weight. If a quotient of a value and `Z` in
which the scale cancels is not a constant, then neither is some quotient of two values. The bounds of
`NistP.Formulas.LowerBound.Periodic` therefore count the values without `Z`.
-/
namespace NistP.LowerBound

section
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {σ : F →ₐ[k] F} {ι : Type*}

theorem Places.ord_eq_zero_of_isAlgebraic (E : Places σ) (Q : E.P) {f : F} (h0 : f ≠ 0) (hf : IsAlgebraic k f) :
    E.ord Q f = 0 := by
  have key : ∀ {g : F}, g ≠ 0 → IsAlgebraic k g → E.ord Q g ≤ 0 := fun hg ⟨p, hp, e⟩ =>
    not_lt.1 fun h => E.aeval_ne_zero Q hg h hp e
  have a := key h0 hf
  have b := key (inv_ne_zero h0) hf.inv
  have c := E.ord_mul Q h0 (inv_ne_zero h0)
  rw [mul_inv_cancel₀ h0, E.ord_one] at c
  omega

/-- `z * Z ^ ω` is held beside the values, and its next value is its product with a combination of values of the weight of `j`. -/
structure Run.Beside (R : Run σ ι) (z : F) (ω : ℕ) (j : ι × ℕ) : Prop where
  ne : z ≠ 0
  pos : 0 < ω
  wt : R.wt j + ω = R.D * ω
  next : ∃ v ∈ R.level (R.wt j), σ z * R.ψ ^ ω = v * z

theorem Run.moves_of_beside_of_places {R : Run σ ι} (E : Places σ)
    (hE : ∀ f, Transcendental k f → ∃ Q, E.ord Q f ≠ 0) {z : F} {ω : ℕ} {j : ι × ℕ} (h : R.Beside z ω j)
    {l : ι × ℕ} (hl : Transcendental k (R.val l ^ ω / z ^ R.wt l)) : R.Moves := by
  by_contra hm
  have n := R.val_ne
  have ψ := R.ψ_ne j
  have same : ∀ a b Q, (R.wt b : ℤ) * E.ord Q (R.val a) = R.wt a * E.ord Q (R.val b) := fun a b Q => by
    have := E.ord_eq_zero_of_isAlgebraic Q (div_ne_zero (pow_ne_zero _ (n a)) (pow_ne_zero _ (n b)))
      (not_not.1 fun ht => hm ⟨a, b, ht⟩)
    rwa [E.ord_div Q (pow_ne_zero _ (n a)) (pow_ne_zero _ (n b)), E.ord_pow Q (n a), E.ord_pow Q (n b),
      sub_eq_zero] at this
  obtain ⟨v, hv, next⟩ := h.next
  have v0 : v ≠ 0 := left_ne_zero_of_mul (next ▸ mul_ne_zero ((map_ne_zero σ).2 h.ne) (pow_ne_zero _ ψ))
  have wj : (0 : ℤ) < R.wt j := by exact_mod_cast R.wt_pos j
  have ordv : ∀ Q, E.ord Q v = E.ord Q (R.val j) := R.ord_eq_of_mem_level E hv v0 fun a ha Q => by
    have := same a j Q
    rw [ha] at this
    simp only [Run.o, mul_left_cancel₀ wj.ne' this]
  have θ0 : R.val j ^ ω / z ^ R.wt j ≠ 0 := div_ne_zero (pow_ne_zero _ (n j)) (pow_ne_zero _ h.ne)
  have ordθ : ∀ Q, E.ord Q (R.val j ^ ω / z ^ R.wt j) = ω * E.ord Q (R.val j) - R.wt j * E.ord Q z := fun Q => by
    rw [E.ord_div Q (pow_ne_zero _ (n j)) (pow_ne_zero _ h.ne), E.ord_pow Q (n j), E.ord_pow Q h.ne]
  have dbl : ∀ Q, E.ord (E.dbl Q) (R.val j ^ ω / z ^ R.wt j) = E.ord Q (R.val j ^ ω / z ^ R.wt j) := fun Q => by
    have a := congrArg (E.ord Q) next
    rw [E.ord_mul Q ((map_ne_zero σ).2 h.ne) (pow_ne_zero _ ψ), E.ord_pow Q ψ, E.ord_map Q h.ne,
      E.ord_mul Q v0 h.ne, ordv] at a
    have b := congrArg (E.ord Q) (R.val_sh j)
    rw [E.ord_mul Q ((map_ne_zero σ).2 (n j)) (pow_ne_zero _ ψ), E.ord_pow Q ψ, E.ord_map Q (n j)] at b
    have c := same (Run.sh j) j Q
    rw [R.wt_sh] at c
    have w : (R.wt j : ℤ) + ω = R.D * ω := by exact_mod_cast h.wt
    have c' : E.ord Q (R.val (Run.sh j)) = R.D * E.ord Q (R.val j) :=
      mul_left_cancel₀ wj.ne' (by push_cast at c; linarith)
    rw [ordθ, ordθ]
    linear_combination (ω : ℤ) * (c' - b) - (R.wt j : ℤ) * a - E.ord Q (R.val j) * w
  have zero : ∀ Q, E.ord Q (R.val j ^ ω / z ^ R.wt j) = 0 := fun Q => by
    by_contra hQ
    exact E.not_mem_of_preimage (E.finite θ0) (fun Q' hQ' => by
      simpa only [Function.mem_support, Set.mem_preimage, dbl] using hQ') Q hQ
  obtain ⟨Q, hQ⟩ := hE _ hl
  refine hQ (mul_left_cancel₀ wj.ne' ?_)
  have a := zero Q
  rw [ordθ] at a
  rw [E.ord_div Q (pow_ne_zero _ (n l)) (pow_ne_zero _ h.ne), E.ord_pow Q (n l), E.ord_pow Q h.ne]
  linear_combination (ω : ℤ) * same l j Q + (R.wt l : ℤ) * a

end

universe u

/-- STATUS: On an elliptic curve in characteristic not 2, let a run of doublings hold a denominator `Z` beside its values, with
`Z' = v Z` for a combination `v` of values of one weight. If a quotient of a value and `Z` without the scale is not a constant, then some quotient of two
values is not a constant. -/
theorem moves_of_beside {k : Type u} [Field k] {a b : k} (h2 : (2 : k) ≠ 0) (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    [DecidableEq (RatFn a b)] {σ : RatFn a b →ₐ[k] RatFn a b} (hσ : IsDoubling σ) {ι : Type*} {R : Run σ ι}
    {z : RatFn a b} {ω : ℕ} {j : ι × ℕ} (h : R.Beside z ω j) {l : ι × ℕ}
    (hl : Transcendental k (R.val l ^ ω / z ^ R.wt l)) : R.Moves := by
  obtain ⟨E, hE, -⟩ := exists_places h2 hD hσ
  exact Run.moves_of_beside_of_places E hE h hl

/-- STATUS: The run with five values `X, N, L, g, D` holds the scale `Z` beside its values. -/
theorem exists_run_five_beside {k : Type u} [Field k] {a b : k} (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) [DecidableEq (RatFn a b)] {σ : RatFn a b →ₐ[k] RatFn a b} (hσ : IsDoubling σ) :
    ∃ R : Run σ (Fin 5), R.Computes ∧ ratX a b ∈ R.level 2 ∧ ∃ j, R.Beside 1 1 j := by
  obtain ⟨R, hR, -, hx, hψ, -⟩ := exists_run_five h2 h3 hD hσ
  obtain ⟨j, hj⟩ := R.exists_wt_eq hψ (R.ψ_ne (0, 0))
  have := R.two_le
  exact ⟨R, hR, hx, j, one_ne_zero, one_pos, by omega, R.ψ, hj ▸ hψ, by simp⟩

end NistP.LowerBound
