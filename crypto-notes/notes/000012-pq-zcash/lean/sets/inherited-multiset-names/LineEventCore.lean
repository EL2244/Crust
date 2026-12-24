import Mathlib
/-! Uniqueness of a reading in every component (Lemma 12), and the line event. -/
namespace InheritedNames.PlantedKeyReading
open Finset
variable {R K τ V : Type*} [CommRing R] [CommRing K] [Algebra R K] [Fintype V] [Nonempty V]

/-- places v: |r|_v on R, |x|_v on K^t -/
structure Places (R K τ V : Type*) [CommRing R] [CommRing K] [Algebra R K] where
  a : V → R → ℝ
  n : V → (τ → K) → ℝ
  n0 : ∀ v x, 0 ≤ n v x
  sub : ∀ v x y, n v (x - y) ≤ n v x + n v y
  smul : ∀ v r x, n v (r • x) ≤ a v r * n v x

variable (P : Places R K τ V)
/-- |x| <= r with |x|^2 = mean_v |x_v|^2 -/
def Le (f : V → ℝ) (r : ℝ) : Prop := ∑ v, f v ^ 2 ≤ Fintype.card V * r ^ 2
/-- geometric mean -/
noncomputable def GM (x : τ → K) : ℝ := ∏ v, P.n v x ^ ((Fintype.card V : ℝ)⁻¹)
/-- integral vector -/
def int (y : τ → R) : τ → K := fun k => algebraMap R K (y k)

lemma GM_le (x : τ → K) : GM P x ≤ (Fintype.card V : ℝ)⁻¹ * ∑ v, P.n v x := by
  rw [mul_sum]
  exact Real.geom_mean_le_arith_mean_weighted univ (fun _ => (Fintype.card V : ℝ)⁻¹) _
    (fun _ _ => by positivity) (by simp) (fun v _ => P.n0 v x)

omit [Nonempty V] in
lemma cs {f g : V → ℝ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hf : Le f r) (hg : Le g s) :
    ∑ v, f v * g v ≤ Fintype.card V * (r * s) := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc _ ≤ (∑ v, f v ^ 2) * ∑ v, g v ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (Fintype.card V * r ^ 2) * (Fintype.card V * s ^ 2) :=
        mul_le_mul hf hg (by positivity) (by positivity)
    _ = _ := by ring

/-- GM(cb e' - cb' e) <= |cb||e'| + |cb'||e| -/
theorem GM_cross {cb cb' : R} {e e' : τ → K} {A A' r r' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (h1 : Le (P.a · cb) A) (h2 : Le (P.a · cb') A')
    (h3 : Le (P.n · e) r) (h4 : Le (P.n · e') r') :
    GM P (cb • e' - cb' • e) ≤ A * r' + A' * r := by
  refine (GM_le P _).trans ?_
  have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [inv_mul_le_iff₀ hc]
  calc _ ≤ ∑ v, (P.a v cb * P.n v e' + P.a v cb' * P.n v e) :=
        sum_le_sum fun v _ => (P.sub _ _ _).trans (add_le_add (P.smul _ _ _) (P.smul _ _ _))
    _ ≤ _ := by
        rw [sum_add_distrib, mul_add]
        exact add_le_add (cs hA hr' h1 h4) (cs hA' hr h2 h3)

/-- short-vector floor, a hypothesis: nonzero points of the lattice R^t + R w have GM >= μ -/
def ShortVectorFloor (w : τ → K) (μ : ℝ) : Prop := ∀ (a : R) (y : τ → R), a • w + int y ≠ 0 → μ ≤ GM P (a • w + int y)

/-- Core: two readings cb tau = a w + y + e, cb' tau = a' w + y' + e' agree in the component rho.
w = ga/g; rho kills g; ga has an entry nonzero in the component. -/
theorem core {F : Type*} [Field F] (inj : Function.Injective (algebraMap R K))
    (g : R) (ga : τ → R) (w : τ → K) (hw : g • w = int ga) (μ : ℝ) (hL : ShortVectorFloor P w μ)
    (ρ : R →+* F) (hg : ρ g = 0) (k : τ) (hk : ρ (ga k) ≠ 0)
    (t : τ → K) {cb cb' a a' : R} {y y' : τ → R} {e e' : τ → K} {A A' r r' : ℝ}
    (hA : 0 ≤ A) (hA' : 0 ≤ A') (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h1 : Le (P.a · cb) A) (h2 : Le (P.a · cb') A') (h3 : Le (P.n · e) r) (h4 : Le (P.n · e') r')
    (E : cb • t = a • w + int y + e) (E' : cb' • t = a' • w + int y' + e')
    (hμ : A * r' + A' * r < μ) : ρ cb' * ρ a = ρ cb * ρ a' := by
  have key : (cb' * a - cb * a') • w + int (fun k => cb' * y k - cb * y' k) = cb • e' - cb' • e := by
    funext i
    have p := congrFun E i; have q := congrFun E' i
    simp only [int, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at p q ⊢
    simp only [Algebra.smul_def, map_sub, map_mul] at p q ⊢
    linear_combination (algebraMap R K cb) * q - (algebraMap R K cb') * p
  have z : (cb' * a - cb * a') • w + int (fun k => cb' * y k - cb * y' k) = 0 := by
    by_contra hne
    have := hL _ _ hne
    rw [key] at this
    linarith [GM_cross P hA hA' hr hr' h1 h2 h3 h4]
  have zk := congrFun z k; have wk := congrFun hw k
  have : (cb' * a - cb * a') * ga k + g * (cb' * y k - cb * y' k) = 0 := by
    apply inj
    simp only [int, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at zk wk
    simp only [Algebra.smul_def, map_sub, map_mul, map_add, map_zero] at zk wk ⊢
    linear_combination (algebraMap R K g) * zk
      - (algebraMap R K cb' * algebraMap R K a - algebraMap R K cb * algebraMap R K a') * wk
  have := congrArg ρ this
  simp only [map_add, map_mul, map_sub, hg, zero_mul, add_zero, map_zero] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hk)

/-- Inv(C',H): t a lift of tau(C'), h a lift of H(x); Δ the allowed multipliers (differences, 1) -/
def Inv (Δ : Set R) (w t : τ → K) (h : R) (ro : ℝ) : Prop :=
  ∃ cb ∈ Δ, ∃ (y : τ → R) (e : τ → K), cb • (t - h • w) = int y + e ∧ Le (P.n · e) (2 * ro)

/-- Two readings that satisfy Inv agree in every component rho_s of R/(g), when 8 c ro < μ. -/
theorem slot_reduction {F σ : Type*} [Field F] (inj : Function.Injective (algebraMap R K))
    (g : R) (ga : τ → R) (w : τ → K) (hw : g • w = int ga) (μ : ℝ) (hL : ShortVectorFloor P w μ)
    (ρ : σ → R →+* F) (hg : ∀ s, ρ s g = 0) (hga : ∀ s, ∃ k, ρ s (ga k) ≠ 0)
    (Δ : Set R) (c ro : ℝ) (hc : 0 ≤ c) (hro : 0 ≤ ro)
    (hΔ : ∀ cb ∈ Δ, Le (P.a · cb) (2 * c) ∧ ∀ s, ρ s cb ≠ 0) (hμ : 8 * c * ro < μ)
    (t : τ → K) (h h' : R) (I : Inv P Δ w t h ro) (I' : Inv P Δ w t h' ro) :
    ∀ s, ρ s h = ρ s h' := by
  intro s
  obtain ⟨cb, m, y, e, E, he⟩ := I
  obtain ⟨cb', m', y', e', E', he'⟩ := I'
  obtain ⟨k, hk⟩ := hga s
  have := core P inj g ga w hw μ hL (ρ s) (hg s) k hk t (a := cb * h) (a' := cb' * h') (y := y) (y' := y')
    (by positivity) (by positivity) (by positivity) (by positivity) (hΔ _ m).1 (hΔ _ m').1 he he'
    (by rw [add_assoc, ← E, smul_sub, mul_smul]; abel) (by rw [add_assoc, ← E', smul_sub, mul_smul]; abel)
    (by linarith)
  simp only [map_mul] at this
  have u := (hΔ _ m).2 s; have u' := (hΔ _ m').2 s
  exact mul_left_cancel₀ (mul_ne_zero u u') (by linear_combination this)

omit [Nonempty V] in
/-- Line step: two accepted challenges on one j-line (rest u fixed) give Inv at j. So if Inv fails, each
j-line holds at most one accepted challenge. -/
theorem inv_line_step (Ch : Set R) (w t u : τ → K) (h : R) (ro : ℝ)
    (hI : ¬ Inv P {d | ∃ c ∈ Ch, ∃ c' ∈ Ch, c ≠ c' ∧ d = c - c'} w t h ro) :
    {c ∈ Ch | ∃ (y : τ → R) (e : τ → K), u + c • (t - h • w) = int y + e ∧ Le (P.n · e) ro}.Subsingleton := by
  rintro c ⟨m, y, e, E, he⟩ c' ⟨m', y', e', E', he'⟩
  by_contra hne
  refine hI ⟨c - c', ⟨c, m, c', m', hne, rfl⟩, y - y', e - e', ?_, ?_⟩
  · have : (int (y - y') : τ → K) = int y - int y' := by funext k; simp [int]
    rw [this, sub_smul]
    linear_combination E - E'
  · unfold Le at *
    calc _ ≤ ∑ v, (2 * P.n v e ^ 2 + 2 * P.n v e' ^ 2) := sum_le_sum fun v _ => by
          have h1 := P.sub v e e'
          have := pow_le_pow_left₀ (P.n0 v _) h1 2
          nlinarith [sq_nonneg (P.n v e - P.n v e')]
      _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith
lemma ex_abs_sub (a b : ℝ) : |a - b| ≤ |a| + |b| :=
  abs_le.2 ⟨by linarith [neg_abs_le a, le_abs_self b], by linarith [le_abs_self a, neg_abs_le b]⟩

/-- Toy places: R = ℤ, K = ℝ, t = 2, one place, with |r| on ℤ and the ℓ¹ norm on ℝ². -/
noncomputable def exP : Places ℤ ℝ (Fin 2) Unit where
  a _ r := |(r : ℝ)|
  n _ x := |x 0| + |x 1|
  n0 _ x := add_nonneg (abs_nonneg _) (abs_nonneg _)
  sub _ x y := by
    simp only [Pi.sub_apply]
    linarith [ex_abs_sub (x 0) (y 0), ex_abs_sub (x 1) (y 1)]
  smul _ r x := by
    simp only [Pi.smul_apply, Algebra.smul_def, algebraMap_int_eq, eq_intCast,
      Int.coe_castRingHom, abs_mul]
    exact le_of_eq (by ring)

/-- Toy code vector w = (1, 0)/2, with g = 2. -/
noncomputable def exW : Fin 2 → ℝ := ![1 / 2, 0]

/-- g w as an integral vector. -/
def exGa : Fin 2 → ℤ := ![1, 0]

/-- The single component ℤ → ℤ/2. -/
noncomputable def exRho : Unit → ℤ →+* ZMod 2 := fun _ => Int.castRingHom _

lemma ex_GM (x : Fin 2 → ℝ) : GM exP x = |x 0| + |x 1| := by
  simp [GM, exP]

lemma ex_floor_aux (v : Fin 2 → ℝ) (m n : ℤ) (h0 : 2 * v 0 = m) (h1 : v 1 = n) (hv : v ≠ 0) :
    1 / 2 ≤ |v 0| + |v 1| := by
  by_cases hm : m = 0
  · subst hm
    have e0 : v 0 = 0 := by
      have : 2 * v 0 = 0 := by rw [h0, Int.cast_zero]
      linarith
    have hn : n ≠ 0 := by
      rintro rfl
      have e1 : v 1 = 0 := by rw [h1, Int.cast_zero]
      apply hv
      funext i
      match i with
      | ⟨0, _⟩ => exact e0
      | ⟨1, _⟩ => exact e1
      | ⟨k + 2, hk⟩ => exact absurd hk (by omega)
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rw [e0, h1, abs_zero]
    linarith
  · have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    rw [← h0, abs_mul, abs_two] at h2
    linarith [abs_nonneg (v 1)]

/-- The toy lattice ℤ² + ℤ w has short-vector floor 1/2. -/
lemma ex_floor : ShortVectorFloor exP exW (1 / 2) := by
  unfold ShortVectorFloor
  intro a y hne
  rw [ex_GM]
  refine ex_floor_aux _ (a + 2 * y 0) (y 1) ?_ ?_ hne
  · simp [exW, int, Algebra.smul_def] <;> ring
  · simp [exW, int, Algebra.smul_def]

/-- A toy over the integers meets every hypothesis of `slot_reduction`, and there a value with another
residue has no invariant. -/
theorem slot_reduction_instance :
    Function.Injective (algebraMap ℤ ℝ) ∧ (2 : ℤ) • exW = int exGa ∧ ShortVectorFloor exP exW (1 / 2) ∧
      (∀ s, exRho s 2 = 0) ∧ (∀ s, ∃ k, exRho s (exGa k) ≠ 0) ∧
      (∀ cb ∈ ({1} : Set ℤ), Le (exP.a · cb) (2 * (1 / 2)) ∧ ∀ s, exRho s cb ≠ 0) ∧
      8 * (1 / 2 : ℝ) * (1 / 10) < 1 / 2 ∧
      Inv exP {1} exW 0 0 (1 / 10) ∧ Inv exP {1} exW 0 2 (1 / 10) ∧ ¬ Inv exP {1} exW 0 1 (1 / 10) := by
  have hinj : Function.Injective (algebraMap ℤ ℝ) := fun x y hxy => by simpa using hxy
  have hw : (2 : ℤ) • exW = int exGa := by
    funext i; fin_cases i <;> simp [exW, int, exGa, Algebra.smul_def] <;> norm_num
  have hg : ∀ s, exRho s 2 = 0 := fun _ => by
    show ((2 : ℤ) : ZMod 2) = 0; first | decide | rfl | simp
  have hga : ∀ s, ∃ k, exRho s (exGa k) ≠ 0 := fun _ => ⟨0, by simp [exRho, exGa]⟩
  have hΔ : ∀ cb ∈ ({1} : Set ℤ), Le (exP.a · cb) (2 * (1 / 2)) ∧ ∀ s, exRho s cb ≠ 0 := by
    intro cb hcb
    rw [Set.mem_singleton_iff] at hcb
    subst hcb
    exact ⟨by simp [Le, exP] <;> norm_num, fun _ => by simp [exRho]⟩
  have hI : Inv exP {1} exW 0 0 (1 / 10) :=
    ⟨1, Set.mem_singleton _, 0, 0, by funext i; simp [int], by simp [Le, exP] <;> norm_num⟩
  have hI' : Inv exP {1} exW 0 2 (1 / 10) :=
    ⟨1, Set.mem_singleton _, -exGa, 0,
      by funext i; fin_cases i <;> simp [int, exW, exGa, Algebra.smul_def] <;> norm_num,
      by simp [Le, exP] <;> norm_num⟩
  refine ⟨hinj, hw, ex_floor, hg, hga, hΔ, by norm_num, hI, hI', ?_⟩
  intro hI1
  have h := slot_reduction exP hinj 2 exGa exW hw (1 / 2) ex_floor exRho hg hga {1} (1 / 2) (1 / 10)
    (by norm_num) (by norm_num) hΔ (by norm_num) 0 0 1 hI hI1 ()
  have h2 : (0 : ZMod 2) = 1 := by simpa [exRho] using h
  exact absurd h2 (by decide)

end InheritedNames.PlantedKeyReading
#print axioms InheritedNames.PlantedKeyReading.GM_cross
#print axioms InheritedNames.PlantedKeyReading.core
#print axioms InheritedNames.PlantedKeyReading.slot_reduction
#print axioms InheritedNames.PlantedKeyReading.inv_line_step
#print axioms InheritedNames.PlantedKeyReading.slot_reduction_instance
