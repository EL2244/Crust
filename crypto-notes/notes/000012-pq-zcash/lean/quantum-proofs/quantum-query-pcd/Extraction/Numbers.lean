import Extraction.Instances
/-! The bound of Theorem 13 at given parameters. -/
open Finset Classical Matrix Module MvPolynomial LowDegreeOracle
noncomputable section
namespace QueryPcd
/-- (N √(nη) + √κ_q)², with η₁ = (n + ū)η, η₂ = (3n + u')η and ū = ιu + 1 -/
def bound (ι u u' n N k0 : ℕ) (t ε η : ℝ) : ℝ :=
  (N * √(n * η) + √(kappa t n N k0 (ι * u + 1) ε η ((n + (ι * u + 1) : ℕ) * η) ((3 * n + u' : ℕ) * η))) ^ 2
lemma bound_mono {ι u v u' v' n N N' k k' : ℕ} {t t' ε ε' η : ℝ} (η0 : 0 ≤ η) (t0 : 0 ≤ t) (a : u ≤ v) (b : u' ≤ v') (c : N ≤ N') (d : k ≤ k')
    (e : t ≤ t') (f : ε ≤ ε') : bound ι u u' n N k t ε η ≤ bound ι v v' n N' k' t' ε' η := by
  have := t0.trans e
  unfold bound kappa
  gcongr
lemma rt {x y : ℝ} (y0 : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨y0, h⟩
lemma bound_le {ι u u' n N k : ℕ} {t ε η a b c d e s : ℝ} (t0 : 0 ≤ t) (s0 : 0 ≤ s) (h0 : √(n * η) ≤ a) (h1 : √ε ≤ b) (h2 : √(n ^ 3 * η) ≤ c)
    (h3 : √(n * ((n + (ι * u + 1) : ℕ) * η)) ≤ d) (h4 : √(n * (ι * u + 1) * η) ≤ e)
    (h : 4 * (t * b + 2.1 * c + 2.1 * (ι * u + 1) * d + N * e) ^ 2 + 8 * n ^ 2 * ((3 * n + u' : ℕ) * η) +
      (18 * k ^ 2 + 2 * n + 2) * ((n + (ι * u + 1) : ℕ) * η) ≤ s ^ 2) : bound ι u u' n N k t ε η ≤ (N * a + s) ^ 2 := by
  unfold bound
  gcongr
  refine rt s0 (le_trans ?_ h)
  unfold kappa
  gcongr
lemma p1 {u u' N k0 : ℕ} (hu : u ≤ 2 ^ 23) (hu' : u' ≤ 2 ^ 23) (hN : N ≤ 2 ^ 46) (hk : k0 ≤ 2 ^ 62) :
    bound 2 u u' (2 ^ 62) N k0 (2 ^ 62) (1 / 2 ^ 128) (1 / 2 ^ 256) < 1 / 2 :=
  ((bound_mono (by positivity) (by positivity) hu hu' hN hk le_rfl le_rfl).trans (bound_le (a := 1 / 2 ^ 97) (b := 1 / 2 ^ 64)
    (c := 1 / 2 ^ 35) (d := 1 / 2 ^ 65) (e := 1 / 2 ^ 84) (s := 0.51) (by positivity) (by norm_num) (rt (by positivity) (by norm_num))
    (rt (by positivity) (by norm_num)) (rt (by positivity) (by norm_num)) (rt (by positivity) (by norm_num))
    (rt (by positivity) (by norm_num)) (by norm_num))).trans_lt (by norm_num)
lemma curve_num : bound 2 2723842 2723842 (2 ^ 40) (2 ^ 30) (2 ^ 40) (2 ^ 40) (5447680 / 2 ^ 128) (1 / 2 ^ 256) ≤ 1 / 2 ^ 20 :=
  (bound_le (a := 1 / 2 ^ 108) (b := 1 / 2 ^ 52) (c := 1 / 2 ^ 68) (d := 1 / 2 ^ 87) (e := 1 / 2 ^ 96) (s := 1 / 2000) (by positivity)
    (by positivity) (rt (by positivity) (by norm_num)) (rt (by positivity) (by norm_num)) (rt (by positivity) (by norm_num))
    (rt (by positivity) (by norm_num)) (rt (by positivity) (by norm_num)) (by norm_num)).trans (by norm_num)
open CurveInstance
variable {K : Type} [Field K] [Fintype K] (A : Par K)
lemma curve_bound (hK : Fintype.card K = 2 ^ 128) {M : Type} [Fintype M] {κ j N k0 : ℕ} {t log v}
    (run : Run (proto K) (curveSys A).cl (curveSys A).out ∅ ((curveSys A).ok (κ := κ) id) M log j t N v) (J T claims)
    (last : ∀ m, (proto K).weight (curveSys A).cl ((curveSys A).out (log m)) (J m) (T m) ≤ k0) (hn : j + k0 ≤ 2 ^ 40)
    (ht : t + √k0 ≤ 2 ^ 40) (hN : N ≤ 2 ^ 30) :
    (curveSys A).risk log J T claims (2 ^ 40) v ≤ 1 / 2 ^ 20 := by
  have u : (curveSys A).Z.O.u = 2723842 := by show 2 * (2048 * (g A).e + 1) = _; rw [ge]
  have u' : (curveSys A).Z.O.u' = 2723842 := u
  have e : (curveSys A).Z.O.ε ≤ 5447680 / 2 ^ 128 := by
    show max (0:ℝ) (max (((2:ℕ):ℝ) * (((8 - 1 : ℕ):ℝ) * (1 / Fintype.card K)))
      (((2:ℕ):ℝ) * ((2:ℕ):ℝ) * (((2048 * (g A).e : ℕ):ℝ) * (1 / Fintype.card K)))) ≤ _
    rw [ge, hK]; norm_num
  have d : (curveSys A).Z.O.δ = 1 / (2 ^ 128) ^ 8 := by
    show 1 / (Fintype.card K : ℝ) ^ Fintype.card (Fin 8) = _
    rw [hK, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have i : (curveSys A).π.iota = 2 := rfl
  have z : (curveSys A).π.n0 = 2 ^ 125 := rfl
  have := (curveSys A).extraction (η := 1 / 2 ^ 256) id run J T claims last hn (by rw [u, z]; norm_num) (by rw [z]; omega)
    (by rw [u']; show _ ≤ 2 ^ (23 + 1) - 2; norm_num) (fun d r => by rw [← cardDig hK]; exact eta d r) (by rw [d]; positivity)
    (by rw [d]; norm_num) (fun d => by rw [← cardDig hK]; exact nonce d) (by rw [u, i]; norm_num)
  rw [u, u', i] at this
  have t0 : 0 ≤ t := run.nonneg
  have k : k0 ≤ 2 ^ 40 := le_trans (Nat.le_add_left _ _) hn
  have b := (bound_mono (ι := 2) (u := 2723842) (u' := 2723842) (n := 2 ^ 40) (η := 1 / 2 ^ 256) (by positivity) (by positivity)
    le_rfl le_rfl hN k ht e).trans curve_num
  unfold bound at b
  refine this.trans (le_trans (le_of_eq ?_) b)
  norm_num
open LowDegreeOracle.Stair.QuantumLocator
lemma one_point {K σ : Type} [Field K] [Fintype σ] (z : σ → K) : 2 * #(offCube {z}) + #(onCube {z}) ≤ 2 := by
  by_cases h : ∀ w, pt K w ≠ z
  · rw [show onCube {z} = ∅ from filter_false_of_mem (by simpa using h)]
    have : #(offCube {z}) ≤ 1 := (card_filter_le _ _).trans (by simp)
    simp; omega
  · push Not at h; obtain ⟨w, rfl⟩ := h
    rw [show offCube {pt K w} = ∅ from filter_false_of_mem (by simp), show onCube {pt K w} = {w} by ext v; simp [onCube, pt_inj.eq_iff]]
    simp
lemma point_weight (z : Pt K) (o) : (proto K).weight (curveSys A).cl o (offCube {z}) (onCube {z}) ≤ 2 :=
  le_trans (add_le_add le_rfl ((card_le_card sdiff_subset).trans card_image_le)) (one_point z)
end QueryPcd
