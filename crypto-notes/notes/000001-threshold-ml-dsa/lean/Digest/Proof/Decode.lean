import Digest.Statement

/-!
# Decoding

The first part holds for any degree, modulus and shape: the phase is a multiple of the planted
digits plus a noise, the noise is bounded by sums of sizes, and division recovers the digit. The
second part puts in the numbers.
-/

namespace Digest

open Finset Matrix

section General

variable {n m : ℕ} [NeZero n] {k w g ι : Type} [Fintype k] [Fintype w] [DecidableEq w] [DecidableEq ι]

/-- The noise at the place (c, γ), over the integers, for centred digits Y and remainders σ. -/
def noise (s : Finset ι) (K : Matrix w k (Poly n ℤ)) (E : ι → Matrix w w (Poly n ℤ))
    (Y : ι → Matrix w g (Poly n ℤ)) (σ : Matrix (k ⊕ w) g (Poly n ℤ)) (c : w) (γ : g) : Poly n ℤ :=
  ∑ i ∈ s, ∑ c', E i c c' * Y i c' γ + ∑ t, K c t * σ (.inl t) γ - σ (.inr c) γ

/-- Under a trapdoor for j, the phase is L times the digit of j plus the noise. -/
theorem phase_eq (φ : Poly n ℤ →+* Poly n (ZMod m)) {s : Finset ι} {j : ι} (hj : j ∈ s) (L : ℕ)
    (M : ι → Matrix (k ⊕ w) w (Poly n (ZMod m))) (K : Matrix w k (Poly n ℤ))
    (E : ι → Matrix w w (Poly n ℤ)) (Y : ι → Matrix w g (Poly n ℤ)) (σ : Matrix (k ⊕ w) g (Poly n ℤ))
    (C : Matrix (k ⊕ w) g (Poly n (ZMod m))) (c : w) (γ : g)
    (hM : ∀ i ∈ s, (M i).toRows₂ = K.map φ * (M i).toRows₁ + (E i).map φ + if i = j then L • 1 else 0)
    (hup : ∀ t, C (.inl t) γ = (∑ i ∈ s, M i * (Y i).map φ) (.inl t) γ - φ (σ (.inl t) γ))
    (hlow : C (.inr c) γ = (∑ i ∈ s, M i * (Y i).map φ) (.inr c) γ - φ (σ (.inr c) γ)) :
    (C.toRows₂ - K.map φ * C.toRows₁) c γ = φ (L * Y j c γ + noise s K E Y σ c γ) := by
  have row : ∀ i ∈ s, (M i * (Y i).map φ) (.inr c) γ =
      ∑ t, φ (K c t) * (M i * (Y i).map φ) (.inl t) γ + ∑ c', φ (E i c c') * φ (Y i c' γ) +
        if i = j then L * φ (Y i c γ) else 0 := by
    intro i hi
    have h := congrArg (fun B => (B * (Y i).map φ) c γ) (hM i hi)
    simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.add_apply] at h
    refine h.trans ?_
    congr 1
    split_ifs
    · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, nsmul_eq_mul, Matrix.map_apply]
    · simp
  have hsum : ∑ i ∈ s, (if i = j then (L : Poly n (ZMod m)) * φ (Y i c γ) else 0) = L * φ (Y j c γ) := by
    simp [hj]
  simp only [Matrix.sub_apply, toRows₂_apply, hlow, Matrix.mul_apply (M := K.map φ), toRows₁_apply,
    hup, Matrix.sum_apply, Matrix.map_apply, noise, map_add, map_sub, map_sum, map_mul, map_natCast]
  rw [sum_congr rfl row, sum_add_distrib, sum_add_distrib, hsum, sum_comm (s := s)]
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  ring

omit [DecidableEq w] [DecidableEq ι] in
/-- The size of the noise, from the sums of the sizes of the errors and of the trapdoor. -/
theorem abs_noise_le (s : Finset ι) (K : Matrix w k (Poly n ℤ)) (E : ι → Matrix w w (Poly n ℤ))
    (Y : ι → Matrix w g (Poly n ℤ)) (σ : Matrix (k ⊕ w) g (Poly n ℤ)) (c : w) (γ : g)
    (a : w → ℤ) (b b' : ℤ) (hY : ∀ i ∈ s, ∀ c' v, |Y i c' γ v| ≤ a c')
    (hup : ∀ t v, |σ (.inl t) γ v| ≤ b) (u : Fin n) (hlow : |σ (.inr c) γ u| ≤ b') :
    |noise s K E Y σ c γ u| ≤
      ∑ i ∈ s, ∑ c', (∑ v, |E i c c' v|) * a c' + ∑ t, (∑ v, |K c t v|) * b + b' := by
  simp only [noise, Poly.sub_apply, Poly.add_apply, Poly.sum_apply]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hlow)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c' _ => Poly.abs_mul_le _ _ _ (hY i hi c') u)
  · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => Poly.abs_mul_le _ _ _ (hup t) u)

/-- Division by L returns the digit x, if the noise e is under L / 2 in size and nothing wraps. -/
theorem round_eq [NeZero m] (L : ℕ) (x e : ℤ) (hx : 0 ≤ x) (hm : L * (x + 1) ≤ m) (he : 2 * |e| < L) :
    ((ZMod.val ((L * x + (L / 2 : ℕ) + e : ℤ) : ZMod m) / L : ℕ) : ℤ) = x := by
  have h1 := neg_abs_le e
  have h2 := le_abs_self e
  have lo : (0 : ℤ) ≤ (L / 2 : ℕ) + e := by omega
  have hi : ((L / 2 : ℕ) : ℤ) + e < L := by omega
  have hL : (0 : ℤ) < L := by omega
  have hLx : (0 : ℤ) ≤ L * x := mul_nonneg hL.le hx
  rw [Int.natCast_div, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by nlinarith), add_assoc,
    add_comm, Int.add_mul_ediv_left _ _ hL.ne', Int.ediv_eq_zero_of_lt lo hi, zero_add]

/-- One coefficient of the decoder: the phase f holds L times the centred digit y plus a noise. -/
theorem recentre (L a : ℕ) (f : Poly n (ZMod m)) (y e : Poly n ℤ) (u : Fin n) (x : ℤ)
    (hf : f = Poly.map (Int.castRingHom (ZMod m)) ((L : Poly n ℤ) * y + e)) (hy : y u = x - a) :
    f u + ((L * a + L / 2 : ℕ) : ZMod m) = ((L * x + (L / 2 : ℕ) + e u : ℤ) : ZMod m) := by
  simp only [hf, Poly.map_apply, Poly.add_apply, Poly.natCast_mul_apply, hy, eq_intCast]
  generalize L / 2 = b
  push_cast; ring

end General

theorem P_eq : P = 69201603452929 := by norm_num [P]
theorem Λ_eq : Λ = 41813657675 := by norm_num [Λ, P]

private theorem sum_abs_le {f : RZ} {b : ℤ} (h : Within (-b) b f) : ∑ v, |f v| ≤ 256 * b := by
  calc ∑ v, |f v| ≤ ∑ _v : Fin 256, b := sum_le_sum fun v _ => abs_le.2 (h v)
    _ = 256 * b := by simp

private theorem abs_centred {f : RZ} {b : ℕ} (h : Within 0 b f) (v : Fin 256) :
    |(f - middle b) v| ≤ ((b + 1) / 2 : ℕ) := by
  have := h v
  simp only [Poly.sub_apply, middle, Poly.of_apply, abs_le]
  omega

/-- The middle digits and the middle remainders. -/
def midDigits : Digits := .of fun c g => middle (bound c g)
def midRest : Matrix Row (Fin 6) RZ := .of fun _ _ => middle ρ

theorem used_of_ne {c : Fin 2} {g : Fin 6} (h : bound c g ≠ 0) : Used (.inr c) g := by
  rintro ⟨hc, rfl⟩
  obtain rfl : c = 1 := Sum.inr.inj hc
  exact h rfl

theorem used_upper (t : Fin 16) (g : Fin 6) : Used (.inl t) g := fun h => by simp at h

/-- What the decoder computes, for errors and remainders of any size. -/
theorem decode_apply {ι : Type} [DecidableEq ι] {M : ι → KeyMatrix} {s : Finset ι} {j : ι}
    {K : Trapdoor} {D : Value} {X : ι → Digits} {E : ι → Matrix (Fin 2) (Fin 2) RZ}
    {τ : Matrix Row (Fin 6) RZ} (hj : j ∈ s)
    (hM : ∀ i ∈ s, (M i).toRows₂ = red K * (M i).toRows₁ + red (E i) + if i = j then Λ • 1 else 0)
    (hτ : ∀ t g, Used t g → D t g + red τ t g = (∑ j ∈ s, M j * red (X j)) t g)
    {c : Fin 2} {g : Fin 6} (h0 : bound c g ≠ 0) (u : Fin 256) :
    decode K (∑ i ∈ s, M i) D c g u = (ZMod.val ((Λ * X j c g u + (Λ / 2 : ℕ) +
      noise s K E (fun i => X i - midDigits) (τ - midRest) c g u : ℤ) : ZMod P) / Λ : ℕ) := by
  have centred : ∀ t, Used t g → (D + red midRest - (∑ i ∈ s, M i) * red midDigits : Value) t g =
      (∑ i ∈ s, M i * (X i - midDigits).map (Poly.map (Int.castRingHom (ZMod P)))) t g -
        Poly.map (Int.castRingHom (ZMod P)) ((τ - midRest) t g) := by
    intro t ht
    have h := hτ t g ht
    simp only [red, Matrix.map_sub _ (map_sub _), Matrix.mul_sub, sum_sub_distrib, ← Matrix.sum_mul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, map_sub] at h ⊢
    linear_combination h
  have hp := phase_eq _ hj Λ M K E (fun i => X i - midDigits) (τ - midRest) _ c g hM
    (fun t => centred _ (used_upper t g)) (centred _ (used_of_ne h0))
  simp only [decode, Matrix.of_apply, Poly.of_apply, if_neg h0]
  rw [← recentre Λ ((bound c g + 1) / 2) _ _ _ u (X j c g u) hp rfl]
  rfl

theorem decoding : Decoding := by
  intro ι _ M s j K D X ⟨hj, hs, hK, hM⟩ ⟨hX, τ, hτ⟩
  choose! E hE hM using hM
  ext c g u
  have hx := hX j hj c g u
  by_cases h0 : bound c g = 0
  · simp only [decode, Matrix.of_apply, Poly.of_apply, if_pos h0]
    rw [h0] at hx; omega
  rw [decode_apply hj hM (fun t g h => (hτ t g h).2) h0]
  have hb := abs_noise_le s K E (fun i => X i - midDigits) (τ - midRest) c g
    (fun c' => ((bound c' g + 1) / 2 : ℕ)) ((ρ + 1) / 2 : ℕ) ((ρ + 1) / 2 : ℕ)
    (fun i hi c' v => abs_centred (hX i hi c' g) v)
    (fun t v => abs_centred (hτ _ g (used_upper t g)).1 v) u (abs_centred (hτ _ g (used_of_ne h0)).1 u)
  -- The two half ranges of a column add to at most 1,338.
  have half : ∑ c', (((bound c' g + 1) / 2 : ℕ) : ℤ) ≤ 1338 := by
    fin_cases g <;> simp [Fin.sum_univ_two, bound]
  have errors : ∑ i ∈ s, ∑ c', (∑ v, |E i c c' v|) * (((bound c' g + 1) / 2 : ℕ) : ℤ) ≤
      4096 * (256 * 6 * 1338) := by
    calc _ ≤ ∑ _i ∈ s, (256 * 6 * 1338 : ℤ) := sum_le_sum fun i hi => by
          calc _ ≤ ∑ c', 256 * 6 * (((bound c' g + 1) / 2 : ℕ) : ℤ) := sum_le_sum fun c' _ =>
                mul_le_mul_of_nonneg_right (sum_abs_le (hE i hi c c')) (by positivity)
            _ ≤ _ := by rw [← mul_sum]; omega
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; omega
  have secret : ∑ t, (∑ v, |K c t v|) * (((ρ + 1) / 2 : ℕ) : ℤ) ≤ 16 * (256 * 2097947) := by
    calc _ ≤ ∑ _t : Fin 16, (256 * 2097947 : ℤ) := sum_le_sum fun t _ =>
          mul_le_mul (sum_abs_le (hK c t)) (by simp [ρ]) (by positivity) (by norm_num)
      _ = _ := by simp
  have top : (bound c g : ℤ) ≤ 1654 := by fin_cases c <;> fin_cases g <;> simp [bound]
  refine round_eq Λ _ _ hx.1 ?_ ?_
  · rw [Λ_eq, P_eq]; omega
  · -- The noise is at most 17,013,256,987 in size, and twice that is under Λ.
    have : (((ρ + 1) / 2 : ℕ) : ℤ) = 2097947 := by simp [ρ]
    have := Λ_eq
    omega

end Digest
