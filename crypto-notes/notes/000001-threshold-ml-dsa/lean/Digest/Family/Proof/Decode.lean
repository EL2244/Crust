import Digest.Family.Statement
import Digest.Proof.Decode

/-! # Decoding in the family -/

namespace Digest.Family

open Finset Matrix

variable {p : Params} {ι : Type}

/-- A coefficient of a product, when each coefficient of the second factor has a bound of its own. -/
theorem abs_mul_le {n : ℕ} [NeZero n] (f g : Poly n ℤ) (b : Fin n → ℤ) (hg : ∀ v, |g v| ≤ b v) (u : Fin n) :
    |(f * g) u| ≤ ∑ v, |f (u - v)| * b v := by
  rw [Poly.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  have : |(Poly.sign u v : ℤ)| = 1 := by unfold Poly.sign; split_ifs <;> simp
  rw [abs_mul, this, one_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg v) (abs_nonneg _)

theorem abs_sub_half {x : ℤ} {b : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ b) : |x - half b| ≤ half b := by
  rw [abs_le, half]; omega

/-- An opening gives integer remainders at all places, within their bounds where the digest shows them. -/
theorem remainders {S D : Value p} (h : ∀ t g u, ∀ b ∈ allowance p t g u, ∃ τ : ℕ, τ ≤ b ∧ D t g u + τ = S t g u) :
    ∃ τ : Matrix (Row p) (Fin p.cols) (RZ p), D + red p τ = S ∧
      ∀ t g u, ∀ b ∈ allowance p t g u, 0 ≤ τ t g u ∧ τ t g u ≤ b := by
  have each : ∀ t g u, ∃ τ : ℕ, D t g u + τ = S t g u ∧ ∀ b ∈ allowance p t g u, τ ≤ b := by
    intro t g u
    rcases e : allowance p t g u with _ | b
    · exact ⟨(S t g u - D t g u).val, by simp, by simp⟩
    · obtain ⟨τ, h1, h2⟩ := h t g u b e
      exact ⟨τ, h2, by simpa using h1⟩
  choose τ h1 h2 using each
  refine ⟨.of fun t g => .of fun u => τ t g u, ?_, fun t g u b hb => ⟨by simp, by simpa using h2 t g u b hb⟩⟩
  ext t g u
  simpa [red] using h1 t g u

/-- The middle digits and the middle remainders. -/
def midDigits (p : Params) : Digits p := .of fun c g => .of fun u => (half (p.bound c g u) : ℕ)
def midRest (p : Params) : Matrix (Row p) (Fin p.cols) (RZ p) :=
  .of fun t _ => .of fun _ => (half (t.elim (fun _ => p.ρ) fun _ => p.ρ') : ℕ)

/-- What the decoder computes, for errors and remainders of any size. -/
theorem decode_apply [DecidableEq ι] {M : ι → KeyMatrix p} {s : Finset ι} {j : ι} {K : Trapdoor p} {D : Value p}
    {X : ι → Digits p} {E} {τ : Matrix (Row p) (Fin p.cols) (RZ p)} (hj : j ∈ s) (hM : Encrypts p M s j K E)
    (sum : D + red p τ = ∑ i ∈ s, M i * red p (X i)) {c g u} (h0 : p.bound c g u ≠ 0) :
    decode p K (∑ i ∈ s, M i) D c g u = (ZMod.val ((p.Λ * X j c g u + (p.Λ / 2 : ℕ) +
      noise s K E (fun i => X i - midDigits p) (τ - midRest p) c g u : ℤ) : ZMod p.P) / p.Λ : ℕ) := by
  have centred : ∀ t, (D + red p (midRest p) - (∑ i ∈ s, M i) * red p (midDigits p) : Value p) t g =
      (∑ i ∈ s, M i * (X i - midDigits p).map (Poly.map (Int.castRingHom (ZMod p.P)))) t g -
        Poly.map (Int.castRingHom (ZMod p.P)) ((τ - midRest p) t g) := by
    intro t
    have h := congrFun (congrFun sum t) g
    simp only [red, Matrix.map_sub _ (map_sub _), Matrix.mul_sub, sum_sub_distrib, ← Matrix.sum_mul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, map_sub] at h ⊢
    linear_combination h
  have hp := phase_eq _ hj p.Λ M K E (fun i => X i - midDigits p) (τ - midRest p) _ c g hM
    (fun t => centred _) (centred _)
  simp only [decode, Matrix.of_apply, Poly.of_apply, if_neg h0]
  rw [← recentre p.Λ (half (p.bound c g u)) _ _ _ u (X j c g u) hp rfl]
  rfl

theorem decodingNarrow (p : Params) : DecodingNarrow p := by
  intro room ι _ M s j K D X ⟨hj, E, hM, narrow⟩ ⟨hX, hτ⟩
  obtain ⟨τ, sum, within⟩ := remainders hτ
  ext c g u
  have hx := hX j hj c g u
  by_cases h0 : p.bound c g u = 0
  · simp only [decode, Matrix.of_apply, Poly.of_apply, if_pos h0]
    rw [h0] at hx; omega
  rw [decode_apply hj hM sum h0]
  refine round_eq p.Λ _ _ hx.1 ?_ (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (narrow c g u h0))
  · have : ((p.Λ * (p.bound c g u + 1) : ℕ) : ℤ) ≤ p.P := by exact_mod_cast room c g u
    push_cast at this
    nlinarith [hx.2, Int.natCast_nonneg p.Λ]
  · simp only [noise, Poly.sub_apply, Poly.add_apply, Poly.sum_apply]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
        abs_mul_le _ _ _ (fun v => abs_sub_half (hX i hi a g v).1 (hX i hi a g v).2) u)
    · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => Poly.abs_mul_le _ _ _
        (fun v => abs_sub_half (within (.inl t) g v _ rfl).1 (within (.inl t) g v _ rfl).2) u)
    · have := within (.inr c) g u p.ρ' (by simp [allowance, h0])
      exact abs_sub_half this.1 this.2

/-- Greatest sizes bound the sums of sizes. -/
theorem IsTrapdoor.narrow [DecidableEq ι] {M : ι → KeyMatrix p} {s : Finset ι} {j : ι} {K : Trapdoor p}
    (slack : Slack p) (h : IsTrapdoor p M s j K) : IsNarrow p M s j K := by
  obtain ⟨hj, hs, hK, E, hM, hE⟩ := h
  refine ⟨hj, E, hM, fun c g u _ => ?_⟩
  have errors : ∑ i ∈ s, ∑ a, ∑ v, |E i c a (u - v)| * half (p.bound a g v) ≤
      (p.limit : ℤ) * p.ηE * ∑ a, ∑ v, (half (p.bound a g v) : ℤ) := by
    calc _ ≤ ∑ _i ∈ s, (p.ηE : ℤ) * ∑ a, ∑ v, (half (p.bound a g v) : ℤ) := sum_le_sum fun i hi => by
          simp only [mul_sum]
          exact sum_le_sum fun a _ => sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_right (hE i hi c a _) (by positivity)
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  have secret : ∑ t, (∑ v, |K c t v|) * (half p.ρ : ℤ) ≤ (p.rank : ℤ) * p.n * p.ηK * half p.ρ := by
    calc _ ≤ ∑ _t : Fin p.rank, (∑ _v : Fin p.n, (p.ηK : ℤ)) * half p.ρ := sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_right (sum_le_sum fun v _ => hK c t v) (by positivity)
      _ = _ := by simp [mul_assoc]
  have := slack g
  zify at this
  linarith

theorem decoding (p : Params) : Decoding p := fun room slack _ _ M s j K D X h =>
  decodingNarrow p room M s j K D X (h.narrow slack)

theorem abs_small {η : ℕ} (b : Coins p η) (u : Fin p.n) : |small p b u| ≤ η := by
  have one : ∀ i, |((b u i).1.toNat : ℤ) - (b u i).2.toNat| ≤ 1 := fun i => by
    rcases b u i with ⟨_ | _, _ | _⟩ <;> simp
  simpa [small] using (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => one i)

theorem worldTrapdoor (p : Params) : WorldTrapdoor p := by
  intro A ι _ _ _ K T addr s j hw inj hj hs
  rw [world, PMF.support_map] at hw
  obtain ⟨z, -, hz⟩ := hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
  refine ⟨hj, hs, fun r t => abs_small _, fun i => .of fun r c => small p ((z.2 (addr i) c).2 r),
    fun i hi => ?_, fun i _ r c => abs_small _⟩
  have same : addr i = addr j ↔ i = j := ⟨inj hi hj, congrArg addr⟩
  ext1 r c
  simp only [shift, Equiv.coe_addRight, Pi.add_apply, Pi.single_apply, same, stack, red, lwe,
    toRows₂_apply, toRows₁_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    fromRows_apply_inl, fromRows_apply_inr, Matrix.of_apply]
  split_ifs <;> simp only [fromRows_apply_inl, fromRows_apply_inr, Matrix.zero_apply, add_zero]

end Digest.Family
