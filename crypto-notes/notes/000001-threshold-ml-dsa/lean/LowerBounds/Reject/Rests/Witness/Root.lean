import LowerBounds.Reject.Rests.Witness.Wide
import LowerBounds.Reject.Rests.Proof.NumCell
/-! # The closed form and the share of the key at 17 of 17 -/
noncomputable section
namespace LowerBounds.Reject.Rests.Witness
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Witness LowerBounds.Reject.Masked.Counts
open LowerBounds.Reject.Gauss (Vec negacyclic width65 Hard)
open scoped NNReal ENNReal

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]

namespace Root

/-- The numbers for rests of length 1. -/
def one : Num.Cell := ⟨8, 9 / 2, 151 / 100, 1, 1, 0.020277 ^ 2, 27 / 10, 25, 10⟩

/-- The numbers for rests of length 2. -/
def two : Num.Cell := ⟨8, 9 / 2, 151 / 100, 4, 4, 0.020277 ^ 2, 11 / 2, 25, 10⟩

theorem one_ok : one.Ok 15 := by decide +kernel

theorem two_ok : two.Ok 100 := by decide +kernel

theorem one_w : (one.w : ℝ) = 128 / 1225 := by norm_num [Num.Cell.w, one]

theorem two_w : (two.w : ℝ) = 128 / 1225 := by norm_num [Num.Cell.w, two]

theorem named_dot (e : Fin 17 → Fin M) (he : Function.Injective e) (h i : Fin 17) :
    named e h ⬝ᵥ named e i = if i = h then 1 else 0 := by
  simp [named, Pi.single_apply, he.eq_iff, eq_comm]

theorem key_dot (e : Fin 17 → Fin M) (he : Function.Injective e) (i : Fin 17) : (∑ h, named e h) ⬝ᵥ named e i = 1 := by
  simp [sum_dotProduct, named_dot e he]

theorem inClass (data : Measure D) [IsProbabilityMeasure data] {c : D → Fin 256 → ℤ} (hm : Measurable c)
    (hc : ∀ d, IsChallenge (c d)) {e : Fin 17 → Fin M} (he : Function.Injective e) (k : Kind) :
    InClass (wide data c e) (named e) (named e) k 49 (1 / 2 ^ 64) (128 / 1225) := by
  obtain ⟨h1, -, h3, h4⟩ := wide_facts data hm hc he
  exact ⟨h1, by norm_num, by rw [wide_base]; norm_num, fun h => ⟨key_dot e he h, by simp [named_dot e he], named_dot e he h⟩,
    h3 k, by norm_num, h4 _ _ _ (fun J => singleton_nonempty J) fun J h hh => Pi.single_eq_of_ne (he.ne (by simpa using hh)) _,
    fun r => (wide_weight data c e r).trans (by norm_num), by norm_num, by norm_num⟩

theorem factor_named (e : Fin 17 → Fin M) : factor (named e) = 1 := by simp [factor, named]

/-- The right side of `NearShare` at these numbers. -/
theorem side_le (k : Kind) {b p : ℝ} (hb : 0.02 ^ 2 ≤ b) (hp : 1 / 22 ≤ p) :
    2 * √(1 / 2 ^ 64 / p) ≤ 1 / 2 ∧ √(1 / b + 2 * (1 + (17 : ℕ) ^ 2 * 1)) * (2 * √(1 / 2 ^ 64 / p) +
      2 * √(gap k (17 : ℕ) 1 (128 / 1225) (49 * (128 / 1225) / (256 : ℕ)) 12 * (1 / 2 ^ 64) / p) +
      √(rare k (17 : ℕ) (256 : ℕ) (128 / 1225) (49 * (128 / 1225) / (256 : ℕ)) 12) / p) < 1 / 2 ^ 17 := by
  have p0 : 0 < p := by linarith
  have r : ∀ {a s : ℝ}, 0 ≤ s → 0 ≤ a → a * 22 ≤ s ^ 2 → √(a / p) ≤ s := fun {a s} hs ha h =>
    sqrt_le_iff.2 ⟨hs, by rw [div_le_iff₀ p0]; nlinarith⟩
  have h1 : √(1 / 2 ^ 64 / p) ≤ 5 / 2 ^ 32 := r (by norm_num) (by norm_num) (by norm_num)
  have h2 : √(gap k (17 : ℕ) 1 (128 / 1225) (49 * (128 / 1225) / (256 : ℕ)) 12 * (1 / 2 ^ 64) / p) ≤ 25 / 2 ^ 32 := by
    cases k <;> exact r (by norm_num) (by norm_num [gap]) (by norm_num [gap])
  have h3 : √(1 / b + 2 * (1 + (17 : ℕ) ^ 2 * 1)) ≤ 56 := sqrt_le_iff.2 ⟨by norm_num, by
    have := one_div_le_one_div_of_le (by norm_num) hb
    norm_num at this ⊢; linarith⟩
  have lg : log 12 ≤ 3 := (log_le_iff_le_exp (by norm_num)).2 (by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3))
  have ex : exp (-76) ≤ 1 / 2 ^ 76 := by
    rw [exp_neg, one_div, show (76 : ℝ) = (76 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1 : ℝ)]) 76)
  have h4 : √(rare k (17 : ℕ) (256 : ℕ) (128 / 1225) (49 * (128 / 1225) / (256 : ℕ)) 12) ≤ 47 / 2 ^ 38 :=
    sqrt_le_iff.2 ⟨by norm_num, by
      cases k <;> simp only [rare] <;>
        refine (mul_le_mul_of_nonneg_left ((exp_le_exp.2 (by rw [div_le_iff₀ (by norm_num)]; push_cast; linarith)).trans ex)
          (by norm_num)).trans (by norm_num)⟩
  have h5 : √(rare k (17 : ℕ) (256 : ℕ) (128 / 1225) (49 * (128 / 1225) / (256 : ℕ)) 12) / p ≤ 47 / 2 ^ 38 * 22 := by
    rw [div_le_iff₀ p0]; linarith
  refine ⟨by linarith, lt_of_le_of_lt (mul_le_mul h3 (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two)
    (mul_le_mul_of_nonneg_left h2 zero_le_two)) h5) (by positivity) (by norm_num)) (by norm_num)⟩

theorem pass_ge {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) (h : 1 / 22 ≤ S.pass) : 1 / 22 ≤ S.pass.toReal := by
  have := hS.1
  have top : S.pass ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono (g := fun _ => 1) fun d =>
    (lintegral_mono (g := fun _ => 1) fun E => (lintegral_mono (g := fun _ => 1) fun y =>
      ENNReal.coe_le_one_iff.2 (hS.2.2.2.1 _ _ _)).trans (by simp)).trans (by simp)).trans (by simp))
  simpa using ENNReal.toReal_mono top h

end Root
open Root

/-- **Witness for the closed form.** At 17 of 17 with independent parts, for any data, ML-DSA-65 challenges and either kind, at the
reference widths, the hard pair `(1.41, 6.3)` and error `2^-64`, the joint cut meets every premise of `WholeRoot`. It passes at least
once in 22 attempts, and the bound at these numbers lies under 1/15. -/
theorem witness_root (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) (k : Kind) :
    ∃ (S : Model 17 11 256 17 D) (ψ v : Fin 17 → Fin 17 → ℝ) (w K θ : ℝ), S.data = data ∧ (∀ d, S.chal d = negacyclic (c d)) ∧
      S.width = width65 ∧ (∀ r, S.spread r = if r.val < 5 then 6.3 else 1.41) ∧ 1 / 22 ≤ S.pass ∧
      InClass S ψ v k 49 (1 / 2 ^ 64) w ∧ 1 ≤ K ∧ 1 < θ ∧
      let ς := 49 * w / (256 : ℕ)
      let x := (1 + √(weightSq K v)) * √(gap k (17 : ℕ) (factor v) w ς θ * (1 / 2 ^ 64))
      x < 1 ∧ (kept K ((17 : ℕ) ^ 2 * factor v * S.base 49) ς / (1 - x) + rare k (17 : ℕ) (256 : ℕ) w ς θ) / (1 - x) < 1 / 15 :=
  ⟨wide data c id, named id, named id, one.w, one.K, one.θ, rfl, fun _ => rfl, rfl, fun _ => rfl,
    (wide_facts data hm hc Function.injective_id).2.1, one_w ▸ inClass data hm hc Function.injective_id k,
    by norm_num [Root.one], by norm_num [Root.one], by
      simpa using Num.Cell.sound one_ok k (fun h => by simp [named]) (by rw [factor_named]; norm_num [Root.one])
        (by rw [factor_named]; norm_num [Root.one]) (base := (wide data c id).base 49) (by rw [wide_base]; norm_num [Root.one])⟩

/-- **Control: the proof must be key-free.** The test that always passes meets all other premises of `WholeRoot`, where the bound
lies under 1/15. -/
theorem control_always (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) (k : Kind) :
    ∃ (S : Model 17 11 256 17 D) (ψ v : Fin 17 → Fin 17 → ℝ) (w K θ : ℝ), S.pass = 1 ∧ S.Ok 49 ∧ 0 < S.base 49 ∧
      (∀ h, S.key ⬝ᵥ ψ h = 1 ∧ ψ h ⬝ᵥ ψ h ≤ 1 ∧ ∀ i, v h ⬝ᵥ ψ i = if i = h then 1 else 0) ∧ Reads S v k ∧
      (∀ r, S.weight 49 r ≤ w) ∧ 49 * w / (256 : ℕ) ≤ 1 / 2 ∧ w < 1 ∧ 1 ≤ K ∧ 1 < θ ∧
      let ς := 49 * w / (256 : ℕ)
      let x := (1 + √(weightSq K v)) * √(gap k (17 : ℕ) (factor v) w ς θ * (1 / 2 ^ 64))
      x < 1 ∧ (kept K ((17 : ℕ) ^ 2 * factor v * S.base 49) ς / (1 - x) + rare k (17 : ℕ) (256 : ℕ) w ς θ) / (1 - x) < 1 / 15 := by
  obtain ⟨S, ψ, v, w, K, θ, -, ch, -, -, -, ⟨ok, -, hb, hv, -, -, -, hw, h1, h2⟩, h3⟩ := witness_root D data c hm hc k
  have ok' : Model.Ok ({ S with acc := fun _ _ _ => 1 } : Model 17 11 256 17 D) 49 :=
    ⟨ok.1, ok.2.1, measurable_const, fun _ _ _ => le_rfl, ok.2.2.2.2⟩
  exact ⟨{ S with acc := fun _ _ _ => 1 }, ψ, v, w, K, θ, pass_one ok' fun _ _ _ => rfl, ok', hb, hv,
    reads_blind (S := { S with acc := fun _ _ _ => 1 }) ch (fun _ _ _ _ => rfl) _ _, hw, h1, h2, h3⟩

/-- **Control: the test must read along the rests.** A test that reads along shorter vectors meets all other premises of
`WholeRoot` for rests with `F = 4`. It passes at least once in 22 attempts, where the bound lies under 1/100. -/
theorem control_other (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) (k : Kind) :
    ∃ (S : Model 17 11 256 18 D) (ψ v : Fin 17 → Fin 18 → ℝ) (w K θ : ℝ), 1 / 22 ≤ S.pass ∧ S.Ok 49 ∧ 0 < S.base 49 ∧
      (∀ h, S.key ⬝ᵥ ψ h = 1 ∧ ψ h ⬝ᵥ ψ h ≤ 1 ∧ ∀ i, v h ⬝ᵥ ψ i = if i = h then 1 else 0) ∧
      (∀ d, S.chal d = negacyclic (c d)) ∧ Masked.KeyFree S (fun h => {h}) ψ (1 / 2 ^ 64) ∧
      (∀ r, S.weight 49 r ≤ w) ∧ 49 * w / (256 : ℕ) ≤ 1 / 2 ∧ w < 1 ∧ 1 ≤ K ∧ 1 < θ ∧
      let ς := 49 * w / (256 : ℕ)
      let x := (1 + √(weightSq K v)) * √(gap k (17 : ℕ) (factor v) w ς θ * (1 / 2 ^ 64))
      x < 1 ∧ (kept K ((17 : ℕ) ^ 2 * factor v * S.base 49) ς / (1 - x) + rare k (17 : ℕ) (256 : ℕ) w ς θ) / (1 - x) < 1 / 100 := by
  have he := Fin.castSucc_injective 17
  obtain ⟨ok, -, hb, hv, -, -, hk, hw, h1, h2⟩ := inClass data hm hc he k
  let v : Fin 17 → Fin 18 → ℝ := fun h => named Fin.castSucc h + Pi.single (Fin.last 17) √3
  have z : ∀ h : Fin 17, named Fin.castSucc h (Fin.last 17) = 0 := fun h => Pi.single_eq_of_ne (Fin.castSucc_lt_last h).ne' _
  have nv : ∀ h, v h ⬝ᵥ v h = 4 := fun h => by
    simp only [v, add_dotProduct, dotProduct_add, named_dot _ he, single_dotProduct, dotProduct_single, Pi.add_apply, z,
      Pi.single_eq_same, zero_add, mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num
  have F : factor v = 4 := by simp only [factor, nv]; norm_num
  refine ⟨wide data c Fin.castSucc, named Fin.castSucc, v, two.w, two.K, two.θ, (wide_facts data hm hc he).2.1, ok, hb,
    fun h => ⟨(hv h).1, (hv h).2.1, fun i => ?_⟩, fun _ => rfl, hk, two_w ▸ hw, two_w ▸ h1, two_w ▸ h2, by norm_num [two],
    by norm_num [two], ?_⟩
  · simp only [v, add_dotProduct, named_dot _ he, single_dotProduct, z, mul_zero, add_zero]
  · simpa using Num.Cell.sound two_ok k (v := v) (fun h => by rw [nv]; norm_num) (by rw [F]; norm_num [two])
      (by rw [F]; norm_num [two]) (base := (wide data c Fin.castSucc).base 49) (by rw [wide_base]; norm_num [two])

/-- **Witness for the share of the key.** The same cut meets every premise of `NearShare` for a coalition that misses two signers. It
passes at least once in 22 attempts, the factor on the left is at least 1/2 and the right side lies under `2^-17`. -/
theorem witness_share (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) (k : Kind) :
    ∃ (S : Model 17 11 256 17 D) (ψ v : Fin 17 → Fin 17 → ℝ) (w θ : ℝ) (A : Finset (Fin 17)) (φ : Fin 17 → ℝ), #A = 2 ∧
      InClass S ψ v k 49 (1 / 2 ^ 64) w ∧ 1 < θ ∧ S.key ⬝ᵥ φ = 1 ∧ φ ⬝ᵥ φ ≤ 1 ∧
      Masked.KeyFree S (fun _ : Unit => A) (fun _ => φ) (1 / 2 ^ 64) ∧
      let ς := 49 * w / (256 : ℕ)
      let p := S.pass.toReal
      let V := √(1 / S.base 49 + 2 * (1 + (17 : ℕ) ^ 2 * factor v))
      1 / 22 ≤ p ∧ 1 / 2 ≤ 1 - 2 * √(1 / 2 ^ 64 / p) ∧ V * (2 * √(1 / 2 ^ 64 / p) +
        2 * √(gap k (17 : ℕ) (factor v) w ς θ * (1 / 2 ^ 64) / p) + √(rare k (17 : ℕ) (256 : ℕ) w ς θ) / p) < 1 / 2 ^ 17 := by
  obtain ⟨h1, h2, -, h4⟩ := wide_facts data hm hc (e := id) Function.injective_id
  have hp := pass_ge h1 h2
  obtain ⟨s1, s2⟩ := side_le k (b := (wide data c id).base 49) (by rw [wide_base]; norm_num) hp
  refine ⟨wide data c id, named id, named id, 128 / 1225, 12, {0, 1}, (1 / 2 : ℝ) • (named id 0 + named id 1), rfl,
    inClass data hm hc Function.injective_id k, by norm_num, ?_, ?_, h4 _ _ _ (fun _ => insert_nonempty _ _) fun _ h hh => ?_,
    hp, by linarith, by rwa [factor_named]⟩
  · change (∑ h, named id h) ⬝ᵥ _ = 1
    rw [dotProduct_smul, dotProduct_add, key_dot _ Function.injective_id, key_dot _ Function.injective_id]; norm_num
  · simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, named_dot _ Function.injective_id]; norm_num
  · simp only [mem_insert, mem_singleton, not_or] at hh
    simp [named, hh.1, hh.2]

/-- **Control: the proof must cover the further coalition.** With a direction against which the cut has no proof, all other
premises of `NearShare` hold, `δ = 1` and the inequality fails. -/
theorem control_uncovered (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) (k : Kind) :
    ∃ (S : Model 17 11 256 17 D) (ψ v : Fin 17 → Fin 17 → ℝ) (w θ : ℝ) (A : Finset (Fin 17)) (φ : Fin 17 → ℝ),
      InClass S ψ v k 49 (1 / 2 ^ 64) w ∧ 1 < θ ∧ A.Nonempty ∧ S.key ⬝ᵥ φ = 1 ∧ φ ⬝ᵥ φ ≤ 1 ∧
      let ς := 49 * w / (256 : ℕ)
      let p := S.pass.toReal
      let V := √(1 / S.base 49 + 2 * (1 + (17 : ℕ) ^ 2 * factor v))
      0 < p ∧ V * (2 * √(1 / 2 ^ 64 / p) + 2 * √(gap k (17 : ℕ) (factor v) w ς θ * (1 / 2 ^ 64) / p) +
        √(rare k (17 : ℕ) (256 : ℕ) w ς θ) / p) < |1 - ∑ h ∈ A, v h ⬝ᵥ φ| * (1 - 2 * √(1 / 2 ^ 64 / p)) := by
  obtain ⟨h1, h2, -, -⟩ := wide_facts data hm hc (e := id) Function.injective_id
  have hp := pass_ge h1 h2
  obtain ⟨s1, s2⟩ := side_le k (b := (wide data c id).base 49) (by rw [wide_base]; norm_num) hp
  refine ⟨wide data c id, named id, named id, 128 / 1225, 12, {0}, named id 1, inClass data hm hc Function.injective_id k,
    by norm_num, singleton_nonempty _, key_dot _ Function.injective_id _, by simp [named], by linarith, ?_⟩
  rw [factor_named, sum_singleton, named_dot _ Function.injective_id, if_neg (by decide), sub_zero, abs_one, one_mul]
  linarith [show (1 : ℝ) / 2 ^ 17 < 1 / 2 by norm_num]

end LowerBounds.Reject.Rests.Witness
