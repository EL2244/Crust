import LatticeFold.Grinding
/-! The statements of the extraction theorem. The protocol, the extractor and the reductions are defined in
LatticeFold/FoldModel.lean, and Hard, Tuned and bound in LatticeFold/Extraction.lean. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets Run
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ} {A K : Type} [Fintype A] [Fintype K]

/-- The general form. The key κ has the weights wK, and 𝔯 κ is the protocol and the prover under κ. -/
theorem extraction_general {wK : K → ℝ} (k0 : ∀ κ, 0 ≤ wK κ) (k1 : ∑ κ, wK κ = 1) {𝔯 : K → Run 𝕊 μ0 ε A} {q : ℕ}
    {τ0 β0 ηb Ah Az CR α φ : ℝ} (r0 : 0 < 𝕊.r) (τp : 0 < τ0) (βp : 0 < β0) (β1 : β0 < 1) (ηp : 0 < ηb) (η1 : ηb < 1)
    (t : Tuned 𝔯 q τ0 β0 ηb) (hμ : μ0 / Fintype.card 𝕊.O ≤ ηb / (4 * (q + 1) * (q + (𝕊.r + 1))))
    (hε : 16 * (Real.log (2 / √β0) / √τ0 + 2) ^ 2 * ∑ j, ε j ≤ 1) (φ0 : 0 ≤ φ) (h : Hard wK 𝔯 Ah Az CR α φ) :
    mean wK (fun κ => (𝔯 κ).fail) ≤ bound 𝕊.r 𝕊.k ηb (4 * (q + 1) * (q + (𝕊.r + 1)) * τ0 + 𝕊.r * β0) Ah Az CR α φ :=
  general_core ⟨k0, k1⟩ r0 τp βp β1 ηp η1 t hμ hε φ0 h

/-- Four rounds. -/
theorem extraction_four {wK : K → ℝ} (k0 : ∀ κ, 0 ≤ wK κ) (k1 : ∑ κ, wK κ = 1) {𝔯 : K → Run 𝕊 μ0 ε A} {q : ℕ} {a b : ℝ}
    (hr : 𝕊.r = 3) (hk : 1 ≤ 𝕊.k ∧ 𝕊.k ≤ 11) (b0 : 0 < b) (b1 : b ≤ 1) (ha : a = 4 * (q + 1) * (q + 4))
    (t : Tuned 𝔯 q (b / (256 * a)) (b / 768) (b / (2560 * 𝕊.k))) (hμ : μ0 / Fintype.card 𝕊.O ≤ b / (2560 * 𝕊.k * a))
    (hε : 16 * (16 * Real.log (2 * √(768 / b)) * √(a / b) + 2) ^ 2 * ∑ j, ε j ≤ 1)
    (h : Hard wK 𝔯 (b / 2 ^ 12) (b / 2 ^ 10) (b / 2 ^ 15) (b / 2 ^ 9) (√b / 8)) :
    mean wK (fun κ => (𝔯 κ).fail) ≤ 0.88 * b := by
  have kp : (1 : ℝ) ≤ 𝕊.k := Nat.one_le_cast.2 hk.1
  have ap : 0 < a := by rw [ha]; positivity
  have e : (4 * (q + 1) * (q + (𝕊.r + 1)) : ℝ) = a := by rw [ha, hr]; norm_num
  refine (extraction_general k0 k1 (by omega) (by positivity) (by positivity) (by linarith) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith) t (by rw [e, div_div]; exact hμ) (le_of_eq_of_le ?_ hε)
    (by positivity) h).trans ?_
  · rw [← inv_div 768 b, Real.sqrt_inv, div_inv_eq_mul, show b / (256 * a) = (16 ^ 2 * (a / b))⁻¹ by field_simp; norm_num,
      Real.sqrt_inv, div_inv_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  · rw [e, hr, show a * (b / (256 * a)) + (3 : ℕ) * (b / 768) = b / 128 by field_simp; norm_num]
    exact four_bound hk.2 b0

/-- The reductions for digests, responses and views are quantum processes. -/
theorem reductions_fair {𝔯 : Run 𝕊 μ0 ε A} (h : 𝔯.Sane) :
    Fair 𝔯.gameResp ∧ (∀ t, Fair (𝔯.gameFork t)) ∧ Fair 𝔯.gameFirst ∧ (∀ j t, Fair (𝔯.gameLate j t)) ∧
      (∀ l, (𝔯.viewerAt 1 (1 - 𝔯.back† ∘ₗ 𝔯.back) l).Ok) ∧ ∀ l, (𝔯.viewerAt 0 (𝔯.back† ∘ₗ 𝔯.staleAny ∘ₗ 𝔯.back) l).Ok :=
  ⟨(early_fair h).1, (early_fair h).2.1, (early_fair h).2.2, late_fair h, (viewer_ok h).1, (viewer_ok h).2.1⟩

/-- The extractor is a process that starts from the accepted proof a: its outcomes W have total weight at most that of
a. So the failure probability lies between 0 and the probability of acceptance. -/
theorem extractor_pinned (𝔯 : Run 𝕊 μ0 ε A) : (∀ a x, ∑ W, ‖𝔯.extract a W x‖ ^ 2 ≤ ‖𝔯.holds a x‖ ^ 2) ∧
    ∑ a, ‖𝔯.holds a (𝔯.start 1)‖ ^ 2 = ‖pj 𝔯.good 𝔯.𝒜.φ‖ ^ 2 ∧ 0 ≤ 𝔯.fail ∧ 𝔯.fail ≤ ‖pj 𝔯.good 𝔯.𝒜.φ‖ ^ 2 :=
  ⟨Late.ext_le 𝔯 viewOf, 𝔯.w0_eq.symm, sub_nonneg.2 ((sum_le_sum fun a _ => (sum_le_sum fun W _ => by
      split_ifs; exacts [le_rfl, sq_nonneg _]).trans (Late.ext_le 𝔯 viewOf a _)).trans_eq 𝔯.w0_eq.symm),
    sub_le_self _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)⟩

/-- If digests have one preimage and the commitment is injective, the computational hypotheses hold at no cost. -/
theorem binding_is_hard (wK : K → ℝ) (𝔯 : K → Run 𝕊 μ0 ε A)
    (hv : ∀ κ t d m m', (𝔯 κ).P.valid t d m → (𝔯 κ).P.valid t d m' → m = m') (hc : ∀ κ, Function.Injective (𝔯 κ).P.Com) :
    Hard wK 𝔯 0 0 0 0 0 := binding_core wK 𝔯 hv hc le_rfl le_rfl le_rfl le_rfl le_rfl

section field
variable {F Z C : Type} [Field F] [Fintype F] [AddCommGroup Z] [Module F Z] [Fintype Z] [AddCommGroup C] [Module F C] [Fintype C]
  (Com : Z →ₗ[F] C) (L : Bool → Z →ₗ[F] F)

/-- The hypotheses hold together. Over a field with at least 2¹³³ elements and for any injective commitment, the
extractor fails with probability at most 2⁻²⁰ on every quantum prover with at most 2⁴⁰ queries, and the honest prover,
with one query, is always accepted. A message has at most one witness, which the message determines, so the instance
tests soundness. -/
theorem toy_extracts (hF : 2 ^ 133 ≤ Fintype.card F) (inj : Function.Injective Com) :
    (∀ (𝔯 : Run (fieldSets F Z C) _ _ A) (q : ℕ), q ≤ 2 ^ 40 → 𝔯.P = fieldProto Com L →
      Tuned (fun _ : Unit => 𝔯) q (1 / 2 ^ 20 / (256 * (4 * (q + 1) * (q + 4)))) (1 / 2 ^ 20 / 768) (1 / 2 ^ 20 / (2560 * (8 : ℕ))) →
      𝔯.fail ≤ 1 / 2 ^ 20) ∧
    ∀ w, (∀ b i, L b (w i) = 0) → ∀ τ0 β0 τ1 β1,
      (fieldRun Com L w τ0 β0 τ1 β1).𝒜.q = 1 ∧ (fieldRun Com L w τ0 β0 τ1 β1).w0 = 1 := by
  refine ⟨fun 𝔯 q hq hP t => ?_, fun w h _ _ _ _ => ⟨rfl, field_w0 _ _ w h ..⟩⟩
  have a : (q : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hq
  have b : (2 : ℝ) ^ 133 ≤ Fintype.card F := by exact_mod_cast hF
  have c : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have := extraction_four (wK := fun _ : Unit => 1) (fun _ => zero_le_one) (by simp) rfl ⟨by norm_num, by norm_num⟩
    (b := 1 / 2 ^ 20) (by norm_num) (by norm_num) rfl t ?_ ?_ (field_hard Com L inj (fun _ => hP) _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity))
  · simp only [mean, univ_unique, sum_singleton, one_mul] at this; linarith
  · simp only [Fintype.card_unit, Nat.cast_one, div_one, div_div]
    refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ b)
    push_cast; nlinarith
  · have s : √(768 / (1 / 2 ^ 20)) ≤ 2 ^ 15 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have s' : 1 ≤ √(768 / (1 / 2 ^ 20)) := Real.one_le_sqrt.2 (by norm_num)
    have l : Real.log (2 * √(768 / (1 / 2 ^ 20))) ≤ 12 :=
      (Real.log_le_log (y := 2 ^ 16) (by positivity) (by linarith)).trans (by
        rw [Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9])
    have l0 : 0 ≤ Real.log (2 * √(768 / (1 / 2 ^ 20))) := Real.log_nonneg (by linarith)
    have u : √(4 * ((q : ℝ) + 1) * (q + 4) / (1 / 2 ^ 20)) ≤ 2 ^ 52 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by rw [div_le_iff₀ (by norm_num)]; nlinarith⟩
    calc _ ≤ 16 * (16 * 12 * 2 ^ 52 + 2) ^ 2 * ∑ _ : Fin 3, (1 / 2 ^ 133 : ℝ) := by gcongr
      _ ≤ 1 := by norm_num

/-- The number of queries matters in that protocol. If u is not a commitment, a classical prover with n ≤ |F| queries is
accepted on a message that has no witness, with probability at least n/(|F| + n). -/
theorem toy_grinding {u : C} (hu : u ∉ LinearMap.range Com) {n : ℕ} (hn : n ≤ Fintype.card F) (τ0 β0 τ1 β1 : ℝ) :
    let 𝔯 := grindRun Com L u n τ0 β0 τ1 β1
    𝔯.P = fieldProto Com L ∧ 𝔯.𝒜.q = n ∧ (∀ a W, ¬ 𝔯.P.Wit () ((𝔯.out a).2.1 0) W) ∧ 𝔯.fail = 𝔯.w0 ∧
      (n : ℝ) / (Fintype.card F + n) ≤ 𝔯.w0 := by
  refine ⟨rfl, rfl, fun _ _ h => hu ⟨_, (h (0 : Fin 8)).1⟩, grind_fail Com L hu .., ?_⟩
  refine le_trans ?_ (grind_w0 Com L (fun z : u = 0 => hu (by rw [z]; exact zero_mem _)) hn ..)
  have c : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  generalize (Fintype.card F : ℝ) = N at c
  have x1 : 1 / N ≤ 1 := (div_le_one (by linarith)).2 c
  have x0 : 0 < 1 / N := by positivity
  have : (1 - 1 / N) ^ n * (1 + n * (1 / N)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) (pow_nonneg (by linarith) n)).trans (by
      rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith))
  rw [← le_div_iff₀ (by positivity)] at this
  have e : (n : ℝ) / (N + n) = 1 - 1 / (1 + n * (1 / N)) := by field_simp; ring
  linarith

/-- Over the field with 2¹³³ elements the commitment z ↦ (z, 0) is injective, and with 2¹¹⁴ queries the bound 2⁻²⁰
of toy_extracts is false. -/
theorem toy_limit (hF : Fintype.card F = 2 ^ 133) (L : Bool → Z →ₗ[F] F) {n : ℕ} (hn : n = 2 ^ 114) (τ0 β0 τ1 β1 : ℝ) :
    let 𝔯 := grindRun (LinearMap.inl F Z F) L (0, 1) n τ0 β0 τ1 β1
    Function.Injective (LinearMap.inl F Z F) ∧ 𝔯.P = fieldProto (LinearMap.inl F Z F) L ∧ 𝔯.𝒜.q = n ∧ 1 / 2 ^ 20 < 𝔯.fail := by
  obtain ⟨-, -, -, a, b⟩ := toy_grinding (LinearMap.inl F Z F) L (u := (0, 1)) (n := n)
    (fun ⟨_, e⟩ => zero_ne_one (congrArg Prod.snd e)) (by rw [hF, hn]; norm_num) τ0 β0 τ1 β1
  refine ⟨LinearMap.inl_injective, rfl, rfl, lt_of_lt_of_le ?_ (b.trans_eq a.symm)⟩
  rw [hF, hn]; norm_num
end field
theorem toy_field : ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 2 ^ 133 :=
  letI := Fintype.ofFinite (GaloisField 2 133)
  ⟨GaloisField 2 133, inferInstance, inferInstance, by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 133 (by norm_num)]⟩

/-- Neither statistical condition can be dropped. With one class of seeds (μ = 1), or with no witness and every
challenge bad (ε_j = 1), the computational hypotheses hold at no cost and the extractor always fails. -/
theorem statistical_needed {F : Type} [Field F] [Fintype F] (w : F) (one lie : Bool) (h : one = true ∨ lie = true)
    (τ0 β0 τ1 β1 : ℝ) : Hard (fun _ : Unit => 1) (fun _ => toyRun w one lie τ0 β0 τ1 β1) 0 0 0 0 0 ∧
      (toyRun w one lie τ0 β0 τ1 β1).fail = 1 :=
  ⟨toy_hard w one lie (fun _ => rfl) _ le_rfl le_rfl le_rfl le_rfl le_rfl, by
    rcases h with rfl | rfl; exacts [toy_one .., toy_lie ..]⟩
end LatticeFold
