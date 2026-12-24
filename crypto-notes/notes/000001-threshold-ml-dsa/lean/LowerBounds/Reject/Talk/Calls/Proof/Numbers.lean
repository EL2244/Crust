import LowerBounds.Reject.Talk.Calls.Statement
import LowerBounds.Reject.Talk.Proof.Numbers
/-! # The counts with calls at 17 parties -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory Real Finset
open LowerBounds.Reject.Gauss
open scoped ENNReal

variable {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ]

theorem gain_mid : gain (1 / 2 ^ 64) 7.96 ≤ 0.007941 := by
  refine (gain_le (E := 2.7182818286 ^ 31 * 1.97547) (S := 34103800) (by norm_num) ?_ (by norm_num) (by norm_num)).trans
    (by norm_num)
  have h1 := exp_nat_le 31
  have h2 : exp (0.6808 : ℝ) ≤ 1.97547 := by
    have := Real.exp_bound' (x := 0.6808) (by norm_num) (by norm_num) (n := 8) (by norm_num)
    refine this.trans ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  rw [show (7.96 : ℝ) ^ 2 / 2 = (31 : ℕ) + 0.6808 by norm_num, exp_add]
  gcongr

/-- A value of `κ` that the bound allows at the cut `K`. -/
theorem kappa_at {K a s κ : ℝ} (hK : 0 < K) (ha : 0 ≤ a) (hs : s ^ 2 ≤ 0.96465 * a) (hκ : κ ≤ level K * s * 0.020277) :
    κ ≤ level K * √(discount (256 : ℕ) 49 weight65 * a) * 0.020277 := by
  have hL := level_pos hK
  have hs' : s ≤ √(discount (256 : ℕ) 49 weight65 * a) := le_sqrt_of_sq_le (hs.trans (by gcongr; exact discount65))
  exact hκ.trans (by gcongr)

/-- The bound with `a` factors, the errors of `b` parties and `N` sets, as a count of attempts. -/
theorem count_at {a : ℕ} {x X b κ N M : ℝ} (hx : x ≤ X) (hb0 : 0 ≤ b) (hκ0 : 0 ≤ κ) (hN : 0 < N) (hM : 0 < M)
    (hX : X < 1) (hb : b * X < 1) (hc : N * M ≤ ((∑ i ∈ range 10, κ ^ i / i.factorial) * (1 - X)) ^ a * (1 - b * X)) :
    N * ((exp (-κ) / (1 - x)) ^ a / (1 - b * x)) ≤ 1 / M := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 ≤ 1 - b * X := by linarith
  have h3 : 0 ≤ 1 - X := by linarith
  rw [exp_neg, ← one_div, div_div, div_pow, one_pow, div_div, show 1 / M = N * (1 / (N * M)) by field_simp]
  refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (hc.trans ?_)) hN.le
  gcongr
  exact Real.sum_le_exp_of_nonneg hκ0 10

/-- The parties left when the pairs `{2a, 2a + 1}` with `a ∈ A` are taken out. -/
def without (A : Finset (Fin 8)) : Finset (Fin 17) := {i | ∀ a ∈ A, i.val / 2 ≠ a.val}

theorem card_without : ∀ A : Finset (Fin 8), #(without A) + 2 * #A = 17 := by decide +kernel

namespace Calls
variable {P : Calls 17 11 256 1 D Ω Msg C Γ}

theorem NoEdge.mono {I I' : Finset (Fin 17)} (h : P.NoEdge I) (h' : I' ⊆ I) : P.NoEdge I' :=
  fun c i hi j hj => h c i (h' hi) j (h' hj)

/-- If the calls of a run join at most `m` pairs, then `m` of eight fixed pairs meet them all. -/
theorem FewPairs.leaves {m : ℕ} (hm : m ≤ 8) (h : P.FewPairs m) :
    P.Leaves fun _ a => without ((powersetCard m (univ : Finset (Fin 8))).equivFin.symm a) := by
  intro d x γ l k hp
  obtain ⟨E, hE, hc⟩ := h d x γ l k hp
  let f : Fin 17 × Fin 17 → Fin 8 := fun e => ⟨min (e.1.val / 2) 7, by omega⟩
  obtain ⟨A, hA, hcard⟩ := exists_superset_card_eq (s := E.image f) (card_image_le.trans hE) (by simpa using hm)
  refine ⟨(powersetCard m univ).equivFin ⟨A, mem_powersetCard.2 ⟨subset_univ _, hcard⟩⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  have key : ∀ c i j, i ∈ without A → i < j → P.Takes d l c i → P.Takes d l c j → False := fun c i j hi hij h1 h2 => by
    have h3 := (mem_filter.1 hi).2 _ (hA (mem_image_of_mem f (hc c i j hij h1 h2)))
    have h4 := j.isLt
    have h5 : i.val < j.val := hij
    simp only [f] at h3; omega
  intro c i hi j hj h1 h2
  rcases lt_trichotomy i j with h | h | h
  exacts [(key c i j hi h h1 h2).elim, h, (key c j i hj h h2 h1).elim]

theorem premises65 (hP : P.Ok) (h : Mldsa65 P.toSetting) (hk : P.KeyFree (1 / 2 ^ 64)) {K X κ : ℝ} (hK : 0 < K)
    (hx : gain (1 / 2 ^ 64) K ≤ X) (hX : X < 1) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2) :
    P.Premises 49 (1 / 2 ^ 64) 0.020277 K κ weight65 :=
  ⟨hP, h.1, by norm_num, h.challengesOk, weights65, h.wide, by norm_num, hk, hK, hx.trans_lt hX, hκ0, hκ2⟩

theorem share_le_one (h : P.gauss.PiecesOk) (I : Finset (Fin 17)) (r : Fin 11) : ∑ j ∈ I, P.share j r ≤ 1 :=
  (sum_le_univ_sum_of_nonneg fun j => (h.2.1 j r).le).trans (h.2.2 r)

theorem share_le_equal (h : ∀ j r, P.share j r ≤ 1 / 17) (I : Finset (Fin 17)) (r : Fin 11) :
    ∑ j ∈ I, P.share j r ≤ #I / 17 := by
  refine (sum_le_card_nsmul I _ _ fun j _ => h j r).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]; ring

variable [Countable Msg] [Countable C]

theorem fixed_le (H : FixedGraphSize) (hP : P.Ok) (h : Mldsa65 P.toSetting) (hk : P.KeyFree (1 / 2 ^ 64)) {a M : ℕ}
    {β s κ : ℝ} (hβ : ∀ I : Finset (Fin 17), #I = a → ∀ r, ∑ j ∈ I, P.share j r ≤ β) {I : Finset (Fin 17)}
    (hI : P.NoEdge I) (ha : a ≤ #I) (h0 : 0 ≤ a / β) (hs : s ^ 2 ≤ 0.96465 * (a / β)) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2)
    (hκ : κ ≤ level 8 * s * 0.020277) (hM : 0 < M) (hT : a * (0.009338 : ℝ) < 1)
    (hc : 1 * M ≤ ((∑ i ∈ range 10, κ ^ i / i.factorial) * (1 - 0.009338)) ^ a * (1 - a * 0.009338)) :
    P.pass ≤ 1 / (M : ℝ≥0∞) := by
  obtain ⟨I', hI', rfl⟩ := exists_subset_card_eq ha
  have hT' : #I' * gain (1 / 2 ^ 64) 8 ≤ #I' * 0.009338 := mul_le_mul_of_nonneg_left gain_eight (Nat.cast_nonneg _)
  refine (H 17 11 256 D Ω Msg C Γ P 49 (1 / 2 ^ 64) 0.020277 8 κ β weight65 I'
    (premises65 hP h hk (by norm_num) gain_eight (by norm_num) hκ0 hκ2) (hI.mono hI') (hT'.trans_lt hT) (hβ I' rfl)
    (kappa_at (by norm_num) h0 hs hκ)).trans ?_
  rw [← ofReal_one_div hM, ← one_mul (_ / (1 - _ * _) : ℝ)]
  exact ENNReal.ofReal_le_ofReal
    (count_at gain_eight (Nat.cast_nonneg _) hκ0 one_pos (by exact_mod_cast hM) (by norm_num) hT hc)

theorem chosen_le (H : ChosenCalls) (hP : P.Ok) (h : Mldsa65 P.toSetting) (hk : P.KeyFree (1 / 2 ^ 64)) {m a M : ℕ}
    {K X β s κ : ℝ} (hK : 0 < K) (hx : gain (1 / 2 ^ 64) K ≤ X)
    (hβ : ∀ I : Finset (Fin 17), #I = a → ∀ r, ∑ j ∈ I, P.share j r ≤ β) (hI : P.FewPairs m) (hm : m ≤ 8)
    (ha : a + 2 * m = 17) (h0 : 0 ≤ a / β) (hs : s ^ 2 ≤ 0.96465 * (a / β)) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2)
    (hκ : κ ≤ level K * s * 0.020277) (hM : 0 < M) (hX : X < 1) (hT : (17 : ℕ) * X < 1)
    (hc : (Nat.choose 8 m : ℝ) * M ≤ ((∑ i ∈ range 10, κ ^ i / i.factorial) * (1 - X)) ^ a * (1 - (17 : ℕ) * X)) :
    P.pass ≤ 1 / (M : ℝ≥0∞) := by
  have hT' : (17 : ℕ) * gain (1 / 2 ^ 64) K ≤ (17 : ℕ) * X := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  have hcard : ∀ A : powersetCard m (univ : Finset (Fin 8)), #(without A) = a := fun A => by
    have h1 := card_without A
    rw [(mem_powersetCard.1 A.2).2] at h1; omega
  refine (H 17 11 256 1 _ a D Ω Msg C Γ P 49 (1 / 2 ^ 64) 0.020277 K κ β weight65 _
    (premises65 hP h hk hK hx hX hκ0 hκ2) (hI.leaves hm) (hT'.trans_lt hT) (fun _ _ => hcard _)
    (fun _ _ => hβ _ (hcard _)) (kappa_at hK h0 hs hκ)).trans ?_
  rw [← ofReal_one_div hM, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_one, mul_one]
  exact ENNReal.ofReal_le_ofReal (count_at hx (Nat.cast_nonneg _) hκ0 (by exact_mod_cast Nat.choose_pos hm)
    (by exact_mod_cast hM) hX hT hc)

end Calls

theorem attempts17_of (H : FixedGraphSize) (H' : ChosenCalls) : Attempts17 := by
  intro D Ω Msg C Γ _ _ _ _ _ P hP h hk
  have one : ∀ a, ∀ I : Finset (Fin 17), #I = a → ∀ r, ∑ j ∈ I, P.share j r ≤ 1 := fun _ I _ => Calls.share_le_one h.1 I
  refine ⟨fun he => ?_, fun I hI ha => ?_, fun hI => ?_, fun hI => ?_⟩
  · have eq : ∀ a : ℕ, ∀ I : Finset (Fin 17), #I = a → ∀ r, ∑ j ∈ I, P.share j r ≤ a / 17 := fun _ I e =>
      e ▸ Calls.share_le_equal he I
    refine ⟨fun I hI => ⟨fun ha => ?_, fun ha => ?_, fun ha => ?_⟩, fun hI => ?_, fun hI => ?_⟩
    · refine Calls.fixed_le H hP h hk (M := 31500) (s := 4.049574) (κ := 0.666858) (eq 16) hI ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        norm_num [level, sum_range_succ, Nat.factorial]
    · refine Calls.fixed_le H hP h hk (M := 340) (s := 4.049574) (κ := 0.666858) (eq 9) hI ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        norm_num [level, sum_range_succ, Nat.factorial]
    · refine Calls.fixed_le H hP h hk (M := 178) (s := 4.049574) (κ := 0.666858) (eq 8) hI ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        norm_num [level, sum_range_succ, Nat.factorial]
    · refine Calls.chosen_le H' hP h hk (M := 2000) (s := 4.049574) (κ := 0.666858) ?_ gain_eight (eq 15) hI
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [level, sum_range_succ, Nat.factorial, Nat.choose]
    · refine Calls.chosen_le H' hP h hk (M := 155) (s := 4.049574) (κ := 0.663621) ?_ gain_mid (eq 13) hI
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [level, sum_range_succ, Nat.factorial, Nat.choose]
  · refine Calls.fixed_le H hP h hk (M := 137) (s := 3.105881) (κ := 0.511457) (one 10) hI ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [level, sum_range_succ, Nat.factorial]
  · refine Calls.chosen_le H' hP h hk (M := 1100) (s := 3.803912) (κ := 0.623363) ?_ gain_mid (one 15) hI
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [level, sum_range_succ, Nat.factorial, Nat.choose]
  · refine Calls.chosen_le H' hP h hk (M := 52) (s := 3.541249) (κ := 0.58315) ?_ gain_eight (one 13) hI
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [level, sum_range_succ, Nat.factorial, Nat.choose]

end LowerBounds.Reject.Talk
