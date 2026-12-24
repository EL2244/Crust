import LowerBounds.Reject.Talk.Calls.Witness.Bridge
import LowerBounds.Reject.Talk.Calls.Witness.Block
/-! # The premises with calls can be met, and one call among all parties escapes the bound

At ML-DSA-65's numbers, with equal pieces, key parts at the hard pair `(1.41, 6.3)` and any distribution of challenges on
countable data:

* `witness_pair`: at 17 parties, two run the joint cut in one call and the others cut alone. A set of 16 parties has no
  edge inside, each run joins one pair, and the protocol passes at least once in 1,080,000 attempts, where the lower
  bound is 31,500.
* `control_joint`: one call among all parties runs the joint cut. It meets every premise but the one on edges, and it
  passes at least once in 5, 11 and 22 attempts at 9, 13 and 17 parties, where plain protocols need 66, 1,500 and
  60,000. -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory Real Finset Common
open LowerBounds.Reject.Gauss (State equal65 joint65)
open scoped ENNReal

variable {T m : ℕ} {D : Type} [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D]

omit [Countable D] [MeasurableSingletonClass D] in
theorem grouped_mldsa65 {M : Gauss.Model T 11 256 D} (h : Gauss.Mldsa65 M) (grp : Fin m → Finset (Fin T))
    (keep : Fin m → D → (Fin T → State 11 256) → ℝ) : Mldsa65 (grouped M grp keep).toSetting :=
  ⟨h.2.1, h.2.2.1, fun d _ => h.2.2.2.1 d, h.2.2.2.2⟩

omit [Countable D] [MeasurableSingletonClass D] in
theorem grouped_party {R n : ℕ} (M : Gauss.Model T R n D) (grp : Fin (m + 1) → Finset (Fin T))
    (keep : Fin (m + 1) → D → (Fin T → State R n) → ℝ) {i : Fin T} (hi : i ∈ grp 0) : (grouped M grp keep).Party 0 i :=
  ⟨M.data.support_nonempty.some, fun _ => (0, ()), 0, 0, [], grp 0, none, List.suffix_refl _,
    by simp [grouped, see, yes], .inl hi⟩

/-- One call reads all parties and gives the bit of the model's test in public. -/
def oneCall {R n : ℕ} (M : Gauss.Model T R n D) : Calls T R n 1 D Unit Bool (Fin 1) ℝ :=
  grouped M (fun _ => univ) fun _ => M.acc

theorem oneCall_ok {M : Gauss.Model T 11 256 D} {N : ℝ≥0∞}
    (h : Gauss.Mldsa65 M ∧ M.KeyFreeChecked (1 / 2 ^ 64) ∧ N ≤ M.passHonest) :
    (oneCall M).Ok ∧ Mldsa65 (oneCall M).toSetting ∧ (oneCall M).KeyFree (1 / 2 ^ 64) ∧ (∀ i, (oneCall M).Party 0 i) ∧
      N ≤ (oneCall M).pass := by
  have hF : Factors M (fun _ : Fin 1 => univ) fun _ => M.acc :=
    ⟨fun _ d => ⟨(h.1.1 d).1, (h.1.1 d).2, fun x y e => congrArg _ (funext fun i => e i (mem_univ i))⟩,
      fun d x => by simp⟩
  exact ⟨grouped_ok hF, grouped_mldsa65 h.1 _ _, grouped_keyFree hF h.2.1, fun i => grouped_party M _ _ (mem_univ i),
    h.2.2.trans (grouped_pass hF).ge⟩

/-- On equal pieces, one call among all parties passes at least once in 5, 11 and 22 attempts. -/
theorem control_joint (D : Type) [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] (data : PMF D)
    (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    (∃ P : Calls 9 11 256 1 D Unit Bool (Fin 1) ℝ, P.data = data.toMeasure ∧
      (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧ (∀ j r, P.share j r = 1 / 9) ∧ P.Ok ∧
      Mldsa65 P.toSetting ∧ P.KeyFree (1 / 2 ^ 64) ∧ (∀ i, P.Party 0 i) ∧ 1 / ((5 : ℕ) : ℝ≥0∞) ≤ P.pass) ∧
    (∃ P : Calls 13 11 256 1 D Unit Bool (Fin 1) ℝ, P.data = data.toMeasure ∧
      (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧ (∀ j r, P.share j r = 1 / 13) ∧ P.Ok ∧
      Mldsa65 P.toSetting ∧ P.KeyFree (1 / 2 ^ 64) ∧ (∀ i, P.Party 0 i) ∧ 1 / ((11 : ℕ) : ℝ≥0∞) ≤ P.pass) ∧
    (∃ P : Calls 17 11 256 1 D Unit Bool (Fin 1) ℝ, P.data = data.toMeasure ∧
      (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧ (∀ j r, P.share j r = 1 / 17) ∧ P.Ok ∧
      Mldsa65 P.toSetting ∧ P.KeyFree (1 / 2 ^ 64) ∧ (∀ i, P.Party 0 i) ∧ 1 / ((22 : ℕ) : ℝ≥0∞) ≤ P.pass) :=
  have h := Gauss.control_checked data c hc
  ⟨⟨_, rfl, fun _ _ => rfl, fun _ _ => by simp [oneCall, grouped, joint65, equal65], oneCall_ok h.1⟩,
    ⟨_, rfl, fun _ _ => rfl, fun _ _ => by simp [oneCall, grouped, joint65, equal65], oneCall_ok h.2.1⟩,
    ⟨_, rfl, fun _ _ => rfl, fun _ _ => by simp [oneCall, grouped, joint65, equal65], oneCall_ok h.2.2⟩⟩

/-- Call 0 reads parties 0 and 1, and each other call reads one of the other parties. -/
def pairGroup (a : Fin 16) : Finset (Fin 17) := if a = 0 then {0, 1} else {a.succ}

/-- Call 0 runs the joint cut on two ratios at level 0.3276, and the other calls cut one ratio at level 0.4267. -/
def pairKeep (data : PMF D) (c : D → Fin 256 → ℤ) (a : Fin 16) (d : D) (x : Fin 17 → State 11 256) : ℝ :=
  min 1 ((if a = 0 then 0.3276 else 0.4267) *
    ∏ i ∈ pairGroup a, (equal65 17 data c 6.3 1.41 fun _ _ => 0).ratio i d (x i))

/-- The test that passes if all sixteen calls do. -/
def pair65 (data : PMF D) (c : D → Fin 256 → ℤ) : Gauss.Model 17 11 256 D :=
  equal65 17 data c 6.3 1.41 fun d x => ∏ a, pairKeep data c a d x

omit [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] in
theorem pair_factors (data : PMF D) (c : D → Fin 256 → ℤ) : Factors (pair65 data c) pairGroup (pairKeep data c) := by
  refine ⟨fun a d => ⟨measurable_const.min (Measurable.const_mul (Finset.measurable_prod _ fun i _ =>
    (Gauss.Model.measurable_ratio _ i d).comp (measurable_pi_apply i)) _), fun x => ⟨le_min zero_le_one (mul_nonneg ?_
      (prod_nonneg fun i _ => Gauss.Model.ratio_nonneg _ i d _)), min_le_left _ _⟩, fun x y e => ?_⟩, fun _ _ => rfl⟩
  · split_ifs <;> norm_num
  · unfold pairKeep
    rw [prod_congr rfl fun i hi => by rw [e i hi]]

omit [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] in
theorem pair_ok (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    (pair65 data c).KeyFreeChecked (1 / 2 ^ 64) ∧ 1 / ((1080000 : ℕ) : ℝ≥0∞) ≤ (pair65 data c).passHonest := by
  have e : ({0, 1}ᶜ : Finset (Fin 17)) = univ.map ((Fin.succEmb 15).trans (Fin.succEmb 16)) := by decide
  have c2 : #({0, 1} : Finset (Fin 17)) = 2 := by decide
  have c15 : #({0, 1}ᶜ : Finset (Fin 17)) = 15 := by decide
  obtain ⟨h1, h2⟩ := blockCut (M := pair65 data c) (Gauss.piecesOk_equal (by norm_num)) {0, 1} (g₀ := 0.3276)
    (g := 0.4267) (ε := 1 / 2 ^ 64) (s₀ := 53) (s := 63) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (pair_factors data c).testOk
    (fun d x => by
      rw [(pair_factors data c).2, Fin.prod_univ_succ, e, prod_map]
      simp only [pairKeep, pairGroup, if_true, if_neg (Fin.succ_ne_zero _), prod_singleton]
      rfl)
    (Gauss.moment_equal (by norm_num) hc 53 (y₁ := 0.6984) (y₂ := 0.613) (X₁ := 2.555) (X₂ := 3.591) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (Gauss.moment_equal (by norm_num) hc 63 (y₁ := 0.5751) (y₂ := 0.4549) (X₁ := 4.243) (X₂ := 7.828) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (Gauss.error_le (by norm_num) (by positivity) (by rw [c2]; norm_num))
    (Gauss.error_le (by norm_num) (by positivity) (by norm_num))
  refine ⟨h1, le_trans ?_ h2⟩
  rw [c2, c15, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  exact Gauss.one_div_le_ofReal (by norm_num) (by norm_num)

/-- At 17 parties a protocol with a call of two parties meets the premises and passes at least once in 1,080,000
attempts. -/
theorem witness_pair (D : Type) [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] (data : PMF D)
    (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (P : Calls 17 11 256 1 D Unit Bool (Fin 16) ℝ) (I : Finset (Fin 17)), P.data = data.toMeasure ∧
      (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧ P.Ok ∧ Mldsa65 P.toSetting ∧
      P.KeyFree (1 / 2 ^ 64) ∧ (∀ j r, P.share j r ≤ 1 / 17) ∧ P.Party 0 0 ∧ P.Party 0 1 ∧ P.NoEdge I ∧ #I = 16 ∧
      P.FewPairs 1 ∧ 1 / ((1080000 : ℕ) : ℝ≥0∞) ≤ P.pass := by
  have hF := pair_factors data c
  have h := pair_ok data c hc
  have one : ∀ (a : Fin 16) (i j : Fin 17), i ∈ pairGroup a → j ∈ pairGroup a → i < j → (i, j) = (0, 1) := by
    decide +kernel
  refine ⟨grouped (pair65 data c) pairGroup (pairKeep data c), {0}ᶜ, rfl, fun _ _ => rfl, grouped_ok hF,
    grouped_mldsa65 (Gauss.mldsa65_equal (by norm_num) hc hF.testOk) _ _, grouped_keyFree hF h.1,
    fun _ _ => by simp [grouped, pair65, equal65], grouped_party _ _ _ (by decide), grouped_party _ _ _ (by decide),
    fun a i hi j hj ⟨_, _, _, _, h1⟩ ⟨_, _, _, _, h2⟩ => ?_, by decide,
    fun d x γ l k _ => ⟨{(0, 1)}, le_rfl, fun a i j hij h1 h2 =>
      mem_singleton.2 (one a i j (grouped_takes h1) (grouped_takes h2) hij)⟩, h.2.trans (grouped_pass hF).ge⟩
  rcases lt_trichotomy i j with e | e | e
  · exact absurd (congrArg Prod.fst (one a i j (grouped_takes h1) (grouped_takes h2) e)) (by simpa using hi)
  · exact e
  · exact absurd (congrArg Prod.fst (one a j i (grouped_takes h2) (grouped_takes h1) e)) (by simpa using hj)

end LowerBounds.Reject.Talk
