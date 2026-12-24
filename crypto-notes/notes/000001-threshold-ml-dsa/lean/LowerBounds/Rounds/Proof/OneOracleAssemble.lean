import LowerBounds.Rounds.Proof.OneOracleCoupleB
import LowerBounds.Rounds.Proof.OneOracleCalls
import LowerBounds.Rounds.Proof.OneOracleFamBirthday
import LowerBounds.Rounds.Proof.OneOracleLevel
import LowerBounds.Rounds.Proof.OneOracleI1
import LowerBounds.Rounds.Proof.OneOracleCoupleStream
/-! # One round on FIPS 204 with one oracle, assembled

The host from the omitted-query step, the coalition's lists of the family, the birthday bound over the family, the
coupling of the family's forger with the real one, and the arithmetic. The bound on the bad events of the coupling is a
theorem of `Proof/OneOracleCoupleStream` (`birthday_bad_le`). -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges

theorem ind_mul_pr {α : Type} (i : Fintype α) (c : Prop) (E : α → Prop) :
    ind c * @pr α i E = @pr α i fun x => c ∧ E x := by
  by_cases h : c
  · rw [ind_pos h, one_mul]; simp [h]
  · rw [ind_neg h, zero_mul]; simp [h, pr]

set_option exponentiation.threshold 600 in
theorem loss_le_units {m m' Q q : ℝ} (hm0 : 0 ≤ m) (hm'0 : 0 ≤ m') (hQ0 : 0 ≤ Q) (hq1 : 1 ≤ q) (hm : m ≤ 2 ^ 200 + 1)
    (hm' : m' ≤ 2 ^ 200 + 1) (hQ : Q ≤ 2 ^ 90) :
    (2 * (m + m') ^ 2 + (m + m') * Q + m * (m + m') * (q + Q) + m' * Q) / 2 ^ 512 + (Q + m * q + m') / 2 ^ 220 ≤
      (2 * Q + m * q + m') / 2 ^ 218 := by
  set u := 2 * Q + m * q + m' with hu
  have hmq : m ≤ m * q := le_mul_of_one_le_right hm0 hq1
  have hn : m + m' ≤ 2 ^ 202 := by linarith [show (2 : ℝ) ^ 200 + 1 + (2 ^ 200 + 1) ≤ 2 ^ 202 by norm_num]
  have hnu : m + m' ≤ u := by linarith
  have hu0 : 0 ≤ u := by nlinarith
  have a : 2 * (m + m') ^ 2 ≤ 2 ^ 203 * u := by nlinarith
  have c : (m + m') * Q ≤ 2 ^ 90 * u := by nlinarith
  have d : m * (m + m') * (q + Q) ≤ 2 ^ 203 * 2 ^ 90 * u := by
    have e1 : m * (q + Q) ≤ u * (1 + 2 ^ 90) := by nlinarith
    have e2 : m * (m + m') * (q + Q) = (m + m') * (m * (q + Q)) := by ring
    rw [e2]
    calc (m + m') * (m * (q + Q)) ≤ 2 ^ 202 * (u * (1 + 2 ^ 90)) := by
          exact mul_le_mul hn e1 (by positivity) (by positivity)
      _ ≤ 2 ^ 203 * 2 ^ 90 * u := by nlinarith
  have e : m' * Q ≤ 2 ^ 90 * u := by nlinarith
  have f : Q + m * q + m' ≤ u := by linarith
  have g1 : (2 * (m + m') ^ 2 + (m + m') * Q + m * (m + m') * (q + Q) + m' * Q) / 2 ^ 512 ≤
      (2 ^ 203 + 2 ^ 90 + 2 ^ 203 * 2 ^ 90 + 2 ^ 90) * u / 2 ^ 512 := by
    apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
  have g2 : (Q + m * q + m') / 2 ^ 220 ≤ u / 2 ^ 220 := div_le_div_of_nonneg_right f (by positivity)
  have g3 : ((2 : ℝ) ^ 203 + 2 ^ 90 + 2 ^ 203 * 2 ^ 90 + 2 ^ 90) * u / 2 ^ 512 + u / 2 ^ 220 ≤ u / 2 ^ 218 := by
    have : ((2 : ℝ) ^ 203 + 2 ^ 90 + 2 ^ 203 * 2 ^ 90 + 2 ^ 90) / 2 ^ 512 + 1 / 2 ^ 220 ≤ 1 / 2 ^ 218 := by norm_num
    have h' := mul_le_mul_of_nonneg_right this hu0
    calc _ = (((2 : ℝ) ^ 203 + 2 ^ 90 + 2 ^ 203 * 2 ^ 90 + 2 ^ 90) / 2 ^ 512 + 1 / 2 ^ 220) * u := by ring
      _ ≤ 1 / 2 ^ 218 * u := h'
      _ = u / 2 ^ 218 := by ring
  linarith


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
set_option exponentiation.threshold 600 in
/-- The birthday forger of one coalition, given the chance `p` that its hosts hash the point in the family. -/
theorem Signer.falls_of_family {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype Cl]
    [Nonempty Cl] (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl)
    {D f Q q K : ℕ} {F : Finset (Fin n)} {p : ℝ} (hℓ : 1952 ≤ ℓ) (h221 : 221 ≤ b.ball) (hbn : b.ball ≤ nb)
    (hF : F ∈ S.sets f) (htri' : ∀ j g, S.outside F j → g ∈ F → D < S.net.triangle j g)
    (hB : S.Listed X₀ T D f Q q K) (hK : 0 < K) (hKq : K ≤ q) (hQ : Q ≤ 2 ^ 90) (hp0 : 0 < p)
    (hp : p ≤ avg fun r : Fam ℓ nb =>
      pr fun x : Str 64 × Ω × (Str 64 → W1 → Str 48) => S.famHashesE X₀ b c₀ T D F r x.1 x.2.1 x.2.2)
    (hΓ : √(K * q * Fintype.card Cl * ballSize 49) / p ≤ 2 ^ 200) : S.Falls X₀ b c₀ T D F Q q K p := by
  unfold Signer.Falls
  intro P B m m' units calls
  have hnb : 64 ≤ nb := by omega
  have hends : p ≤ avg fun r : Fam ℓ nb => Whole.ends (S.famΛ b c₀ hℓ hnb hB r F hF) T :=
    hp.trans (avg_mono fun r => S.fam_listing X₀ b c₀ T D f hℓ hnb hB r F hF htri')
  refine ⟨fun Ms π s O => S.search_calls X₀ b c₀ T hℓ hB F hF Ms π s O, ?_⟩
  -- numbers
  have hB225 : (2 : ℝ) ^ 225 ≤ B := by exact_mod_cast (show 2 ^ 225 ≤ ballSize 49 by rw [ball49]; decide +kernel)
  have hB0 : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB225
  have hp1 : p ≤ 1 := hends.trans (avg_le fun r => Whole.ends_le_one _ _)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hK.trans_le hKq)
  obtain ⟨hm0, hrate, hmle, hm'le⟩ := gamma_sizes hB225 hK hKq Fintype.card_pos hp0 hp1 hΓ
  have hQ90 : (Q : ℝ) ≤ 2 ^ 90 := by exact_mod_cast hQ
  -- the fit tables
  have hfit := fit_oracle (show 48 ≤ ℓ by omega) X₀ b c₀ h221 hbn (nb := nb)
  have hδ : avg (fun r : Fam ℓ nb => ind (¬FitTable X₀ b c₀ (streamsOf r.1))) ≤ 1 / 2 ^ 119 := by
    have e : avg (fun r : Fam ℓ nb => ind (¬FitTable X₀ b c₀ (streamsOf r.1))) =
        avg fun Bk : Input ℓ → Answer nb => ind (¬FitTable X₀ b c₀ (streamsOf Bk)) := by
      rw [avg_prod]; simp only [avg_const]
    have h2 := pr_not fun Bk : Input ℓ → Answer nb => FitTable X₀ b c₀ (streamsOf Bk)
    rw [e, ← pr_eq]
    linarith
  -- the birthday bound over the family
  have hfb := family_birthday_at (fun r : Fam ℓ nb => Signer.famA b c₀ hB r F) (fun r => S.famΛ b c₀ hℓ hnb hB r F hF) T
    (fun r => FitTable X₀ b c₀ (streamsOf r.1)) m m' B hB0 hK hm0 hrate fun r hr v => by
      change (ballFmt (withStream X₀ (streamsOf r.1)) b c₀ v.1.1).Balanced _ _
      convert hr.1 v.1.1 using 2 <;> norm_num
  rw [show (Fintype.card (Str 64) : ℝ) = 2 ^ 512 by rw [card_str64]; norm_num] at hfb
  -- the coupling
  have hcouple : avg (fun r : Fam ℓ nb => ind (FitTable X₀ b c₀ (streamsOf r.1)) *
      Whole.success (S.famΛ b c₀ hℓ hnb hB r F hF) T m m') ≤
      S.success X₀ b c₀ T D F m m' + ((2 * ((m : ℝ) + m') ^ 2 + (m + m') * Q + m * (m + m') * (q + Q) + m' * Q) / 2 ^ 512 +
        (Q + m * q + m') / 2 ^ 220) := by
    refine le_trans ?_ (add_le_add (S.fam_le_success X₀ b c₀ T D hℓ hnb F m m') (S.birthday_bad_le X₀ b c₀ T D hℓ hnb hB F hF m m'))
    rw [← avg_add]
    refine avg_mono fun r => ?_
    unfold Whole.success
    rw [ind_mul_pr _]
    refine le_trans (pr_mono_inst _ _ fun x hx => ?_) (pr_or_le _ _)
    obtain ⟨hfit, hw⟩ := hx
    by_cases hc : Injective (r.2 ∘ x.1) ∧ S.setupClear r x.2.2.1 x.2.2.2 (r.2 ∘ x.1) ∧
        S.runsClear T D F r x.2.2.1 x.2.2.2 x.1 ∧ S.targetsClear X₀ b T F r x.2.2.1 x.2.2.2 x.1 x.2.1
    · left
      exact ⟨hc.1, hc.2.1, S.real_of_fam X₀ b c₀ T hℓ hnb hB r F hF x.1 x.2.1 x.2.2.1 x.2.2.2 hc.1 hc.2.1 hc.2.2.1
        hc.2.2.2 hw⟩
    · exact Or.inr ⟨hfit, hc⟩
  -- the arithmetic
  have hL : (2 * ((m : ℝ) + m') ^ 2 + (m + m') * Q + m * (m + m') * (q + Q) + m' * Q) / 2 ^ 512 +
      (Q + m * q + m') / 2 ^ 220 ≤ (2 * Q + m * q + m') / 2 ^ 218 :=
    loss_le_units (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq1 hmle hm'le hQ90
  have hs : birthdayBound K q P B (2 ^ 512) Q m m' (avg fun r : Fam ℓ nb => Whole.ends (S.famΛ b c₀ hℓ hnb hB r F hF) T) -
      avg (fun r : Fam ℓ nb => ind (¬FitTable X₀ b c₀ (streamsOf r.1))) -
      ((2 * ((m : ℝ) + m') ^ 2 + (m + m') * Q + m * (m + m') * (q + Q) + m' * Q) / 2 ^ 512 + (Q + m * q + m') / 2 ^ 220) ≤
      S.success X₀ b c₀ T D F m m' := by
    have := hfb.trans hcouple
    linarith
  obtain ⟨hunits, hcost⟩ := one_arith_of (K := K) (q := q) (P := P) (Q := Q) (B := B) hB225 hK hKq Fintype.card_pos
    hQ90 hp0 hends (avg_le fun r => Whole.ends_le_one _ _) hΓ hδ hL hs
  obtain ⟨l1, l2⟩ := one_levels (K := K) (q := q) (P := P) (calls := calls) hp0 hunits hcost
  refine ⟨hcost, l1, l2 ?_⟩
  have hKq' : (K : ℝ) ≤ q := by exact_mod_cast hKq
  have : (m : ℝ) * (q + K + 1) ≤ 3 * (m * q) := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  simp only [calls]
  push_cast
  nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]

theorem some_signer65_proof : SomeSigner65 := by
  intro n ℓ nb Ω St Msg Cl _ _ _ _ _ S X₀ b c₀ T D f Q q K' L K σ p hℓ h221 hbn hf hfn htri hB hL hK hKL hQq hσ11 hσ hΓ
  have hnb : 64 ≤ nb := by omega
  by_cases hg : ∃ t ≤ q, (Q + q + 4 : ℝ) < 2 ^ 192 * S.guess X₀ b D t
  · exact Or.inl hg
  right
  have hlev : ∀ t ≤ q, S.guess X₀ b D t * 2 ^ 192 ≤ Q + q + 4 := by
    intro t ht
    by_contra h
    exact hg ⟨t, ht, by have := not_le.1 h; linarith⟩
  obtain ⟨F, hF, hp⟩ := S.one_oracle_host X₀ b c₀ T D f hℓ hnb hB hf hfn σ hσ hlev hQq
  have hFc : ∀ g ∈ F, g ≠ S.coord := fun g hg' => (mem_erase.1 ((mem_powersetCard.1 hF).1 hg')).1
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (f : ℝ) + 1 < n := by exact_mod_cast hfn
    have : (0 : ℝ) < f := by exact_mod_cast hf
    linarith
  exact ⟨F, hF, S.falls_of_family X₀ b c₀ T hℓ h221 hbn hF
    (fun j g hj hg' => htri j g hj.1 (hFc g hg') fun e => hj.2 (e ▸ hg')) hL hK hKL (by omega)
    (div_pos (mul_pos (by exact_mod_cast hf) (by linarith)) hn1) hp hΓ⟩

theorem one_oracle65_proof : OneOracle65 := by
  intro n ℓ nb Ω St Msg Cl _ _ _ _ _ S X₀ b c₀ T D f Q q K σ P B m m' p Γ units calls hℓ h221 hbn hf hfn htri hB hK
    hKq hQq hσ11 hσ hΓ
  exact some_signer65_proof n ℓ nb Ω St Msg Cl S X₀ b c₀ T D f Q q K q K σ hℓ h221 hbn hf hfn htri hB hB.listed hK hKq
    hQq hσ11 hσ hΓ

end LowerBounds.Rounds
