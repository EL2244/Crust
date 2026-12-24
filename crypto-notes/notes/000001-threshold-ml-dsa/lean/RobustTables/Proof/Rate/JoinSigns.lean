import RobustTables.Proof.Rate.JoinSignsMaster
import RobustTables.Proof.Rate.Ledger

/-! # Signatures but for the count of hints, from the steps -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm
open MoulinCores (bits)
open MoulinTables.Honest (bits_pos)
open scoped ENNReal
namespace JoinSigns
open Join
variable {p : Profile} {X : Firm p} {C : Finset p.Party} {Z : X.Cheats} {C' : Finset p.Party} {Q : ℕ} {ε ρ F : ℝ} {ν : Shares → PMF Pair} {key : Key}
  {next : Books p → Turn p} {n h h' m β n₁ b₀ : ℕ}

theorem rate_le (key : Key) : rate key ≤ 1 := ENNReal.ofReal_le_one.2 (by have : 0 ≤ lowMiss key := ENNReal.toReal_nonneg; linarith)
theorem rest_le (key : Key) : 1 - rate key ≤ .ofReal (1 - (0.56 - lowMiss key)) := by
  rw [rate, tsub_le_iff_right, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
theorem luck_nonneg (e : 0 ≤ ε) : 0 ≤ X.luck ε := by unfold luck bits; positivity
/-- The small terms of the two counts on attempts lie under the drift. -/
theorem extra_le (e : 0 ≤ ε) {x : ℝ} (hx : 0 ≤ x) (L R h h' m : ℕ) :
    ENNReal.ofReal (x + L * X.slip ε h' m + R * levy ε h' m) + min ((L + R : ℕ) : ℝ≥0∞) (.ofReal (h' * ε)) + .ofReal (L * X.drift ε h h' m) ≤
      .ofReal (x + 2 * (L * X.drift ε h h' m + R * levy ε h' m)) := by
  have s := slip_nonneg (X := X) e h' m; have d := drift_nonneg (X := X) e h h' m; have b := bits_pos 335
  have c : h' * ε ≤ levy ε h' m := by
    have : 0 ≤ (m : ℝ) * ε := by positivity
    have : 0 ≤ ((h' : ℝ) + 1) ^ 2 * bits 511 := mul_nonneg (by positivity) (bits_pos 511).le
    unfold levy; linarith
  have c0 : 0 ≤ levy ε h' m := le_trans (by positivity) c
  rcases Nat.eq_zero_or_pos (L + R) with q | q
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 q
    simp
  · refine (add_le_add_left (add_le_add_right (min_le_right _ _) _) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have q1 : (1 : ℝ) ≤ L + R := by exact_mod_cast q
    have a : X.slip ε h' m + h' * ε ≤ X.drift ε h h' m := by
      have : 0 ≤ (h' : ℝ) * ε := by positivity
      have : 0 ≤ (m : ℝ) * ε := by positivity
      have : 0 ≤ ((h : ℝ) + 2 ^ 16 * m + 1) * bits 335 := by positivity
      unfold drift; nlinarith
    have : 0 ≤ (h' : ℝ) * ε := by positivity
    linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg L : (0 : ℝ) ≤ L), mul_le_mul_of_nonneg_left c (Nat.cast_nonneg R : (0 : ℝ) ≤ R),
      mul_le_mul_of_nonneg_right q1 this]

/-- A count under `L = min Q (β n)`, at the rate of the key. -/
theorem rated (so : SignOk) (ve : Verifying) (fr : FewRough) (fine : X.Fine C C' ε) (calls : (together C Z Q next n).Calls h h' m) (us : Usable key)
    (sized : X.Sized next β n₁) (nar : X.Capped ν F) (hl : X.luck ε < 1) (hρ : 0 ≤ ρ) (au : X.Audited next ρ b₀) {L : ℕ} (hL : L = min Q (β * n)) (c : ℕ → Ending p → ℕ)
    (hc : ∀ B, Tidy L β n₁ B → B.count c ≤ L) (v : Books p → ℝ≥0∞)
    (hv : ∀ N H B K V, Tidy L β n₁ B → Ledger C L β B K → (∀ y ∈ B.lists, y.2.2.Sound C H key V y.1 y.2.1) → B.events ≤ p.f →
      ∀ t ∈ (signGauge p key N).values C L H K V, rate key * B.count c + (1 - rate key + 1) * L ≤ t + (nearPassed H key V B + v B))
    {μ : PMF (Books p × ℕ)} (eμ : μ = ranVerified C Z C' Q ν key next n) :
    rate key * meanCount (μ.map (·.1)) (·.count c) ≤ mean μ (·.2) + ENNReal.ofReal (wideLoss p * F ^ p.N) * meanCount (μ.map (·.1)) (·.tries) +
      .ofReal (p.f * (ρ + b₀ * X.luck ε) / (1 - X.luck ε) + 2 * (L * X.drift ε h h' m + (Q - β * n : ℕ) * levy ε h' m)) + mean (μ.map (·.1)) v := by
  have tidy (H) : ∀ r ∈ (ends C Z C' Q H ν key next n).support, Tidy L β n₁ r.1.1 := hL ▸ tidy_ends tidies fine sized H
  have sum : L + (Q - β * n) = Q := by omega
  have rest : Q - L = Q - β * n := by omega
  have e := eps_nonneg fine.ok
  have l0 := luck_nonneg (X := X) e
  have hx : 0 ≤ p.f * (ρ + b₀ * X.luck ε) / (1 - X.luck ε) := div_nonneg (by positivity) (by linarith)
  have bk : μ.map (·.1) = ran C Z C' Q ν key next n := eμ ▸ books_eq
  by_cases k : KeyTest key.2
  swap
  · have := ran_support C Z C' Q ν key next n (t := fun B => B.lists = []) fun H r hr =>
      (tidies p X C C' Z Q ε H ν key next n β n₁ fine.ok sized r hr).2.2.2.1 k
    rw [bk, meanCount, mean_congr _ (g' := fun _ => 0) fun B hB => by rw [count_nil (this B hB), Nat.cast_zero], mean_const, mul_zero]
    exact zero_le
  by_cases s : stale (2 * (h + 40688 * m)) ≤ 1
  swap
  · have d := drift_nonneg (X := X) e h h' m
    refine le_add_right (le_add_left (le_trans (le_trans ?_ (cap_le (X := X) e L h' s)) (ENNReal.ofReal_le_ofReal (by
      linarith [mul_nonneg (Nat.cast_nonneg L) d, mul_nonneg (Nat.cast_nonneg (Q - β * n)) (show 0 ≤ levy ε h' m by unfold levy bits; positivity)]))))
    rw [bk]
    exact (mul_le_of_le_one_left' (rate_le key)).trans (mean_le _ fun B hB => Nat.cast_le.2 (hc B (hL ▸ tidy_ran tidies fine sized B hB)))
  have fin : (1 - rate key + 1) * (L : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self, ENNReal.one_ne_top⟩) (ENNReal.natCast_ne_top _)
  have := master fine calls (L := L) (G := signGauge p key (2 * (h + 40688 * m))) (fun B => rate key * B.count c) v (c := (1 - rate key + 1) * L)
    (δ := stale (2 * (h + 40688 * m))) (a := .ofReal (wideLoss p * F ^ p.N))
    (κ := .ofReal (p.f * (ρ + b₀ * X.luck ε) / (1 - X.luck ε) + L * X.slip ε h' m + (Q - β * n : ℕ) * levy ε h' m) +
      min ((L + (Q - β * n) : ℕ) : ℝ≥0∞) (.ofReal (h' * ε)))
    (fun _ r => (foul C r.1.2 r.1.1 r.2.2 : ℝ≥0∞) + rough X key r.2.1.2.2 r.1.1 r.2.2) (fun H => ?_) (fun H r hr => ?_)
    (so p key _ fine.ok.profile us k s) fin (le_of_eq (by simp only [signGauge]; ring)) eμ
  · rw [mean_mul] at this
    simp only [meanCount, mean_map]
    refine (this.trans (add_le_add_right (small_le e L h h' m) _)).trans ?_
    rw [add_assoc]
    refine (add_le_add_right (extra_le e hx L _ h h' m) _).trans_eq ?_
    ring
  · rw [mean_add, sum, ← rest]
    refine (add_le_add (foulUnder p X C C' Z Q L ε ρ b₀ H ν key next n h h' m fine calls hl hρ au fun r hr => (tidy H r hr).cap)
      (fr p X C C' Z Q ε F H ν key next n h h' m fine calls nar)).trans_eq ?_
    ring
  · have t := tidy H r hr
    refine ⟨le_add_right ?_, fun sound u hu j hj => ?_⟩
    · calc _ ≤ rate key * L + (1 - rate key + 1) * L := by gcongr; exact hc _ t
        _ = _ := by rw [← add_mul, ← add_assoc, add_tsub_cancel_of_le (rate_le key), one_add_one_eq_two]
    · refine (hv _ H _ _ _ t (hL ▸ ledger_ends tidies ledgers fine sized H r hr) sound.lists sound.events u hu).trans (add_le_add_right ?_ _)
      have w : (nearPassed H key r.2.1.2.2 r.1.1 : ℝ≥0∞) ≤ j + foul C r.1.2 r.1.1 r.2.2 + rough X key r.2.1.2.2 r.1.1 r.2.2 := by
        exact_mod_cast ve p X C _ L β n₁ next H key _ _ _ _ us nar.1.2.2 t sound j hj
      exact (add_le_add_left w _).trans_eq (by ring)
end JoinSigns
open JoinSigns Join

theorem verifiedOften_of (so : SignOk) (be : BeneathSigns) (ve : Verifying) (fr : FewRough) : VerifiedOften := by
  intro p X C C' Z Q ε ρ F ν key next n h h' m β n₁ b₀ fine calls us sized nar hl hρ au μ books r rest
  have a := rated so ve fr fine calls us sized nar hl hρ au rfl Ending.tested (fun _ => tested_le) _ (fun N H B K V a b c d t ht =>
    (be p C _ β n₁ N H key B K V a b c d t ht).1) (μ := μ) rfl
  have b := rated so ve fr fine calls us sized nar hl hρ au rfl Ending.spent (fun _ => spent_le)
    (fun B => (1 - rate key) * B.attempts.length + p.f * max ((1 - rate key) * β) n₁ + B.count Ending.skipped) (fun N H B K V a b c d t ht =>
      (be p C _ β n₁ N H key B K V a b c d t ht).2.trans_eq (by ring)) (μ := μ) rfl
  simp only [mean_add, mean_mul, mean_const] at a b
  have lo := rest_le key
  have r0 : 0 ≤ 1 - r := by have : 0 ≤ lowMiss key := ENNReal.toReal_nonneg; simp only [r]; linarith
  refine ⟨a.trans (add_le_add_right (mul_le_mul_left lo _) _), b.trans ?_⟩
  rw [add_assoc rest, add_assoc rest]
  refine add_le_add_right (add_le_add_left (add_le_add (mul_le_mul_left lo _) ?_) _) _
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine mul_le_mul_right (max_le ?_ ?_) _
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    rw [ENNReal.ofReal_mul r0, ENNReal.ofReal_natCast]
    exact mul_le_mul_left lo _
  · exact (ENNReal.ofReal_natCast n₁).ge.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end RobustTables.Rate
