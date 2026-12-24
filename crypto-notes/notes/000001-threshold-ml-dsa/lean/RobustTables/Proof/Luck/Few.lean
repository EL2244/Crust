import RobustTables.Proof.Passes.Foul.BudgetGiven

/-! # Few attempts that are not clean: the count -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open MoulinCores (bits)
open scoped ENNReal
namespace Whole
variable {p : Profile} {X : Firm p}

theorem bits_nat (n : ℕ) : bits n = (2 ^ n)⁻¹ := by rw [bits, Real.rpow_neg (by norm_num), Real.rpow_natCast]
theorem bits_pos (x : ℝ) : 0 < bits x := Real.rpow_pos_of_pos (by norm_num) _
theorem ofReal_bits (n : ℕ) : ENNReal.ofReal (bits n) = (2 ^ n)⁻¹ := by
  rw [bits_nat, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
theorem eps_pos {ε : ℝ} (h : X.Ok ε) : 0 < ε := (bits_pos _).trans_le h.salts
theorem luck_pos {ε : ℝ} (h : X.Ok ε) : 0 < X.luck ε := by
  have := eps_pos h; have := bits_pos 64; unfold Firm.luck; positivity

variable {C C' : Finset p.Party} {Z : X.Cheats} {Q : ℕ} {ε ρ : ℝ} {β : ℕ} {H : Bytes → Out} {ν : Shares → PMF Pair} {key : Key} {g : X.Fixed}
  {next : Books p → Turn p} {n h' m : ℕ} {c : ℝ≥0∞}
/-- At the start the potential holds the price of all cheaters and the whole chances of late calls and of bytes that were called. -/
theorem worth_start (hF : X.Fine C C' ε) {σ : St Z} (hσ : Kept C Q key {} σ) : worth C C' Q key g h' m c {} σ ≤
    Q * (.ofReal (m * ε) + .ofReal ((h' + 1) ^ 2 * bits 511)) + c * p.f := by
  have nl : ¬ Late C σ.1.roots σ.2.2 := by
    rintro ⟨b, j, -, h⟩
    rw [hσ.unlocked b (by simp [begun])] at h
    simp at h
  have a₁ : lateCost C h' σ.1.roots σ.2.2 ≤ .ofReal ((h' + 1) ^ 2 * bits 511) := by
    unfold lateCost
    split
    · exact zero_le
    · have e : bits 511 = bits (511 : ℕ) := by norm_num
      rw [ind_neg nl, zero_add, ENNReal.ofReal_mul (by positivity), e, ofReal_bits, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one, div_eq_mul_inv, mul_right_comm, sq]
      refine mul_le_mul' (mul_le_mul' le_rfl (tsub_le_self.trans le_self_add)) (ENNReal.inv_le_inv.2 ?_)
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have a₂ : staleCost m (begun ({} : Books p)) σ.2.2 ≤ .ofReal (m * ε) := by
    have e : bits 256 = bits (256 : ℕ) := by norm_num
    rw [staleCost, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv, ← ofReal_bits, ← e]
    exact mul_le_mul' tsub_le_self (ENNReal.ofReal_le_ofReal hF.ok.salts)
  have a₃ : (#(C ∩ Books.active ({} : Books p)) : ℝ≥0∞) ≤ p.f := by
    exact_mod_cast (card_le_card inter_subset_left).trans ((card_le_card hF.sub).trans hF.card.le)
  unfold worth
  split
  · exact zero_le
  · refine (min_le_right _ _).trans (add_le_add ?_ ?_)
    · rw [mul_add, add_comm]; exact add_le_add (mul_le_mul' le_rfl a₂) (mul_le_mul' le_rfl a₁)
    · split
      · simpa [foul, Books.given] using mul_le_mul' (le_refl c) a₃
      · exact zero_le
/-- At the end the potential bounds the count. -/
theorem le_worth {B : Books p} {σ : St Z} (hσ : Kept C Q key B σ) :
    (if Over C h' m σ.2.2 then 0 else ind (Good C X B) * foul C C' key g B.given σ) ≤ worth C C' Q key g h' m c B σ := by
  unfold worth
  split
  · exact le_rfl
  rename_i ho
  have q : (foul C C' key g B.given σ : ℝ≥0∞) ≤ Q := by exact_mod_cast List.countP_le_length.trans (hσ.count.1.trans hσ.count.2)
  by_cases hg : Good C X B
  · rw [ind_pos hg, one_mul]
    refine le_min q ?_
    by_cases hl : Late C σ.1.roots σ.2.2
    · refine q.trans (le_add_right (le_add_right (le_mul_of_one_le_right' ?_)))
      rw [lateCost, if_neg fun h => ho (.inl h), ind_pos hl]; exact le_self_add
    · rw [if_pos ⟨hg, hl⟩]; exact le_add_left le_self_add
  · rw [ind_neg hg, zero_mul]; exact zero_le
/-- One step keeps the facts and does not raise the mean of the potential. -/
theorem turn_le (hk : BatchKeeps) (hb : BatchStep) (hl : ListStep) (hF : X.Fine C C' ε) (h1 : X.luck ε < 1) (hρ : 0 ≤ ρ)
    (hc : c = .ofReal ((ρ + β * X.luck ε) / (1 - X.luck ε)))
    (hn : ∀ B b a, next B = .batch b a → let n := (X.attempts b).length; n ≤ β ∧ (n = 0 ∨ 1 ≤ a) ∧ (n - a : ℝ) ≤ ρ * a) (B : Books p) (σ : St Z)
    (hσ : Kept C Q key B σ) : let net := onOrder C C' Q key Z (ahead H ν g)
    (∀ r ∈ (lawWith net (turn key.pub Q next B) σ).support, Kept C Q key r.1 r.2) ∧
      mean (lawWith net (turn key.pub Q next B) σ) (fun r => worth C C' Q key g h' m c r.1 r.2) ≤ worth C C' Q key g h' m c B σ := by
  intro net
  have still : (∀ r ∈ (lawWith net (pure B) σ).support, Kept C Q key r.1 r.2) ∧
      mean (lawWith net (pure B) σ) (fun r => worth C C' Q key g h' m c r.1 r.2) ≤ worth C C' Q key g h' m c B σ :=
    ⟨fun r hr => by rw [show r = (B, σ) from mem_lawWith_pure.1 hr]; exact hσ, (mean_lawWith_pure ..).le⟩
  unfold turn
  split
  · rename_i ha
    cases e : next B with
    | batch b size =>
      rw [e] at ha
      obtain ⟨n₁, n₂, n₃⟩ := hn B b size e
      refine ⟨fun r hr => ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
        exact (hk p X C C' Q ε key Z g H ν hF B b size σ hσ ha x hx).1
      · exact (mean_lawWith_map ..).le.trans (hb p X C C' Q ε key Z g H ν hF B b size σ h' m β ρ c hσ ha h1 hρ hc n₁ n₂ n₃)
    | list l plan =>
      have := hl p X C C' Q ε key Z g H ν hF B key.pub l plan σ h' m c hσ
      refine ⟨fun r hr => ?_, (mean_lawWith_map ..).le.trans this.2⟩
      obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
      exact this.1 x hx
    | rest => exact still
  · exact still
/-- A bound for the runs with no key and for those after the key. -/
theorem coordinator_le (hs : Start) (hF : X.Fine C C' ε) {φ : Books p × St Z → ℝ≥0∞} {b : ℝ≥0∞} (h₀ : ∀ σ, φ ({}, σ) ≤ b)
    (h : ∀ σ, Kept C Q key {} σ → mean (lawWith (onOrder C C' Q key Z (ahead H ν g)) (session key.pub Q next n {}) σ) φ ≤ b) :
    mean (lawWith (onOrder C C' Q key Z (ahead H ν g)) (coordinator X Q next n) (first Z)) φ ≤ b := by
  refine (mean_lawWith_call_seq ..).le.trans (mean_le _ fun r hr => ?_)
  have := hs p X C C' Q ε key Z g H ν hF r hr
  obtain ⟨_ | k, σ⟩ := r
  · exact (mean_lawWith_pure ..).le.trans (h₀ σ)
  · obtain ⟨rfl, hσ⟩ := this k rfl
    exact h σ hσ
end Whole
open Whole

theorem few_of (hs : Start) (hk : BatchKeeps) (hb : BatchStep) (hl : ListStep) (hw : Within) : Few := by
  intro p X C C' Z Q ε ρ β H ν key next n h h' m hF hc h1 hρ hn
  have run (g : X.Fixed) := session_le (Ψ := worth C C' Q key g h' (h' + m) _)
    (turn_le (Z := Z) (Q := Q) (H := H) (ν := ν) (key := key) (g := g) hk hb hl hF h1 hρ rfl hn) n {}
  refine ⟨fun r hr => not_not.1 ((mean_ind_eq_zero _ fun r => ¬ r.1.1.given.length ≤ Q).1 (le_antisymm ?_ zero_le) r hr), ?_⟩
  · refine ends_le (φ := fun _ r => ind (¬ r.1.given.length ≤ Q)) (fun _ _ _ _ _ => le_rfl) fun g => coordinator_le hs hF (fun σ => ?_) fun σ hσ => ?_
    · exact (ind_neg (by simp [Books.given])).le
    · exact mean_le _ fun r hr => (ind_neg (not_not.2 (((run g σ hσ).1 r hr).count.1.trans ((run g σ hσ).1 r hr).count.2))).le
  · refine ends_le (φ := fun g r => if Over C h' (h' + m) r.2.2.2 then 0 else ind (Good C X r.1) * foul C C' key g r.1.given r.2) (fun g r hr y hy => ?_)
      fun g => coordinator_le hs hF (fun σ => ?_) fun σ hσ => ?_
    · rw [if_neg (hw p X C C' Q key g H ν _ _ h h' m hc r hr)]
      refine mul_le_mul' le_rfl (le_of_eq (congrArg Nat.cast (List.countP_congr fun z hz => ?_)))
      rw [decide_eq_true_iff, decide_eq_true_iff]
      exact iff_of_eq (congrArg (fun t => ¬ Clean C r.1.1.2 z.attempt t) (hy z hz))
    · split
      · exact zero_le
      · simp [foul, Books.given]
    · refine (mean_mono _ fun r hr => le_worth ((run g σ hσ).1 r hr)).trans ((run g σ hσ).2.trans ((worth_start hF hσ).trans (le_of_eq ?_)))
      have e := eps_pos hF.ok; have l := luck_pos hF.ok; have b := bits_pos 511
      have d : 0 ≤ (ρ + β * X.luck ε) / (1 - X.luck ε) := div_nonneg (by positivity) (by linarith)
      rw [mul_div_assoc, ENNReal.ofReal_add (p := p.f * _) (by positivity) (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg p.f),
        ENNReal.ofReal_mul (Nat.cast_nonneg Q), ENNReal.ofReal_add (p := (h' + m) * ε) (by positivity) (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, Nat.cast_add, add_comm, mul_comm _ (p.f : ℝ≥0∞)]

/-- The count over all ends, where each end has at most `L` given attempts. -/
def FoulUnder : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q L : ℕ) (ε ρ : ℝ) (β : ℕ) (H : Bytes → Out) (ν : Shares → PMF Pair)
  (key : Key) (next : Books p → Turn p) (n h h' m : ℕ), X.Fine C C' ε → (together C Z Q next n).Calls h h' m → X.luck ε < 1 → 0 ≤ ρ → X.Audits next β ρ →
  (∀ r ∈ (ends C Z C' Q H ν key next n).support, r.1.1.given.length ≤ L) →
  mean (ends C Z C' Q H ν key next n) (fun r => (r.1.1.given.countP fun y => decide (¬ Clean C r.1.2 y.attempt (r.2.2 y.attempt)) : ℕ)) ≤
    .ofReal (p.f * (ρ + β * X.luck ε) / (1 - X.luck ε) + L * X.slip ε h' m + (Q - L : ℕ) * levy ε h' m)
theorem foulUnder_of (hf : Few) (hc : Sound.Copy) (hu : Sound.Union) (h₀ : Sound.RareTag) (h₁ : Sound.RareKey) (h₂ : Sound.RareRow) (h₃ : Sound.RareLane)
    (h₄ : Sound.RareLeaf) : FoulUnder := by
  intro p X C C' Z Q L ε ρ β H ν key next n h h' m hF hk h1 hρ hn hq
  obtain ⟨-, hm⟩ := hf p X C C' Z Q ε ρ β H ν key next n h h' m hF hk h1 hρ hn
  have hk' := (hc p X C Z Q next n).2 h h' m hk
  have e := eps_pos hF.ok; have l := luck_pos hF.ok; have b := bits_pos 511; have b' := bits_pos 127
  have d : 0 ≤ p.f * (ρ + β * X.luck ε) / (1 - X.luck ε) := div_nonneg (by positivity) (by linarith)
  have u : mean (ends C Z C' Q H ν key next n) (fun r => ind (¬ Firm.Sound C next H key r.1.1 r.1.2 r.2.1 r.2.2)) ≤
      .ofReal ((h' + 17 * m) * bits 127 + (6 * h' + 34 * m) * ε + (h' + m) * ε + (2 * (h' + m) * ε + p.f * h' / Fintype.card X.F) + (h' + 1) ^ 2 * bits 511) := by
    rw [mean_ind, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (hu p X C C' Z Q ε H ν key next n hF).trans ?_
    rw [Fin.sum_univ_five]
    exact add_le_add (add_le_add (add_le_add (add_le_add (h₀ p X C C' Z Q ε H ν key next n h h' m hF hk') (h₁ p X C C' Z Q ε H ν key next n h h' m hF hk'))
      (h₂ p X C C' Z Q ε H ν key next n h h' m hF hk')) (h₃ p X C C' Z Q ε H ν key next n h h' m hF hk')) (h₄ p X C C' Z Q ε H ν key next n h h' m hF hk')
  refine (mean_mono _ (g' := fun r => ind (Good C X r.1.1) * (r.1.1.given.countP fun y => decide (¬ Clean C r.1.2 y.attempt (r.2.2 y.attempt)) : ℕ) +
    L * ind (¬ Firm.Sound C next H key r.1.1 r.1.2 r.2.1 r.2.2)) fun r hr => ?_).trans ?_
  · by_cases hs : Firm.Sound C next H key r.1.1 r.1.2 r.2.1 r.2.2
    · rw [ind_pos (show Good C X r.1.1 from hs.batches.1), one_mul]; exact le_self_add
    · rw [ind_pos hs, mul_one]
      exact le_add_left (by exact_mod_cast List.countP_le_length.trans (hq r hr))
  · rw [mean_add, mean_mul]
    refine (add_le_add hm (mul_le_mul' le_rfl u)).trans ?_
    have t : bits 510 = 2 * bits 511 := by
      rw [show (510 : ℝ) = (510 : ℕ) by norm_num, show (511 : ℝ) = (511 : ℕ) by norm_num, bits_nat, bits_nat, pow_succ _ 510]; field_simp
    rw [← ENNReal.ofReal_natCast L, ← ENNReal.ofReal_mul (Nat.cast_nonneg L), ← ENNReal.ofReal_add (by positivity) (by positivity), Firm.slip, t]
    refine ENNReal.ofReal_le_ofReal ?_
    have q : (Q : ℝ) ≤ L + (Q - L : ℕ) := by exact_mod_cast le_add_tsub
    have s := mul_le_mul_of_nonneg_right q (show 0 ≤ levy ε h' m by unfold levy; positivity)
    unfold levy at s ⊢
    linarith
/-- In `n` steps the books give at most `β n` attempts, and never more than the cap. -/
theorem fewFoul_of (under : FoulUnder) : FewFoul := by
  intro p X C C' Z Q ε ρ β H ν key next n h h' m hF hk h1 hρ hn
  rw [show Q - β * n = Q - min Q (β * n) by omega]
  refine under p X C C' Z Q _ ε ρ β H ν key next n h h' m hF hk h1 hρ hn fun r hr =>
    not_not.1 ((mean_ind_eq_zero _ fun r => ¬ r.1.1.given.length ≤ min Q (β * n)).1 (le_antisymm ?_ zero_le) r hr)
  exact ends_le (φ := fun _ r => ind (¬ r.1.given.length ≤ min Q (β * n))) (fun _ _ _ _ _ => le_rfl) fun g => mean_le _ fun r hr =>
    (ind_neg (not_not.2 (Passes.Giving.leaves_law (Passes.givenFew p X Q β next n fun B b a e => (hn B b a e).1) _ r hr))).le

end RobustTables.Luck
