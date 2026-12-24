import MoulinCores.Witness.LooseRules
import MoulinCores.Main

/-! # The callers of the controls fail under the true rules -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal

theorem gives_true {α : Type} (D : Caller (tiny 0) α) (a : α) {key : Key} (hk : GoodKey key) {ε : ℝ} (h0 : 0 ≤ ε)
    (blind : Gives (blindBy (fun s => s.Allows ⟨3, 0⟩) key.pub) ({}, 0) D a ≤ .ofReal (ε ^ 2)) :
    Gives (ruled ⟨3, 0⟩ key) ({}, {}) D a ≤ .ofReal (4 * ε) := by
  have b := Main.shows (tiny 0) ⟨3, 0⟩ key 2 (tiny_ok 0) (by norm_num) le_rfl (by norm_num) hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 ((· = a) <$> D)
  simp only [Run.odds, ← mean_ind, lawWith_map, mean_map] at b
  have e2 := ENNReal.toReal_le_of_le_ofReal (sq_nonneg ε) blind
  change (Gives (ruled ⟨3, 0⟩ key) ({}, {}) D a).toReal ≤ _ + _ * (Gives (blindBy (fun s => s.Allows ⟨3, 0⟩) key.pub) ({}, 0) D a).toReal ^ _ at b
  have y0 := ENNReal.toReal_nonneg (a := Gives (blindBy (fun s => s.Allows ⟨3, 0⟩) key.pub) ({}, 0) D a)
  generalize (Gives (blindBy (fun s => s.Allows ⟨3, 0⟩) key.pub) ({}, 0) D a).toReal = y at b e2 y0
  have h1 : y ^ (1 - 1 / 2 : ℝ) ≤ ε := by
    refine (Real.rpow_le_rpow y0 e2 (by norm_num)).trans_eq ?_
    rw [show (1 - 1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast h0 (by norm_num)]
  have h6 : smoothFactor ^ 6 ≤ 2 := Join.smoothFactor_pow_le_two (by norm_num)
  have h7 := mul_le_mul h6 h1 (Real.rpow_nonneg y0 _) (by norm_num)
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one, zero_add] at b
  refine (ENNReal.le_ofReal_iff_toReal_le (mean_ne_top _ fun _ => ind_le_one _) (by positivity)).2 (b.trans (h7.trans (by linarith)))

theorem blind_refused {α : Type} {rule : Seen (tiny 0) → Ask (tiny 0) → Prop} {k : Public} {x : Ask (tiny 0)} {f : x.Reply → Caller (tiny 0) α}
    {s : Seen (tiny 0) × (Name → High)} (h : ¬ rule s.1 x) :
    lawWith (blindBy rule k) (put x >>= f) s = lawWith (blindBy rule k) (f x.refuse) s := run_sure (by rw [blindBy, if_neg h]; rfl)

theorem readTwice_ruled (k : Public) (a : Vec 6 Fq) :
    Gives (blindBy (fun s => s.Allows ⟨3, 0⟩) k) ({}, 0) readTwice a ≤ ((q : ℝ≥0∞) ^ 1536)⁻¹ := by
  refine prepare_blind (fun s x _ _ h => h) fun s arc hs => ?_
  rw [run_put, mean_bind, blindBy, if_pos (show s.Allows ⟨3, 0⟩ (.low (1, 0) univ one) from ⟨hs.first, fit_one, fun _ _ => by simp [hs.reader]⟩)]
  simp only [Seen.reply, mean_bind', mean_pure', Common.mean_map', onSlots_univ]
  have no (ψ) : ¬ (s.note (.low (1, 0) univ one) ψ).Allows ⟨3, 0⟩ (.low (2, 0) univ (-one)) := fun h => by
    have e : (s.note (.low (1, 0) univ one) ψ).plan (2, 0) = plan := hs.plan₂
    have := h.2.2 0 (mem_univ _)
    rw [e] at this
    simp [Seen.note, hs.plan₁, plan] at this
  refine (mean_mono _ (g' := fun x => ind (x = fun i => -32 * a i)) fun ψ _ => ?_).trans ?_
  · rw [blind_refused (no ψ), mean_lawWith_pure]
    refine ind_mono fun h => funext fun i => ?_
    have := congrFun h i
    simp only [Ask.refuse, Pi.zero_apply] at this
    linear_combination (-32) * this - ψ i * inv32
  · rw [mean_ind_eq, unif_apply]
    exact (congrArg _ card_residues).le

theorem maskAgain_ruled {c : Chal} (hc : Fit c) (k : Public) (a : Fp) :
    Gives (blindBy (fun s => s.Allows ⟨3, 0⟩) k) ({}, 0) (maskAgain c) a ≤ (prime : ℝ≥0∞)⁻¹ := by
  refine prepare_blind (fun s x _ _ h => h) fun s arc hs => ?_
  rw [maskThrice, run_put, mean_bind, blindBy, if_pos (show s.Allows ⟨3, 0⟩ (.mask (1, 0) { msg := [], chal := c, kit := (0, 0) }) from
    ⟨hs.first, hc, hs.pool, by simp [hs.kits], by simp [hs.masks]⟩)]
  simp only [Seen.reply, mean_bind', mean_pure']
  refine (mean_mono _ (g' := fun x => ind (x = a)) fun D _ => ?_).trans ?_
  · rw [blind_refused fun h => h.2.2.2.1 (by simp [Seen.note]), blind_refused fun h => h.2.2.2.1 (by simp [Seen.note]), mean_lawWith_pure]
    exact ind_mono fun h => by simpa [Ask.refuse] using h
  · rw [mean_ind_eq, unif_apply]; simp

/-- Under the true rules and a good key, the callers of `reader_needed` and `kit_needed` put out each value with a small chance beside the true
vault, so also the value of the key that the looser rules give them for sure. -/
theorem true_rules_hold {key : Key} (hk : GoodKey key) :
    (∀ a, Gives (ruled ⟨3, 0⟩ key) ({}, {}) readTwice a ≤ .ofReal (1 / 2 ^ 16000)) ∧
    ∀ c, Fit c → ∀ a, Gives (ruled ⟨3, 0⟩ key) ({}, {}) (maskAgain c) a ≤ .ofReal (1 / 2 ^ 22) := by
  refine ⟨fun a => (gives_true _ a hk (ε := 1 / 2 ^ 16002) (by positivity) ((readTwice_ruled _ a).trans ?_)).trans_eq ?_,
    fun c hc a => (gives_true _ a hk (ε := 1 / 2 ^ 24) (by positivity) ((maskAgain_ruled hc _ a).trans ?_)).trans_eq ?_⟩
  · rw [div_pow, one_pow, ← pow_mul, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]
    refine ENNReal.inv_le_inv.2 (le_trans (pow_le_pow_right₀ one_le_two (show 16002 * 2 ≤ 22 * 1536 by norm_num)) ?_)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  · rw [show 16002 = 16000 + 2 from rfl, pow_add]; congr 1; field_simp; norm_num
  · rw [div_pow, one_pow, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    exact ENNReal.inv_le_inv.2 (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  · congr 1; norm_num

end MoulinCores.Witness
