import Pingo.Game.Wire.Clashes
import Pingo.Game.Wire.Tapes
import Pingo.Game.Wire.Duped

/-! # Pingo: the five events are rare, given the counts of calls in the mirror -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin
open scoped ENNReal
variable {Γ : Family} {α β : Type}

theorem chance_draw {l : PMF β} {k : β → Common.Prog (Cal Γ) Cal.Ans α} {E : α → Rec Γ → Prop} {b : ℝ≥0∞}
    (h : ∀ x ∈ l.support, chance (k x) E ≤ b) : chance (.draw l k) E ≤ b := (mean_bind _ _ _).le.trans (mean_le _ h)
/-- The tapes at the end are those of the first draw, so the bound for fixed tapes applies. -/
theorem duped_mirror (C : Finset (Party Γ)) (A : Adversary (scheme Γ) (Forgery (types Γ))) {Q : ℕ} (row : Lasting.OnLine Γ.row)
    (hp : Law.Calls Cal.asks (mirror C A) Q) :
    chance (mirror C A) (fun r L => L.Duped C r.2.2.2.truth.tapes ∧ ¬ L.Clash) ≤ 2 * Q / (prime : ℝ≥0∞) := by
  refine chance_draw fun a ha => chance_draw fun d hd => chance_draw fun T hT => chance_draw fun E hE => ?_
  refine le_trans (mean_ind_mono _ fun r hr h => ?_)
    ((law_eq_chance _ _).ge.trans (dupedRare Γ C T _ _ Q row (hp a ha d hd T hT E hE)))
  have e : r.1.2.2.2.truth.tapes = T := by
    refine lawWith_leaves (P := fun r : _ × _ × _ × Mir Γ => r.2.2.2.truth.tapes = T) ?_ _ r hr
    refine leaves_seq (p := .ret E) fun _ => ?_
    refine Leaves.bind ((Still.serve (Still.move C _ _) _).keeps _) fun x hx => leaves_seq fun _ => ?_
    exact hx
  exact e ▸ h

theorem sum_le (Q n H P : ℕ) (hH : 2 * H ≤ Q) (hP : 2 ^ 254 ≤ P) {y : ℝ≥0∞}
    (hy : y ≤ Q * ((3 * Q + H : ℕ) / 2 ^ 512) + (n ^ 2 * (2 ^ 257)⁻¹ + (Q ^ 2 * (2 ^ 513)⁻¹ + (Q * (2 / P) + 2 * Q / P)))) :
    y.toReal ≤ n ^ 2 / 2 ^ 257 + 4 * Q ^ 2 / 2 ^ 512 + Q / 2 ^ 252 := by
  have h0 : (P : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine (ENNReal.toReal_mono (by finiteness) hy).trans ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat]
  have hH' : 2 * (H : ℝ) ≤ Q := by exact_mod_cast hH
  have hP' : (2 : ℝ) ^ 254 ≤ P := by exact_mod_cast hP
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have a : (Q : ℝ) * (2 / P) + 2 * Q / P ≤ Q / 2 ^ 252 :=
    calc _ = 4 * (Q : ℝ) / P := by ring
      _ ≤ 4 * Q / 2 ^ 254 := by gcongr
      _ = _ := by ring
  have b : (Q : ℝ) * ((3 * Q + H : ℕ) / 2 ^ 512) + Q ^ 2 * (2 ^ 513)⁻¹ ≤ 4 * Q ^ 2 / 2 ^ 512 := by
    rw [pow_succ 2 512]
    have : (0 : ℝ) < 2 ^ 512 := by positivity
    generalize (2 : ℝ) ^ 512 = t at this ⊢
    push_cast
    calc _ = (Q * (3 * Q + H) + Q ^ 2 / 2) / t := by field_simp
      _ ≤ _ := by gcongr; nlinarith [mul_le_mul_of_nonneg_left hH' hQ]
  rw [← div_eq_mul_inv]
  generalize (n : ℝ) ^ 2 / 2 ^ 257 = x
  exact (by ring : _ = x + (_ + _) + (_ + _)).le.trans (add_le_add (add_le_add le_rfl b) a)

theorem rare (counts : MirrorCounts) : Rare := by
  intro Γ C A N row holds
  obtain ⟨h₁, h₂, h₃⟩ := counts Γ C A N row holds
  refine sum_le N.calls N.n (17 * (N.w + N.m)) prime (by unfold Budget.calls; omega) (by norm_num)
    ((law_eq_chance _ _).le.trans ?_)
  refine le_trans (mean_ind_mono _ (E' := fun r => r.2.1.Clash ∨ r.2.1.Twice ∨ r.2.1.Alike ∨ r.2.1.Flat ∨
    r.2.1.Duped C r.1.2.2.2.truth.tapes ∧ ¬ r.2.1.Clash) fun r _ h => ?_) ?_
  · by_cases hc : r.2.1.Clash
    · exact .inl hc
    · exact h.imp_right (Or.imp_right (Or.imp_right (Or.imp_right fun h => ⟨h, hc⟩)))
  · exact (mean_ind_or_le _ _ _).trans <| add_le_add (clash_rare h₁ h₃) <| (mean_ind_or_le _ _ _).trans <|
      add_le_add (twice_rare h₂) <| (mean_ind_or_le _ _ _).trans <| add_le_add (alike_rare h₁) <|
      (mean_ind_or_le _ _ _).trans <| add_le_add (flat_rare h₁) (duped_mirror C A row h₁)
end Pingo.Game
