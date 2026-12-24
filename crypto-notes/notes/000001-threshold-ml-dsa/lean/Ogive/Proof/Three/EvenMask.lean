import Ogive.Proof.Three.Base
import Graupel.Adaptive.Proof.Second
import Rime.Proof.Figures.SampMask
import Common.Tools.Product
/-! # The moment of a mask at the order 2^24, and of a run that reads few masks -/
noncomputable section
namespace Ogive.Three.Proof.EvenStep
open Classical Common Common.Hop Real Finset Function
open Rime (B le)
open scoped ENNReal

/-- One value of a mask. -/
def valueLaw : PMF (ZMod p') := (unif (B 10)).map fun b => ((le b : ℕ) : ZMod p')
theorem value_count (r : ZMod p') : ∃ n : ℕ, valueLaw r = .ofReal (n / 2 ^ 80) ∧ 2 ^ 80 / p' ≤ n ∧ n ≤ 2 ^ 80 / p' + 1 := by
  refine ⟨#((range (256 ^ 10)).filter fun u => u % p' = r.val), ?_, ?_⟩
  · rw [valueLaw, Rime.Constants.map_eq_count _ r (fun b : B 10 => le b % p' = r.val) fun b => ?_]
    · have hc : (Fintype.card (B 10) : ℝ) = 2 ^ 80 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
      rw [hc, ← Rime.Lemmas.Sampler.window_count 10 p' r.val]; rfl
    · exact ⟨fun h => by rw [← h, ZMod.val_natCast], fun h => by rw [← ZMod.natCast_mod, h, ZMod.natCast_zmod_val]⟩
  · have := Nat.count_modEq_card (256 ^ 10) (show 0 < p' by decide) r.val
    rw [Nat.count_eq_card_filter_range] at this
    have e : ((range (256 ^ 10)).filter fun u => u % p' = r.val) = (range (256 ^ 10)).filter fun u => u ≡ r.val [MOD p'] :=
      filter_congr fun u _ => by rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt r)]
    rw [e, this, show (256 : ℕ) ^ 10 = 2 ^ 80 by norm_num]
    split_ifs <;> omega
theorem unif_value (r : ZMod p') : unif (ZMod p') r = .ofReal (1 / p') := by
  rw [unif_apply, ZMod.card, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]
theorem value_ratio : RatioLe (.ofReal (1 + 1 / 2 ^ 60)) valueLaw (unif _) ∧ RatioLe (.ofReal (1 + 1 / 2 ^ 60)) (unif _) valueLaw := by
  have q : 2 ^ 80 / p' = 1152924803151167515 := by norm_num
  refine ⟨fun r => ?_, fun r => ?_⟩ <;> obtain ⟨n, e, a, b⟩ := value_count r <;> rw [q] at a b <;>
    rw [e, unif_value, ← ENNReal.ofReal_mul (by positivity)] <;> refine ENNReal.ofReal_le_ofReal ?_
  · have : (n : ℝ) ≤ 1152924803151167515 + 1 := by exact_mod_cast b
    refine (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)
  · have : (1152924803151167515 : ℝ) ≤ n := by exact_mod_cast a
    refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (by positivity)) (by positivity))
theorem value_renyi : renyi (2 ^ 24) valueLaw (unif _) ≤ .ofReal (exp (1 / 2 ^ 72)) := by
  have h := Graupel.Adaptive.renyi_le_second (κ := 1 + 1 / 2 ^ 60) (by norm_num) value_ratio.1 value_ratio.2 (n := 2 ^ 24) (by norm_num)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (add_one_le_exp _)))
  have k : (1 + 1 / 2 ^ 60 : ℝ) ^ (2 ^ 24) ≤ 2 := by
    refine (pow_le_pow_left₀ (by positivity) (add_comm (1 : ℝ) _ ▸ add_one_le_exp (1 / 2 ^ 60)) _).trans ?_
    rw [← exp_nat_mul]
    refine (exp_le_exp.2 (show _ ≤ (1 / 2 : ℝ) by norm_num)).trans ?_
    have := exp_one_lt_d9
    have e : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (1 / 2)]
  unfold Graupel.Adaptive.second
  generalize (1 + 1 / 2 ^ 60 : ℝ) ^ (2 ^ 24) = y at k
  push_cast; nlinarith
theorem map_unif_pi {n : ℕ} {α β : Type} [Fintype α] [Nonempty α] (f : α → β) :
    (fun X i => f (X i)) <$> unif (Fin n → α) = each n fun _ => (unif α).map f := by
  rw [unif_pi, ← Subgaussian.pi_eq_each, ← Subgaussian.pi_eq_each, Subgaussian.pi_map (fun _ : Fin n => unif α) fun _ => f]; rfl
theorem mask_each : maskLaw = each 640 fun _ => valueLaw := map_unif_pi fun b : B 10 => ((le b : ℕ) : ZMod p')
theorem mask_renyi : renyi (2 ^ 24) maskLaw (unif Resp) ≤ .ofReal (exp (640 / 2 ^ 72)) := by
  rw [mask_each, unif_pi]
  refine (renyi_each_pow (by norm_num) 640 fun _ => value_renyi).trans_eq ?_
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]; norm_num
/-- A run with at most n calls at cells whose laws differ. -/
theorem renyi_lazy {Z α : Type} {V : Z → Type} {ν ν' : (z : Z) → PMF (V z)} {c : Z → Bool} {a : ℝ} (ha : 1 < a) {r : ℝ≥0∞} (r1 : 1 ≤ r)
    (yes : ∀ z, c z → renyi a (ν z) (ν' z) ≤ r) (off : ∀ z, c z = false → ν z = ν' z) (p : Prog Z V α) :
    ∀ n T, Law.Calls c p n → renyi a (lazy ν p T) (lazy ν' p T) ≤ r ^ n := by
  induction p with
  | ret x => intro n T _; exact (renyi_self ha _).trans_le (one_le_pow₀ r1)
  | draw q k ih => exact fun n T h => renyi_bind_right ha q fun b hb => ih b n T (h b hb)
  | ask z k ih =>
    intro n T h
    cases e : T z with
    | some y => rw [lazy_ask_some _ e, lazy_ask_some _ e]; exact (ih y _ T (h.2 y)).trans (pow_le_pow_right₀ r1 (Nat.sub_le ..))
    | none =>
      rw [lazy_ask_none _ e, lazy_ask_none _ e]
      refine (renyi_bind_le_mul ha _ _ fun y _ => ih y _ _ (h.2 y)).trans ?_
      have := h.1
      cases m : c z with
      | false => rw [off z m, renyi_self ha, one_mul]; exact le_rfl
      | true =>
        rw [m] at this
        refine (mul_le_mul_left (yes z m) _).trans_eq ?_
        rw [← pow_succ']; congr 1; simp only [Bool.toNat_true] at this ⊢; omega
end Ogive.Three.Proof.EvenStep
