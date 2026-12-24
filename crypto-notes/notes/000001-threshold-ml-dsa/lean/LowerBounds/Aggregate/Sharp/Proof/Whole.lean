import LowerBounds.Aggregate.Sharp.Statement
import LowerBounds.Aggregate.Sharp.Proof.Rate
import LowerBounds.Aggregate.Whole.Proof
/-! # The count for whole signatures at a pass rate of 1/15 -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset LowerBounds.Oracle Common
set_option exponentiation.threshold 26000

theorem whole_le_sharp {k : Key} {h : W1 → Seed} (g : Good k h) (L : ℕ) (s : Signature) :
    (Pr fun ys : Fin L → Nonce => signer.sign k h ys = some s) ≤ 1 / 2 ^ 25596 := by
  have one : (Pr fun y => ∃ s', signer.attempt k h y = some s' ∧ s' = s) ≤ 1 / Fintype.card Nonce :=
    Pr_le_inv fun a b ⟨_, ha, e⟩ ⟨_, hb, e'⟩ => by
      subst e e'
      unfold Signer.attempt at ha hb
      rw [signer_respond] at ha hb
      exact nonce_fixed ha hb
  refine (Pr_mono fun ys hy => ⟨s, hy, rfl⟩).trans
    ((signer.Pr_sign k h (· = s) (by norm_num) (Sharp.rate_ge_15 g) one L).trans ?_)
  rw [card_Nonce, Nat.cast_pow, Nat.cast_ofNat, show 25600 = 25596 + 4 from rfl, pow_add]
  have : (0 : ℝ) < 2 ^ 25596 := by positivity
  generalize (2 : ℝ) ^ 25596 = x at *
  rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) this]
  linarith

theorem whole65_sharp_holds : Whole65Sharp := by
  intro M Ω₀ _ N L A e dec T R len δ hS hR hc p hp
  have t := A.transfer (F := Unit) (fun z => A.scheme.mu z.ω) (fun _ _ _ => rfl) (fun z => ¬ A.Recovers signer dec T len z)
    (A.decReads signer dec) (fun z => hR ..) fun z T hT hz hz' => hz (A.recovers_congr signer dec z T hT hz')
  rw [Pr_not, Pr_not, card_Rho, card_Dig] at t
  have bad : (Pr fun z : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Unit N L =>
      ∃ j, ¬ Good (A.scheme.key z.ω j) fun w => z.H (A.scheme.mu z.ω j, w)) ≤ N / 2 ^ 54 :=
    (Pr_exists_fin _).trans ((sum_le_sum fun j _ => (A.scheme.Pr_row (fun k g => ¬ Good k g) j).trans_le
      (Pr_mono_inst ((((world A e).comp (World.parts j)).beside.Pr_get fun p : Parts × (W1 → Seed) =>
        ¬ Good (toKey p.1) p.2).trans_le (Pr_bad.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 54)))
        fun p hp g => hp (by rw [key_eq A e hS]; exact g))).trans (by simp [div_eq_mul_inv]))
  have cnt := A.scheme.Pr_decoded signer (F := Unit) (L := L) T len
    (fun ω H a => (dec ((A.scheme.setup ω).run H).1 a H).eval H ω.2) Good (u := 1 / 2 ^ 25596) (by positivity)
    fun k g s hg => whole_le_sharp hg L s
  have key := (Pr_mono (E := A.Recovers signer dec T len) fun z hz => ?_).trans ((Pr_or _ _).trans (add_le_add cnt bad))
  swap
  · by_cases hb : ∃ j, ¬ Good (A.scheme.key z.ω j) fun w => z.H (A.scheme.mu z.ω j, w)
    · exact .inr hb
    · exact .inl ⟨hz.1, hz.2.1, fun j hj => ⟨hz.2.2 j hj, not_not.1 fun g => hb ⟨j, g⟩⟩⟩
  have a3 : (N : ℝ) * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ N * (N + R) / 2 ^ 255 :=
    (mul_le_mul_of_nonneg_left (by norm_num : (1 : ℝ) / 2 ^ 256 + 1 / 2 ^ 512 ≤ 1 / 2 ^ 255) (by positivity)).trans_eq
      (mul_one_div _ _)
  have h2 : p ≤ 2 ^ (len + 1) * (1 / 2 ^ 25596) ^ T := by
    have : ((strings len).card : ℝ) * (1 / 2 ^ 25596) ^ T ≤ 2 ^ (len + 1) * (1 / 2 ^ 25596) ^ T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (card_strings len).le) (by positivity)
    generalize ((1 : ℝ) / 2 ^ 25596) ^ T = x at *
    simp only [p]
    linarith
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp h2
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, one_div, Real.logb_inv, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at h3
  rw [one_div, Real.logb_inv]
  push_cast at h3
  linarith
end LowerBounds.Aggregate.MLDSA
