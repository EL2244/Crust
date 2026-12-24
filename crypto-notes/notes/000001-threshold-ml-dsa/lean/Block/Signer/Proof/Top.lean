import Block.Signer.Proof.Lattices
import Block.Signer.Proof.Numbers.Premises
import Block.Signer.Proof.Numbers.Points
import Block.Signer.Proof.Chain.Top
import Block.Signer.Proof.Chain.One
import Block.Signer.Proof.Chain.Move
import Block.Signer.Proof.Chain.Dither
import Block.Signer.Proof.Chain.Guard
import Block.Signer.Proof.Chain.Bridge
import Block.Signer.Proof.Chain.Set
/-! # The bound in the signing game -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Real
open IdealSigner (real)
open MoulinTracked.Signer (Loss bound)
open scoped ENNReal
set_option exponentiation.threshold 6000
variable [S : Setting]

theorem whole : Chain.Whole := Chain.whole_of Chain.tests (Chain.moves Hop.tools) (Chain.plants Hop.tools) (Chain.guards Hop.tools)
  (Chain.dithers Hop.tools) (Chain.tilts Hop.tools) (Chain.sets Hop.tools) (Chain.swaps Hop.tools)
/-- The caps, with a loss at least that of a row. -/
structure Covered (l : Loss) : Prop where
  blocks : 238 * S.C.blocks S.D ≤ 2 ^ 69
  attempts : S.C.attempts ≤ 2 ^ 60
  row : ∃ ρ ∈ S.D.rates, l.a = ρ.a ∧ (ρ.loss (S.C.blocks S.D) S.C.attempts).c ≤ l.c ∧ (ρ.loss (S.C.blocks S.D) S.C.attempts).e ≤ l.e
theorem bound_of {l : Loss} (hl : Covered l) {α : ℝ} (h1 : 1 < α) (h2 : α ≤ 2 ^ 16) (A : Adversary) (v : Gains) (M : ℕ)
    (hv : v.Bounds Call.isOracle A) (hs : Sends Call.isOracle A M) (small : Chain.Small v (34 * S.C.attempts + 6) S.C.attempts) {Y : ℝ}
    (hY : (sim real verdict).chance A ≤ Y + 1 / 2 ^ 5000) : (game S.D S.R S.C .mu).chance A ≤ bound l S.C.resharings α Y := by
  obtain ⟨hb, ha, ρ, hρ, la, ht, he⟩ := hl
  have hR := rejects hρ
  obtain ⟨kv, ks⟩ := caller_keeps hv hs
  have small' : Chain.Small (v.under id 0) (34 * caps.opens + 6) caps.opens := by
    simpa only [Chain.Small, Gains.under, id, mul_zero, add_zero, caps] using small
  have main := (enter A).trans (whole caps _ hR placed (tested_rate ρ) fits matrices cells α h1 h2 hb ha _ _ _ kv ks small' _ _ _ (exit A) ht he)
  have x0 := Hop.chance_nonneg (sim real verdict) A
  generalize (sim real verdict).chance A = X at *
  have θ : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have a2 : (2 : ℝ) ≤ ρ.a := by exact_mod_cast hR.2.2.2.1
  have o0 : 0 ≤ ((ρ.a : ℝ) - 1) / ρ.a := div_nonneg (by linarith) (by linarith)
  have o1 : ((ρ.a : ℝ) - 1) / ρ.a ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have c0 : 0 ≤ l.c := le_trans (rpow_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hR.1) _)
    (pow_nonneg (zero_le_one.trans hR.2.1) _)) _) ht
  have e0 : 0 ≤ l.e := le_trans (mul_nonneg (Nat.cast_nonneg _) hR.2.2.1) he
  have t : (1 / 2 ^ 5000 : ℝ) + 1 / 2 ^ 4050 ≤ 1 / 2 ^ 4000 := by norm_num
  have z0 : 0 ≤ Y + 1 / 2 ^ 4000 := by have : (0 : ℝ) ≤ 1 / 2 ^ 4050 := by positivity
                                       linarith
  have e : 1.00001 * ((1 + 1 / 2 ^ 180) * X + 1 / 2 ^ 4050) ≤ 1.00003 * (Y + 1 / 2 ^ 4000) := by
    have : (0 : ℝ) ≤ 1 / 2 ^ 4050 := by positivity
    have : (1 + 1 / 2 ^ 180) * X ≤ 1.00001 * X := mul_le_mul_of_nonneg_right (by norm_num) x0
    generalize (1 / 2 ^ 5000 : ℝ) = a at *; generalize (1 / 2 ^ 4050 : ℝ) = b at *; generalize (1 / 2 ^ 4000 : ℝ) = c at *
    nlinarith
  have p := (rpow_le_rpow (by positivity) e o0).trans ((mul_rpow (by norm_num) z0).trans_le
    (mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) o1) (rpow_nonneg z0 _)))
  have q : (1 / 2 ^ 198 + 1.00001 * (l.c * (1.00001 * ((1 + 1 / 2 ^ 180) * X + 1 / 2 ^ 4050)) ^ (((ρ.a : ℝ) - 1) / ρ.a) + l.e)) ^ (1 - 1 / α) ≤
      (1.0001 * (l.c * (Y + 1 / 2 ^ 4000) ^ (((ρ.a : ℝ) - 1) / ρ.a) + l.e) + 1 / 2 ^ 198) ^ (1 - 1 / α) := by
    refine rpow_le_rpow (by positivity) ?_ θ
    have := mul_le_mul_of_nonneg_left p c0
    have := mul_nonneg c0 (rpow_nonneg z0 (((ρ.a : ℝ) - 1) / ρ.a))
    linarith
  have up : exp ((1 + S.C.resharings) * α * (98 / 10 ^ 14)) ≤ exp ((1 + S.C.resharings) * α / 10 ^ 12) := by
    have : (0 : ℝ) ≤ (1 + S.C.resharings) * α := by positivity
    exact exp_le_exp.2 (by linarith)
  rw [bound, mul_add, add_comm, la]
  exact main.trans (add_le_add (le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity)))
    (mul_le_mul up q (by positivity) (exp_pos _).le))
theorem price_signing (D Y) : Form.signing.price D Y = Y := by simp only [Form.price, Form.factor, one_mul, add_zero]
theorem secure_signing {l : Loss} (hl : Covered l) {α : ℝ} (h1 : 1 < α) (h2 : α ≤ 2 ^ 16) (A : Adversary) (v : Gains) (M : ℕ)
    (hv : v.Bounds Call.isOracle A) (hs : Sends Call.isOracle A M) (small : Chain.Small v (34 * S.C.attempts + 6) S.C.attempts)
    (pos : 0 ≤ v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)) : Secure .signing S.D S.R S.C A l α v M := by
  simp only [Secure, price_signing]
  exact ⟨bound_of hl h1 h2 A v M hv hs small
      ((to_forgery A v M hv hs).trans (by rw [max_eq_right pos]; exact le_add_of_nonneg_right (by positivity))),
    bound_of hl h1 h2 A v M hv hs small (to_lattices A), (message_le A).trans (add_le_add le_rfl (clash_le A v M hv hs))⟩
end BlockSigner
