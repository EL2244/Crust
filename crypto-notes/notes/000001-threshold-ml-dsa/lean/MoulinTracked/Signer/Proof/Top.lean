import MoulinTracked.Signer.Proof.Lattices
import MoulinTracked.Signer.Proof.Premises
import Moulin.IdealSigner.Proof.Top
import Moulin.Proof.Lines.Rows.Num
/-! # The bound on the ideal signer, for any kit -/
noncomputable section
namespace MoulinTracked.Signer
open Common Moulin Classical Real
open IdealSigner (Caps real room)
open Moulin.Proof.Lines.Chain (Constants Premises Fits Matrices)
open scoped ENNReal
set_option exponentiation.threshold 6000
variable [K : Kit]

section
variable [W : Widths] {L : Constants} (hP : Premises L) (hF : Fits) (hM : Matrices) (C : Caps) {l : Loss}
  (hb : K.m * C.blocks ≤ 2 ^ 69) (ha : C.attempts ≤ 2 ^ 60) (la : l.a = L.a)
  (ht : (L.s0 ^ L.charged C.blocks C.attempts * L.σ ^ C.attempts) ^ (1 / (L.a : ℝ)) ≤ l.c)
  (he : L.charged C.blocks C.attempts * L.eps ≤ l.e)
include hP hF hM hb ha la ht he
theorem bound_of {α : ℝ} (h1 : 1 < α) (h2 : α ≤ 2 ^ 16) (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A)
    (hs : Sends Call.isOracle A M) (small : Moulin.Proof.Lines.Rows.Small v (34 * C.attempts + 6) C.attempts) {Y : ℝ}
    (hY : (sim C real verdict).chance A ≤ Y + 1 / 2 ^ 5000) : (game C .mu).chance A ≤ bound l C.resharings α Y := by
  obtain ⟨kv, ks⟩ := caller_keeps hv hs
  have small' : Moulin.Proof.Lines.Rows.Small (v.under id 0) (34 * (caps C).opens + 6) (caps C).opens := by
    simpa only [Moulin.Proof.Lines.Rows.Small, Gains.under, id, mul_zero, add_zero, caps] using small
  have main := (enter C A).trans (Moulin.Proof.Lines.Rows.signs_figure_gen (caps C) hP hF hM h1 h2 hb ha _ _ _ kv ks small' (exit C A) ht he)
  have x0 := Hop.chance_nonneg (sim C real verdict) A
  generalize (sim C real verdict).chance A = X at *
  have θ : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have a2 : (2 : ℝ) ≤ L.a := by exact_mod_cast hP.1.2.2.2.1
  have o0 : 0 ≤ ((L.a : ℝ) - 1) / L.a := div_nonneg (by linarith) (by linarith)
  have o1 : ((L.a : ℝ) - 1) / L.a ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have c0 : 0 ≤ l.c := le_trans (rpow_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hP.1.1) _)
    (pow_nonneg (zero_le_one.trans hP.1.2.1) _)) _) ht
  have e0 : 0 ≤ l.e := le_trans (mul_nonneg (Nat.cast_nonneg _) hP.1.2.2.1) he
  have t : (1 / 2 ^ 5000 : ℝ) + 1 / 2 ^ 4900 ≤ 1 / 2 ^ 4000 := by norm_num
  have z0 : 0 ≤ Y + 1 / 2 ^ 4000 := by have : (0 : ℝ) ≤ 1 / 2 ^ 4900 := by positivity
                                       linarith
  have e : 1.00001 * ((1 + 1 / 2 ^ 180) * X + 1 / 2 ^ 4900) ≤ 1.00003 * (Y + 1 / 2 ^ 4000) := by
    have : (0 : ℝ) ≤ 1 / 2 ^ 4900 := by positivity
    have : (1 + 1 / 2 ^ 180) * X ≤ 1.00001 * X := mul_le_mul_of_nonneg_right (by norm_num) x0
    generalize (1 / 2 ^ 5000 : ℝ) = a at *; generalize (1 / 2 ^ 4900 : ℝ) = b at *; generalize (1 / 2 ^ 4000 : ℝ) = c at *
    nlinarith
  have p := (rpow_le_rpow (by positivity) e o0).trans ((mul_rpow (by norm_num) z0).trans_le
    (mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) o1) (rpow_nonneg z0 _)))
  have q : (1 / 2 ^ 198 + 1.00001 * (l.c * (1.00001 * ((1 + 1 / 2 ^ 180) * X + 1 / 2 ^ 4900)) ^ (((L.a : ℝ) - 1) / L.a) + l.e)) ^ (1 - 1 / α) ≤
      (1.0001 * (l.c * (Y + 1 / 2 ^ 4000) ^ (((L.a : ℝ) - 1) / L.a) + l.e) + 1 / 2 ^ 198) ^ (1 - 1 / α) := by
    refine rpow_le_rpow (by positivity) ?_ θ
    have := mul_le_mul_of_nonneg_left p c0
    have := mul_nonneg c0 (rpow_nonneg z0 (((L.a : ℝ) - 1) / L.a))
    linarith
  have up : exp ((1 + C.resharings) * α * (98 / 10 ^ 14)) ≤ exp ((1 + C.resharings) * α / 10 ^ 12) := by
    have : (0 : ℝ) ≤ (1 + C.resharings) * α := by positivity
    exact exp_le_exp.2 (by linarith)
  rw [bound, mul_add, add_comm, la]
  exact main.trans (add_le_add (le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity)))
    (mul_le_mul up q (by positivity) (exp_pos _).le))
theorem secure {α : ℝ} (h1 : 1 < α) (h2 : α ≤ 2 ^ 16) (A : Adversary) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOracle A)
    (hs : Sends Call.isOracle A M) (small : Moulin.Proof.Lines.Rows.Small v (34 * C.attempts + 6) C.attempts)
    (pos : 0 ≤ v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)) : Secure C A l α v M :=
  ⟨bound_of hP hF hM C hb ha la ht he h1 h2 A v M hv hs small
      ((to_forgery C A v M hv hs).trans (by rw [max_eq_right pos]; exact le_add_of_nonneg_right (by positivity))),
    bound_of hP hF hM C hb ha la ht he h1 h2 A v M hv hs small (to_lattices C A),
    (message_le C A).trans (add_le_add le_rfl (clash_le C A v M hv hs))⟩
end
theorem holds_of {B0 : ℝ} {D : ℝ≥0∞} {a : ℕ} {s u e : ℝ} {charged : ℕ → ℕ → ℕ} (v0 : 0 < K.source.variance)
    (s0 : 0 < K.source.split) (a2 : 2 ≤ a) (hs : 0 ≤ s) (hu : 0 ≤ u) (he : 0 ≤ e) (hc : ∀ n Q, charged n Q ≤ n)
    (hT : Tested B0 D) (hD : Dithered) (hB : Rejection.Bounded K.source B0 D (fun n Q ε =>
      .ofReal ((1 + s) ^ charged n Q * (1 + u) ^ Q) ^ (1 / (a : ℝ)) * ε ^ (((a : ℝ) - 1) / a) + charged n Q * .ofReal e) fun _ _ => True)
    {cap : Caps → Prop} {l : Caps → Loss} (h : ∀ C, cap C → K.m * C.blocks ≤ 2 ^ 69 ∧ C.attempts ≤ 2 ^ 60 ∧ (l C).a = a ∧
      ((1 + s) ^ charged C.blocks C.attempts * (1 + u) ^ C.attempts) ^ (1 / (a : ℝ)) ≤ (l C).c ∧
      charged C.blocks C.attempts * e ≤ (l C).e) : Holds cap l := by
  obtain ⟨f, hf, fit⟩ := hD
  letI : Widths := ⟨f, v0, s0⟩
  let L : Constants := ⟨a, 1 + s, 1 + u, e, B0, D, charged⟩
  have hP : Premises L := ⟨⟨le_add_of_nonneg_right hs, le_add_of_nonneg_right hu, he, a2, hc, hB⟩, tested_old L hT⟩
  have hM : Matrices := Moulin.Proof.Lines.Met.matrices_any hf fun _ => rfl
  intro C α hC h1 h2
  obtain ⟨hb, ha, la, ht, he'⟩ := h C hC
  exact ⟨fun A n M hn hs q => secure hP (fits_old fit) hM C hb ha la ht he' h1 h2 A _ M ((Hop.meets _ _ _ _ _).1 A n hn) hs
      (Moulin.Proof.Lines.Rows.small_counted (room ha q) ha) (by unfold Gains.counted; positivity),
    fun A n d h M hn hs q => secure hP (fits_old fit) hM C hb ha la ht he' h1 h2 _ _ M ((Hop.meets _ _ _ _ _).2 A n d h hn) hs
      (Moulin.Proof.Lines.Rows.small_quantum (by rw [add_comm _ h, ← add_assoc]; exact room ha q) ha) (sq_nonneg _)⟩
omit K in
theorem general : General := fun _ _ _ _ _ _ _ v0 s0 a2 hs hu he hc hT hD hB =>
  holds_of v0 s0 a2 hs hu he hc hT hD hB fun _ h => ⟨h.1, h.2, rfl, le_rfl, le_rfl⟩
end MoulinTracked.Signer
