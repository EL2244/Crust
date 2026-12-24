import Pingo.Robust.Proof.Design.Audit
import Pingo.Robust.Proof.Design.Loop
import Pingo.Robust.Proof.Attempts.Turns

/-! # The design meets the premises of the game on attempts with turns and audits -/
noncomputable section
namespace Pingo.Robust.Proof.Design
open MeasureTheory Finset Classical JointTest JointTest.Proof Coin Pingo.Relation
open Scores (Good AllHonest Bounded withCoin attempt released flaggedTotal)
open Scores.Proof (smooth_ge honest_of honest_zero onCoset_pairs evenMass_eq indep_map attempt_fixed row_facts
  variances_ge)
open Common
open scoped ENNReal

theorem total_eq {Γ : Family} {C : Finset (Party Γ)} (h : Handed Γ) (some : 0 < Γ.row.active) (a b : ℕ) (A : (test Γ C h some a b).Team) :
    (test Γ C h some a b).total A = flaggedTotal Γ.row (honest C A.1) := Scores.Proof.total_eq h some A.1

theorem cut_ge : 1 ≤ cutFactor := Scores.Proof.bounded_nonneg (latent_bounded (.refl _ _) 0)

theorem met : Met := by
  intro Γ C h some Z α t a b hr hC hZ a2 a28 ht lacks tails nb deep hn
  have tu := Scores.Proof.tuned_of hr
  set Z' := Z * Looped.price a b
  obtain ⟨-, -, fa, a17, -⟩ := row_facts Γ.row hr
  obtain ⟨v1, v2⟩ := variances_ge hr
  have h1 : (1 / 2 ^ 110 : ℝ) < 1 := by norm_num
  have k1 := one_le_mul_of_one_le_of_one_le cut_ge smooth_ge
  have card : ∀ A : Team Γ, #(A.1 \ C) ≤ Γ.row.active := fun A => (card_le_card sdiff_subset).trans_eq A.2
  -- the signers of an attempt
  let P (κ : Dealt Γ) (A : Team Γ) (c : ↥(A.1 \ C) → Chal) (i : ↥(A.1 \ C)) := (κ.2 i A.1).party Γ.row (c i)
  let μ (A : Team Γ) (s : ↥(A.1 \ C) → Γ.tw.W) (i : ↥(A.1 \ C)) := latent (Γ.tw.turn (s i)) (Γ.tw.shift (s i))
  have hb : ∀ A s i, Bounded cutFactor (μ A s i) := fun A s i => latent_bounded _ _
  have hon : ∀ κ k, Good Γ C h κ k → ∀ A c, (∀ i, Fit (c i)) →
      AllHonest (images k.1.2) (1 / 2 ^ 110) (dev Γ.row) (P κ A c) fun _ i => (P κ A c i).chal := fun κ k g A c hc _ i =>
    ⟨rfl, honest_of hr g.2 (g.1.passes A i (mem_sdiff.1 i.2).1) (hc i)⟩
  have joint : ∀ κ k, Good Γ C h κ k → ∀ A s c, (∀ i, Fit (c i)) → (test Γ C h some a b).joint κ k A s c =
      (withCoin Γ.row (attempt (images k.1.2) (P κ A.1 c) (fun _ i => (P κ A.1 c i).chal) (μ A.1 s))).map
        fun x => (fun i => parts (x.1 i), x.2) := fun κ k g A s c hc => by
    have := fun i => (hb A.1 s i).1
    have both : ∀ i : ↥(A.1.1 \ C), (do
        let d ← (test Γ C h some a b).draw κ k A i (s i)
        pure (d.2, (← (test Γ C h some a b).score κ k A i d.1 (c i)).1) : PMF _) =
        (Scores.signer (images k.1.2) (P κ A.1 c i) (μ A.1 s i)).map fun z => (parts z.1, z.2) := fun i => ext_mean fun φ => by
      simp only [mean_bind', mean_pure', mean_map', mean_map]
      exact mean_both h1 (hon κ k g A.1 c hc (fun _ => 0) i).2 (s i) fun y n => φ (parts y, n)
    rw [Test.joint, funext both, indep_map, attempt_fixed h1 (hon κ k g A.1 c hc)]
    exact ext_mean fun φ => by simp only [withCoin, mean_bind', mean_pure', mean_map]
  -- a release, at a challenge for each signer
  have apart : ∀ κ k, Good Γ C h κ k → ∀ A tw c, (∀ i, Fit (c i)) → ∃ Ξ : ((test Γ C h some a b).crew A → Pair) → ℤ → ℝ≥0∞,
      (∀ w v, mean (onCosets (test Γ C h some a b) κ k A c w) (Ξ · v ^ α) ≤ .ofReal (figures Γ.row Z' α t).M) ∧
      ∀ (y : (test Γ C h some a b).crew A → Pair) v, let w i := Common.image k.1.2 (y i)
        (test Γ C h some a b).joint κ k A tw c (y, v, true) ≤ .ofReal (figures Γ.row Z' α t).k ^ #((test Γ C h some a b).crew A) *
          (∏ i, inside (w i)) * (test Γ C h some a b).top A v * onCosets (test Γ C h some a b) κ k A c w y * Ξ y v := fun κ k g A s c hc => by
    have := fun i => (hb A.1 s i).1
    have hh := hon κ k g A.1 c hc
    obtain ⟨Ξ, small, mass⟩ := Scores.Proof.release _ _ _ _ _ _ _ _ _ (by norm_num) (by
      rw [Fintype.card_coe]; exact ((card A.1).trans a17).trans (by norm_num)) hh
    let E : (↥(A.1.1 \ C) → Nonce) ≃ (↥(A.1.1 \ C) → Pair) := Equiv.piCongrRight fun _ => partsEquiv ℤ
    have Q : ∀ w, onCosets (test Γ C h some a b) κ k A c w =
        (released (images k.1.2) (P κ A.1 c) (fun _ i => (P κ A.1 c i).chal) w).map E := fun w => by
      rw [onCosets, released]
      exact (congrArg indep (funext fun i : ↥(A.1.1 \ C) => (onCoset_pairs hr k.1.2 (κ.2 i A.1.1) (c i) (w i)).symm)).trans
        (indep_map _ _)
    refine ⟨fun y v => .ofReal (Ξ (E.symm y) v), fun w v => ?_, fun y v => ?_⟩
    · rw [Q, mean_map]
      simp only [Equiv.symm_apply_apply]
      exact (small w v).2.2.2 α a2 a28
    · obtain ⟨y, rfl⟩ := E.surjective y
      intro w
      have e := Scores.Proof.map_equiv_apply (E.prodCongr (Equiv.refl (ℤ × Bool))) (withCoin Γ.row (attempt (images k.1.2)
        (P κ A.1 c) (fun _ i => (P κ A.1 c i).chal) (μ A.1 s))) (E y, v, true)
      rw [joint κ k g A s _ hc, Q, Scores.Proof.map_equiv_apply, ← Fintype.card_coe]
      simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.refl_symm,
        Equiv.refl_apply] at e ⊢
      refine e.trans_le ?_
      simp only [← evenMass_eq k.1.2]
      exact mass _ _ Γ.row (hb A.1 s) y v
  refine ⟨⟨⟨k1, one_le_mul_of_one_le_of_one_le hZ (Game.Looped.one_le_price a hn).2, one_lt_two.trans_le a2, Real.one_le_exp (by positivity), ht, by simp [figures, Scores.figures],
    by norm_num [figures, Scores.figures], Real.le_sqrt_of_sq_le (by linarith), Real.le_sqrt_of_sq_le (by linarith)⟩,
    fun A => ⟨?_, card A.1⟩, fun κ k g A => g.1.rests A.1,
    fun κ k g => Smoothing.Even.mono g.2 ?_ ?_, fun κ k g A i hi s w => ?_, fun κ k g A s c hc w v => ?_,
    fun κ k g A s c hc => apart κ k g A s (fun _ => c) fun _ => hc,
    fun A e c hc => ?_, fun A e c hc ω v => ?_⟩, apart, fun κ k g A i hi s => audit_le hr g A i hi s⟩
  · refine card_pos.1 (lt_of_lt_of_le ?_ (le_card_sdiff C A.1.1))
    rw [A.1.2]; exact Nat.sub_pos_of_lt (hC.trans_lt fa)
  · rw [le_div_iff₀ (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; linarith
  · rw [le_div_iff₀ (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  · -- the image
    have z := honest_zero hr g.2 (g.1.passes A.1 i (mem_sdiff.1 hi).1)
    have := (latent_bounded (Γ.tw.turn s) (Γ.tw.shift s)).1
    rw [← mean_ind_eq]
    simp only [mean_bind', mean_pure', mean_map]
    refine (mean_drawn h1 z.2.1 z.2.2 s fun y => ind (image k.1.2 (parts y) = w)).trans_le ?_
    refine (lintegral_mono fun g => ?_).trans ((lintegral_const _).trans_le (by rw [measure_univ, mul_one]))
    have f := (JointTest.Proof.imageFlat _ _ _ _ _ _ g (good_nonempty k.1.2) h1 z.2.1 z.2.2).1 w
    rw [← mean_ind_eq, mean_map, ← inside_eq] at f
    exact f.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (zero_le_one.trans smooth_ge) cut_ge)) _)
  · -- images and the sum
    have := fun i => (hb A.1 s i).1
    rw [joint κ k g A s c hc, PMF.map_comp, total_eq, ← Fintype.card_coe]
    simp only [← evenMass_eq k.1.2]
    exact (Scores.Proof.shown _ _ _ _ _ _ _ _ _ _ _ Γ.row h1 (hon κ k g A.1 c hc) (hb A.1 s)).2.1 w v
  · -- the tail
    refine le_trans (mean_mono _ fun ω _ => ?_) (tails A.1 e (fun j => back (A.2 j) c) fun j => (turns _).2.1 c hc)
    rw [total_eq]
    simp only [flaggedTotal, Row.flagged, flagged, mean_bind', mean_pure', mean_map]
    refine mean_mono _ fun n _ => mean_le _ fun b _ => ind_mono fun ⟨⟨π, hπ, win⟩, no⟩ => ?_
    obtain ⟨able, lo, hi⟩ := between (c := fun j => back (A.2 j) c) tu hπ
    refine ⟨able, fun small => no ?_⟩
    have u1 := abs_le.1 (Coin.Proof.units_le small.1)
    have u2 := abs_le.1 (Coin.Proof.units_le small.2)
    rw [add_assoc] at win
    obtain ⟨f, val⟩ := Coin.Proof.window_int (r := Γ.row) (Coin.Proof.apart_of (Coin.Proof.rowValues _ hr) (Coin.Proof.rowSizes.2 _ hr)) b
      (x := n + ∑ j ∈ A.1.1 ∩ C, π j) (by omega) (by omega) win
    obtain ⟨w0, w1⟩ := win
    have w0' := (Nat.cast_le (α := ℤ)).2 w0; have w1' := (Nat.cast_lt (α := ℤ)).2 w1
    simp only [Row.coin] at val
    rw [val] at w0' w1'
    exact ⟨decide_eq_true f, able, by omega, by omega⟩
  · -- the tilted draw
    have key := trial_le a hZ hn (lacks A.1 e (fun j => back (A.2 j) c) fun j => (turns _).2.1 c hc) (ω, v)
    refine ⟨le_trans ?_ key, fun safe => (trial_covers hr hC nb deep safe).trans key⟩
    rw [total_eq, Scores.Proof.map_fst_flaggedTotal]
    exact (trial_ge a ω v).trans (le_mul_of_one_le_left' le_self_add)

end Pingo.Robust.Proof.Design
