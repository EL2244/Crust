import Refine.RimeEarned.Proof.Samples.Tries
/-! # The samples of a key check -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
theorem batch_val : samples.BATCH.val = 64 := by unfold samples.BATCH; rfl
theorem batch_len_spec (first stop : U64) (h : first.val ≤ stop.val) :
    samples.batch_len first stop ⦃ r => r.val = min (stop.val - first.val) (64 - first.val % 64) ⦄ := by
  have e := batch_val
  unfold samples.batch_len
  step as ⟨i, hi⟩
  rw [e] at hi
  step as ⟨r, hr⟩
  step as ⟨d, hd⟩
  split
  · next c =>
    have c : d.val < r.val := c
    step as ⟨u, hu⟩
    omega
  · next c =>
    have c : ¬ d.val < r.val := c
    exact (spec_ok _).2 (by omega)
theorem samples_spec (C : Laws φ) (h : IsRow x ρ) {t} (ht : spectrum.Tables.new = ok t) (key label) (first : U64) (count : Usize)
    (hc : count.val ≤ 64 - first.val % 64) : samples.batch x t key label first count ⦃ found short =>
      ∃ ys, List.Forall₂ (IsSample ρ) found.val ys ∧ ys.length + short.val = count.val ∧ ∀ P : R × List ℕ → Prop,
        #{k ∈ range count.val | ∀ y ∈ sample φ ρ (bytes key.val) (bytes label.val) (first.val + k), P y} = short.val + ys.countP (P ·) ⦄ :=
  Samples.batch_spec C h ht key label first count hc
theorem hits_le {X key label a e z} : hits φ ρ X key label a e z ≤ e - a := (card_filter_le _ _).trans (by simp)
theorem hits_add {X key label a e z} (h : a ≤ e) (n : ℕ) : hits φ ρ X key label a (e + n) z = hits φ ρ X key label a e z +
    #{k ∈ range n | ∀ y ∈ sample φ ρ key label (e + k), 2 ^ 36 * (ρ.lv + z * ρ.dl) < ρ.energy (times y.1 X) y.2} := by
  simp only [hits, card_filter]
  rw [← sum_Ico_consecutive _ h (Nat.le_add_right e n), sum_Ico_eq_sum_range (m := e), Nat.add_sub_cancel_left]
end Refine.RimeEarned
