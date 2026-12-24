import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Frame
import Refine.RimeEarned.Proof.Fit.Ball
/-! # Fit values and the filters -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Refine.Mldsa (read_spec)
theorem tables_returns : ∃ t, spectrum.Tables.new = ok t := tables_exist
theorem short_ball (hρ : ρ ∈ rows) {ct z} (h : short φ ρ ct = some z) :
    Ternary (ρ.P.tau - 1) z ∧ co z 0 = 0 ∧ φ.ball ρ.P ct = some (z.set 0 1) :=
  Balled.short_ball (by have := (rows_sizes ρ hρ).shape; omega) h
theorem of_fit {ct z} (h : fit φ ρ ct = some z) : short φ ρ ct = some z ∧ Passes ρ z := by
  obtain ⟨e, p⟩ := Option.filter_eq_some_iff.1 h
  exact ⟨e, by simpa using p⟩
theorem flat_spec (h : IsRow x ρ) {z} (hz : Ball z) (a) (ha : IntsAre' 128 a.val (auto z)) :
    pick.flat x a ⦃ r => r = true ↔ ∑ j ∈ Ico 1 128, auto z j ^ 2 ≤ ρ.sq ⦄ := by
  unfold pick.flat pick.flat_loop
  rw [roots_eq]
  let I (k : ℕ) (v : I32) : Prop := 1 ≤ k ∧ v.val = ∑ j ∈ Ico 1 k, auto z j ^ 2 ∧ 0 ≤ v.val ∧ v.val ≤ 3481 * (k : ℤ)
  refine spec_bind (index_loop _ I (I 128) _ _ _ (by simp) ⟨le_rfl, by simp, by simp, by simp⟩ ?_ ?_) fun v hv => ?_
  · rintro j it it' v hj e ⟨h1, h2, h3, h4⟩
    have hj : j.val < 128 := hj
    simp only [pick.flat_loop.body, e, bind_tc_ok]
    refine spec_bind (read_spec a j hj) fun i ei => spec_bind (read_spec a j hj) fun i1 e1 => ?_
    have vi : i.val = auto z j.val := by rw [ei, (intsAre_iff.1 ha).2 j hj]
    rw [e1, ← ei]
    have b := abs_le.1 (vi ▸ auto_le hz j.val (by omega))
    have b1 : 0 ≤ i.val * i.val := mul_self_nonneg _
    have b2 : i.val * i.val ≤ 3481 := by nlinarith
    refine spec_bind (Word.mul32 i i (by rw [abs_lt]; omega)) fun i2 e2 => ?_
    refine spec_bind (Word.add32 v i2 (by rw [abs_lt]; omega)) fun w ew => (spec_ok _).2 ⟨w, rfl, by omega, ?_, by omega, by omega⟩
    rw [sum_Ico_succ_top h1, ew, e2, h2, vi, pow_two]
  · intro it it' v e hv
    simp only [pick.flat_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
  obtain ⟨-, h2, h3, h4⟩ := hv
  refine spec_bind (IScalar.hcast_inBounds_spec .U32 v (by scalar_tac)) fun i ei => ?_
  rw [spec_ok, decide_eq_true_iff, UScalar.le_equiv, ← h2, h.squares]
  omega
theorem peak_spec (h : IsRow x ρ) {z} (s) (hs : NatsAre 128 s.val (Spec z)) : pick.low x s ⦃ r => r = true ↔ ∀ t < 128, Spec z t ≤ ρ.peak ⦄ := by
  unfold pick.low pick.low_loop
  rw [roots_eq]
  let J (k : ℕ) (b : Bool) : Prop := b = false ↔ ∀ t < k, Spec z t ≤ ρ.peak
  refine spec_bind (index_loop _ J (J 128) _ _ _ (by simp) (by simp [J]) ?_ ?_) fun b hb => ?_
  · intro t it it' b ht e hb
    have ht : t.val < 128 := ht
    simp only [pick.low_loop.body, e, bind_tc_ok]
    refine spec_bind (read_spec s t ht) fun i ei => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have vi : i.val = Spec z t.val := by rw [ei, (natsAre_iff.1 hs).2 t ht]
    simp only [J] at hb ⊢
    rw [Bool.or_eq_false_iff, hb, Nat.forall_lt_succ_right, ← vi, ← h.peak, decide_eq_false_iff_not, gt_iff_lt, UScalar.lt_equiv, not_lt]
  · intro it it' b e hb
    simp only [pick.low_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hb⟩
  · rw [spec_ok, decide_eq_true_iff, Bool.not_eq_true]; exact hb
theorem fit_spec (C : Laws φ) (h : IsRow x ρ) {t} (ht : spectrum.Tables.new = ok t) (ct : Slice U8) :
    pick.fit x t ct ⦃ (Option.Rel (IsFit ρ) · (fit φ ρ (bytes ct.val))) ⦄ := by
  have := h.sizes.shape
  unfold pick.fit fit
  refine spec_bind (row_terms_spec h) fun i ei => ?_
  have := @usize_big
  refine spec_bind (Usize.add_spec (by show _ + 1 ≤ _; omega)) fun i1 e1 => ?_
  have e1 : i1.val = i.val + 1 := e1
  refine spec_bind (Balled.short_spec (ρ := ρ) C (by omega) ct i1 (by omega)) fun o ho => ?_
  cases e : short φ ρ (bytes ct.val) with
  | none => rw [e] at ho; cases ho; simp
  | some z =>
    rw [e] at ho; cases ho with | some hz => ?_
    simp only [branch_some, bind_tc_ok]
    refine spec_bind (of_spec hz) fun s hs => ?_
    refine spec_bind (sparse_auto_spec hs) fun a ha => ?_
    refine spec_bind (flat_spec h hs.ball a ha) fun b hb => ?_
    rw [Option.filter_some]
    cases b
    · rw [if_neg (by simp), if_neg (by simpa using fun p : Passes ρ z => by simpa using hb.2 p.1)]; exact (spec_ok _).2 .none
    rw [if_pos rfl]
    refine spec_bind (sparse_spectrum_spec hs ht) fun sp hsp => ?_
    refine spec_bind (peak_spec h sp hsp) fun b1 hb1 => ?_
    cases b1
    · rw [if_neg (by simp), if_neg (by simpa using fun p : Passes ρ z => by simpa using hb1.2 p.2)]; exact (spec_ok _).2 .none
    · have p : Passes ρ z := ⟨hb.1 rfl, hb1.1 rfl⟩
      rw [if_pos rfl, if_pos (by simpa using p)]; exact (spec_ok _).2 (.some ⟨hz, hsp, (short_ball h.1 e).2.1, p⟩)
end Refine.RimeEarned
