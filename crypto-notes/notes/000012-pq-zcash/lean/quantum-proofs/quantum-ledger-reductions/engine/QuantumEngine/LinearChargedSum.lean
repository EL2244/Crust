import QuantumEngine.LinearAmpTheorem
/-! The charged corollary as a sum, on any frames, with the no-key clause for each use. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {σ : Sig} {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν ν' : Num} {y y' : ℝ}
variable (Key) in
/-- The last term of the main bound: p_h/(1−δ)², or, with no key and p_h < 1, n p_h/y(1−δ)². -/
def Num.Tail (ν : Num) (y T : ℝ) : Prop := T = ν.ph y / (1 - ν.P.δ) ^ 2 ∨
  Fintype.card Key = 1 ∧ ν.ph y < 1 ∧ T = ν.n * ν.ph y / y / (1 - ν.P.δ) ^ 2
include π0 π1
theorem SecondL.tail {I : Key → Inst σ} {bad : ∀ κ, (I κ).M.U → Prop} (o : ∀ κ, (I κ).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η)
    (h : SecondL π ν y I bad) (Θ : ∀ κ, (I κ).M.U → Prop) {T : ℝ} (t : ν.Tail Key y T) :
    ∑ κ, π κ * (I κ).p (Θ κ) ≤ (∑ κ, π κ * ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ)) / ν.P.e1 + T := by
  obtain rfl | ⟨u, small, rfl⟩ := t
  · exact h.en π0 π1 o Θ
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 u
  obtain ⟨s, a, b⟩ := h.core π0 π1 o Θ
  have n1 : (0 : ℝ) < ν.n := by exact_mod_cast h.n0
  have d1 := sub_pos.2 h.δ1
  simp only [Fintype.sum_unique] at π1 b ⊢
  simp only [π1, one_mul] at b ⊢
  refine le_trans (Ops.p_le (P := (I default).P) (Φ := ν.Φ) _ _) ?_
  rw [← sub_le_iff_le_add', le_div_iff₀' (by positivity), mul_div_assoc]
  refine (a default).2.trans (mul_le_mul_of_nonneg_left ?_ n1.le)
  rw [le_div_iff₀' (n1.trans_le h.hy)]
  exact (min_le_iff.1 b).resolve_left (not_le.2 small)
theorem once_tail {I I' : Key → Inst σ} {Θ bad : ∀ κ, (I κ).M.U → Prop} {Θ' bad' : ∀ κ, (I' κ).M.U → Prop}
    (o : ∀ κ, (I κ).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) {B : ℝ} (f1 : ∀ κ, (I κ).P.F1 (I κ).φ ≤ B) (h : RestL π ν y I Θ bad)
    (h' : SecondL π ν' y' I' bad') (o' : ∀ κ, (I' κ).Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) {ρ x T T' : ℝ}
    (t : ν.Tail Key y T) (t' : ν'.Tail Key y' T') (he : ρ * ν.P.e1 ≤ ν'.P.e1)
    (en : ∀ κ, ((I' κ).P.eng ν'.Φ (I' κ).φ).en (Θ' κ)
      ≤ ρ * (∑ u, if Θ κ u then 0 else ev ((I κ).P.Fs u) (pj ((I κ).M.occ u) (I κ).φ)) + x) :
    ∑ κ, π κ * (I κ).p (Θ κ) + ∑ κ, π κ * (I' κ).p (Θ' κ) ≤ ν.main B + T + x / ν'.P.e1 + T' := by
  have a := h.toSecondL.tail π0 π1 o Θ t
  have a' := h'.tail π0 π1 o' Θ' t'
  have g := div_le_div_of_nonneg_right (gam_mean' o π0 π1 h.n0 f1 h.entry h.he) h.par.e0.le
  have k : ∀ κ, ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ) / ν.P.e1 + ((I' κ).P.eng ν'.Φ (I' κ).φ).en (Θ' κ) / ν'.P.e1
      ≤ ((I κ).P.Gam (I κ).φ + (I κ).P.eT (I κ).φ (Θ κ)) / ν.P.e1 + x / ν'.P.e1 := fun κ => by
    have z : 0 ≤ ∑ u, if Θ κ u then 0 else ev ((I κ).P.Fs u) (pj ((I κ).M.occ u) (I κ).φ) :=
      sum_nonneg fun u _ => by split_ifs; exacts [le_rfl, ((o κ).ops.Fs_pos u).nonneg _]
    have e : (I κ).P.Gam (I κ).φ + (I κ).P.eT (I κ).φ (Θ κ) = ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ)
        + ∑ u, if Θ κ u then 0 else ev ((I κ).P.Fs u) (pj ((I κ).M.occ u) (I κ).φ) := by
      rw [Ops.Gam, Ops.eT, Eng.en, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      split_ifs
      · rw [add_zero, add_comm]; exact (ev_add _ _ _).symm
      · exact add_comm _ _
    have b := div_le_div_of_nonneg_right (en κ) h'.par.e0.le
    generalize (∑ u, if Θ κ u then 0 else ev ((I κ).P.Fs u) (pj ((I κ).M.occ u) (I κ).φ)) = y at *
    have c : ρ * y / ν'.P.e1 ≤ y / ν.P.e1 := by
      rw [div_le_div_iff₀ h'.par.e0 h.par.e0]; nlinarith [mul_le_mul_of_nonneg_left he z]
    rw [add_div] at b
    rw [e, add_div]; linarith
  have s := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (k κ) (π0 κ)
  simp only [mul_add (π _) (_ / _), sum_add_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, π1, one_mul] at s
  rw [Num.main]
  linarith
theorem once_std {M : Key → Data σ} (S : ∀ κ, Std (M κ)) (φ : Key → σ.Hs) (N : ∀ κ, σ.Pt → (M κ).Lab → σ.Bs → Prop)
    (hw : ∀ κ, (M κ).Msg → (M κ).Dg) (Brk : ∀ κ, (M κ).U → σ.Bs → (M κ).Wit → (M κ).Msg × (M κ).Msg)
    {Θ bad bad' : ∀ κ, (M κ).U → Prop} {e B T T' : ℝ} (s : ∀ κ, (S κ).Hyp e ν.cm)
    (o : ∀ κ, Inst.Ok ⟨M κ, (S κ).ops, φ κ⟩ ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) (f1 : ∀ κ, (S κ).ops.F1 (φ κ) ≤ B)
    (h : RestL π ν y (fun κ => ⟨M κ, (S κ).ops, φ κ⟩) Θ bad)
    (o' : ∀ κ, Inst.Ok ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩ ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η)
    (h' : SecondL π ν' y' (fun κ => ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩) bad')
    (t : ν.Tail Key y T) (t' : ν'.Tail Key y' T') (he : 1.03 * ν.P.e1 ≤ ν'.P.e1) :
    ∑ κ, π κ * ‖pj (fun b => ∃ u, Θ κ u ∧ (M κ).occ u b) (φ κ)‖ ^ 2
      + ∑ κ, π κ * ‖pj (fun b => ∃ u, ¬ Θ κ u ∧ ((M κ).charge (N κ) (hw κ) (Brk κ)).occ u b) (φ κ)‖ ^ 2
      ≤ ν.main B + T + T' := by
  have a := once_tail π0 π1 o f1 h h' o' t t' (Θ' := fun κ u => ¬ Θ κ u) (x := 0) he fun κ => by
    rw [add_zero, mul_sum]
    refine sum_le_sum fun u _ => ?_
    by_cases d : Θ κ u
    · rw [if_neg (not_not.2 d), if_pos d, mul_zero]
    · rw [if_pos d, if_neg d]; exact (s κ).once_le (o κ).hyp u _
  rwa [zero_div, add_zero] at a

end QueryEngine
