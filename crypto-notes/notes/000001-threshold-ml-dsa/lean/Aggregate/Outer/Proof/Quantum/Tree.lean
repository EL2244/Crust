import Aggregate.Outer.Proof.Quantum.Call
import Aggregate.Outer.Proof.Quantum.Flow
import Aggregate.Outer.Proof.Quantum.Real
import Quantum.Proof.Compressed.LiftTree
open Compressed

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W] {K : ℕ}

theorem occ_nonneg (Rc : DB C V) (Ψ : B → (C → V) → ℂ) : 0 ≤ occ Rc Ψ := by
  unfold occ
  refine sum_nonneg fun b _ => sum_nonneg fun c _ => ?_
  split_ifs
  · exact rough_nonneg _ _
  · exact le_rfl

theorem tree [AddCommGroup V] (X : Frame C V L) (hX : X.Ok) (F : DB C V → DB C V → ℝ)
    (hF : ∀ i l D, X.Inv i l → i ≤ X.n → (X.cells l).Within D → F (X.cells l) D ≤ X.om l D)
    (P : Prog C V W K) : ∀ (l : L) (i ql dl nl : ℕ) (Ψ : Reg C V W K → (C → V) → ℂ),
    P.Caps ql dl nl → ql ≤ X.q → i + nl ≤ X.n → X.Inv i l → Agrees (X.cells l) Ψ →
    Thin (X.cells l) (X.q - ql) Ψ → meas F P Ψ (X.cells l) ≤ X.bound P l i ql dl nl Ψ ^ 2 := by
  have : Nonempty V := ⟨0⟩
  obtain ⟨hw, hr, hρ, hcl, hG, hch⟩ := hX.signs
  have hY : ∀ i nl, 0 ≤ X.left i nl := fun i nl =>
    sum_nonneg fun m _ => add_nonneg (hch _) (by positivity)
  induction P with
  | stop =>
    intro l i ql dl nl Ψ _ _ hi hI hA _
    have h0 : ∀ D, 0 ≤ X.om l D := fun D => (hX.range i l D hI (by omega)).1
    have h1 : meas F (.stop : Prog C V W K) Ψ (X.cells l) ≤ pot (X.om l) (X.cells l) Ψ := by
      refine sum_le_sum fun D _ => ?_
      by_cases hD : rho (angle (X.cells l)) Ψ D = 0
      · simp [hD]
      · exact mul_le_mul_of_nonneg_right (hF i l D hI (by omega) (within_of_rho hA D hD))
          (rho_nonneg _ _ _)
    have hn := nrm_nonneg Ψ
    have hy := hY i nl
    have hg := hX.gains0 ql dl
    have hp := pot_nonneg h0 (X.cells l) Ψ
    refine h1.trans ?_
    unfold Frame.bound
    rw [jscore_stop]
    set z := pot (X.om l) (X.cells l) Ψ + X.cl * (0 * nrm Ψ) +
      X.left i nl * nrm Ψ with hz
    have hz1 : pot (X.om l) (X.cells l) Ψ ≤ z := by rw [hz]; nlinarith [mul_nonneg hy hn]
    calc _ ≤ z := hz1
      _ = √z ^ 2 := (Real.sq_sqrt (hp.trans hz1)).symm
      _ ≤ _ := by
        gcongr
        have : 0 ≤ X.gains ql dl * √(nrm Ψ) +
          X.w * X.r * √(nl * (occ (X.cells l) Ψ + ql * nrm Ψ)) := by positivity
        linarith
  | act m op next ih =>
    intro l i ql dl nl Ψ hP hq hi hI hA hT
    obtain ⟨s1, s2, s3⟩ := app_sums op hP.1 Ψ (X.cells l)
    have h0 : ∀ D, 0 ≤ X.om l D := fun D => (hX.range i l D hI (by omega)).1
    have hA' : ∀ o, Agrees (X.cells l) (app (op o) Ψ) := by
      intro o b h hb
      by_contra hc
      apply hb
      have : (fun b => Ψ b h) = 0 := by
        funext b'
        by_contra hb'
        exact hc (hA b' h hb')
      simp [app, this]
    have hT' : ∀ o, Thin (X.cells l) (X.q - ql) (app (op o) Ψ) := by
      intro o D hD
      refine hT D fun h0 => hD ?_
      rw [← s3] at h0
      exact (sum_eq_zero_iff_of_nonneg fun o _ => rho_nonneg _ _ _).mp h0 o (mem_univ o)
    have := minkowski3 (fun o => nrm (app (op o) Ψ))
      (fun o => nl * (occ (X.cells l) (app (op o) Ψ) + ql * nrm (app (op o) Ψ)))
      (fun o => pot (X.om l) (X.cells l) (app (op o) Ψ) +
        X.cl * jscore (next o) (fun _ => 0) X.luck (app (op o) Ψ) (X.cells l) +
        X.left i nl * nrm (app (op o) Ψ))
      (fun o => nrm_nonneg _)
      (fun o => by have := occ_nonneg (X.cells l) (app (op o) Ψ)
                   have := nrm_nonneg (app (op o) Ψ); positivity)
      (fun o => by have := pot_nonneg h0 (X.cells l) (app (op o) Ψ)
                   have := nrm_nonneg (app (op o) Ψ)
                   have := jscore_nonneg (next o) X.luck hX.luck0 (app (op o) Ψ) (X.cells l)
                   have := hY i nl
                   positivity)
      (X.gains ql dl) (X.w * X.r) (hX.gains0 _ _) (by positivity)
    have s4 : ∑ o, pot (X.om l) (X.cells l) (app (op o) Ψ) = pot (X.om l) (X.cells l) Ψ := by
      simp only [pot]
      rw [sum_comm]
      simp only [← mul_sum, s3]
    simp only [sum_add_distrib, ← mul_sum, s1, s2, s4] at this
    simp only [meas, Frame.bound, jscore_act]
    exact (sum_le_sum fun o _ => ih o l i ql dl nl _ (hP.2 o) hq hi hI (hA' o) (hT' o)).trans this
  | layer slots next ih =>
    intro l i ql dl nl Ψ hP hq hi hI hA hT
    obtain ⟨hk, hd, hP⟩ := hP
    have h0 : ∀ D, 0 ≤ X.om l D := fun D => (hX.range i l D hI (by omega)).1
    have out := shift_layer (X.om l) (X.cells l) i (X.q - ql) (X.n + (X.q - ql) + slots.card) _ _
      h0 (hG _) hρ (hX.rate i l _ hI (by omega) (by omega)) (hX.size i l hI) slots (by omega) Ψ hT
    have hA' : Agrees (X.cells l) (shift slots Ψ) := fun b h hb => hA _ h hb
    have hT' : Thin (X.cells l) (X.q - (ql - slots.card)) (shift slots Ψ) :=
      out.thin.mono (by omega)
    refine (ih l i (ql - slots.card) (dl - 1) nl _ hP (by omega) hi hI hA' hT').trans ?_
    have hn := nrm_nonneg Ψ
    have hj := jscore_nonneg next X.luck hX.luck0 (shift slots Ψ) (X.cells l)
    have hy := hY i nl
    have hstep := hX.gains_step ql dl slots.card hq hk hd
    have hg' := hX.gains0 (ql - slots.card) (dl - 1)
    have hGs := hG (X.n + (X.q - ql) + slots.card)
    have hsh := sqrt_shift _ _ _
      (X.cl * jscore next (fun _ => 0) X.luck (shift slots Ψ) (X.cells l) +
      X.left i nl * nrm Ψ)
      (pot_nonneg h0 _ Ψ) (pot_nonneg h0 _ _) (by have := Real.pi_pos; positivity) (by positivity)
      out.pot_le
    have hocc : √(nl * (occ (X.cells l) (shift slots Ψ) + (ql - slots.card : ℕ) * nrm Ψ)) ≤
        √(nl * (occ (X.cells l) Ψ + ql * nrm Ψ)) := by
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Nat.cast_sub hk]
      linarith [out.occ_le]
    simp only [Frame.bound, jscore_layer, out.nrm_eq]
    have hsn := Real.sqrt_nonneg (nrm Ψ)
    have h5 := mul_le_mul_of_nonneg_right hstep hsn
    have h6 := mul_le_mul_of_nonneg_left hocc (mul_nonneg hw hr)
    refine pow_le_pow_left₀ (add_nonneg (add_nonneg (mul_nonneg hg' hsn)
      (mul_nonneg (mul_nonneg hw hr) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)) ?_ 2
    rw [← add_assoc, ← add_assoc] at hsh
    rw [add_mul] at h5
    linarith only [hsh, h5, h6]
  | call c next ih =>
    intro l i ql dl nl Ψ hP hq hi hI hA hT
    obtain ⟨h1, hP⟩ := hP
    obtain ⟨m, rfl⟩ : ∃ m, nl = m + 1 := ⟨nl - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hP
    have h0 : ∀ D, 0 ≤ X.om l D ∧ X.om l D ≤ X.w := fun D => hX.range i l D hI (by omega)
    have hn := nrm_nonneg Ψ
    have ho := occ_nonneg (X.cells l) Ψ
    have hg := hX.gains0 ql dl
    cases hc : X.cells l c with
    | some v0 =>
      have e1 : (X.cells l).put c v0 = X.cells l := by simp [DB.put, ← hc]
      have e2 : cut c v0 Ψ = Ψ := by
        funext b h
        by_cases hb : Ψ b h = 0
        · simp [cut, hb]
        · simp [cut, hA b h hb c v0 hc]
      have e3 : ∀ v, v ≠ v0 → cut c v Ψ = fun _ _ => 0 := by
        intro v hv
        funext b h
        by_cases hb : Ψ b h = 0
        · simp [cut, hb]
        · simp [cut, hA b h hb c v0 hc, hv.symm]
      have e4 : meas F (.call c next) Ψ (X.cells l) = meas F (next v0) Ψ (X.cells l) := by
        simp only [meas]
        rw [sum_eq_single v0 (fun v _ hv => by rw [e3 v hv, meas_zero]) (by simp), e1, e2]
      have e5 : jscore (.call c next) (fun _ => 0) X.luck Ψ (X.cells l) =
          jscore (next v0) (fun _ => 0) X.luck Ψ (X.cells l) := by
        rw [jscore_call, sum_eq_single v0 (fun v _ hv => by rw [e3 v hv, jscore_zero]) (by simp),
          e1, e2]
        simp [hc]
      rw [e4]
      refine (ih v0 l i ql dl m Ψ (hP v0) hq (by omega) hI hA hT).trans ?_
      simp only [Frame.bound, e5, Frame.left, sum_range_succ]
      have := hch (i + m)
      have hwr : 0 ≤ X.w * X.r ^ 2 := by positivity
      gcongr
      · linarith
      · linarith
    | none =>
      have hI' := fun v => hX.inv_step i l c v hI (by omega) hc
      have h0' : ∀ v D, 0 ≤ X.om (X.step l c v) D :=
        fun v D => (hX.range (i + 1) _ D (hI' v) (by omega)).1
      obtain ⟨s1, s2, s3⟩ := call_sums (X.cells l) c hc (X.q - ql) Ψ hA hT
      have hl := hX.luck0 _ c hc
      have hpot := call_pot (X.om l) (fun v => X.om (X.step l c v)) (X.cells l) c X.q X.w X.r _ hc
        h0 h0' hr (by have := hch i; positivity) (hX.call i l c hI (by omega) hc) Ψ hA
        (hT.mono (by omega))
      have key := fun v => ih v (X.step l c v) (i + 1) ql dl m (cut c v Ψ) (hP v) hq (by omega)
        (hI' v) (by rw [hX.cells_step]; exact (s3 v).2) (by rw [hX.cells_step]; exact (s3 v).1)
      simp only [Frame.bound, hX.cells_step] at key
      have hjs := fun v => jscore_nonneg (next v) X.luck hX.luck0 (cut c v Ψ) ((X.cells l).put c v)
      have hy := hY (i + 1) m
      have := minkowski3 (fun v => nrm (cut c v Ψ))
        (fun v => m * (occ ((X.cells l).put c v) (cut c v Ψ) + ql * nrm (cut c v Ψ)))
        (fun v => pot (X.om (X.step l c v)) ((X.cells l).put c v) (cut c v Ψ) +
          X.cl * jscore (next v) (fun _ => 0) X.luck (cut c v Ψ) ((X.cells l).put c v) +
          X.left (i + 1) m * nrm (cut c v Ψ))
        (fun v => nrm_nonneg _)
        (fun v => by have := occ_nonneg ((X.cells l).put c v) (cut c v Ψ)
                     have := nrm_nonneg (cut c v Ψ); positivity)
        (fun v => by have := pot_nonneg (h0' v) ((X.cells l).put c v) (cut c v Ψ)
                     have := nrm_nonneg (cut c v Ψ)
                     have := hjs v
                     positivity)
        (X.gains ql dl) (X.w * X.r) hg (by positivity)
      simp only [sum_add_distrib, ← mul_sum, s1] at this
      refine ((sum_le_sum fun v _ => key v).trans ?_).trans' (le_of_eq rfl)
      refine this.trans ?_
      set ξ := ∑ b, rough c (Ψ b) with hξ
      have hξ0 : 0 ≤ ξ := sum_nonneg fun b _ => rough_nonneg _ _
      set J := ∑ v, jscore (next v) (fun _ => 0) X.luck (cut c v Ψ) ((X.cells l).put c v) with hJ
      have hJ0 : 0 ≤ J := sum_nonneg fun v _ => hjs v
      set O := ∑ v, occ ((X.cells l).put c v) (cut c v Ψ) with hO
      have hO0 : 0 ≤ O := sum_nonneg fun v _ => occ_nonneg _ _
      set Y := X.left (i + 1) m with hYd
      have t1 := sqrt_calls ξ (occ (X.cells l) Ψ + ql * nrm Ψ) (O + ql * nrm Ψ) m hξ0
        (add_nonneg hO0 (mul_nonneg (Nat.cast_nonneg _) hn)) (by linarith)
      have hp0 := pot_nonneg (fun D => (h0 D).1) (X.cells l) Ψ
      have hci := hch i
      have a1 : 0 ≤ X.cl * X.luck (X.cells l) c + X.charge i + X.w * X.r ^ 2 := by positivity
      have t2 := sqrt_shift _ _ _ (X.cl * J + Y * nrm Ψ) (add_nonneg hp0 (mul_nonneg a1 hn))
        (sum_nonneg fun v _ => pot_nonneg (h0' v) _ _)
        (mul_nonneg (mul_nonneg hw hr) (Real.sqrt_nonneg _))
        (add_nonneg (mul_nonneg hcl hJ0) (mul_nonneg hy hn)) hpot
      have t3 := mul_le_mul_of_nonneg_left t1 (mul_nonneg hw hr)
      have e6 : X.left i (m + 1) = Y + (X.charge i + X.w * X.r ^ 2) := by
        rw [hYd, Frame.left, Frame.left, sum_range_succ']
        simp only [add_zero, add_assoc, add_comm 1]
      simp only [Frame.bound, jscore_call, hc, if_true, e6, ← hJ]
      have e7 : pot (X.om l) (X.cells l) Ψ +
            (X.cl * X.luck (X.cells l) c + X.charge i + X.w * X.r ^ 2) * nrm Ψ +
            (X.cl * J + Y * nrm Ψ) =
          pot (X.om l) (X.cells l) Ψ + X.cl * (X.luck (X.cells l) c * nrm Ψ + J) +
            (Y + (X.charge i + X.w * X.r ^ 2)) * nrm Ψ := by ring
      rw [e7, ← add_assoc] at t2
      refine pow_le_pow_left₀ (add_nonneg (add_nonneg (mul_nonneg hg (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg hw hr) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)) ?_ 2
      rw [mul_add] at t3
      linarith only [t2, t3]

end Aggregate.Iop.Oracle.Flow
