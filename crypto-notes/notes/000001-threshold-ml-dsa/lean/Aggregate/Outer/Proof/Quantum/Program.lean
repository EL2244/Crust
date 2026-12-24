import Aggregate.Outer.Proof.Quantum.Defs
import Quantum.Proof.Compressed.LiftProgram
open Compressed

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W] {K : ℕ}

theorem app_sums [DecidableEq B] {ι : Type} [Fintype ι] (op : ι → Matrix B' B ℂ)
    (hop : ∑ o, (op o).conjTranspose * op o = 1) (Ψ : B → (C → V) → ℂ) (Rc : DB C V) :
    ∑ o, nrm (app (op o) Ψ) = nrm Ψ ∧ ∑ o, occ Rc (app (op o) Ψ) = occ Rc Ψ ∧
      ∀ θ D, ∑ o, rho θ (app (op o) Ψ) D = rho θ Ψ D := by
  refine ⟨?_, ?_, fun θ D => kraus op hop Ψ (compL θ D)⟩
  · simp only [nrm]
    rw [sum_comm (s := (univ : Finset B))]
    simp only [sum_comm (s := (univ : Finset B'))]
    rw [sum_comm]
    exact sum_congr rfl fun h _ => kraus op hop Ψ (LinearMap.proj h)
  · simp only [occ]
    rw [sum_comm (s := (univ : Finset B))]
    simp only [sum_comm (s := (univ : Finset B'))]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : Rc c = none
    · simp only [hc, if_true, rough]
      rw [sum_comm (s := (univ : Finset B))]
      simp only [sum_comm (s := (univ : Finset B'))]
      rw [sum_comm]
      exact sum_congr rfl fun h _ => kraus op hop Ψ (roughL c h)
    · simp [hc]

theorem score_zero [AddCommGroup V] (h : C → V) (aE : DB C V → ℝ) (aC : DB C V → C → ℝ)
    (P : Prog C V W K) : ∀ Rc, P.score h aE aC (fun _ => 0) Rc = 0 := by
  induction P with
  | stop => intro Rc; simp [Prog.score, mass]
  | call c next ih => intro Rc; simp [Prog.score, mass, ih]
  | layer slots next ih => intro Rc; simp [Prog.score, ih]
  | act m op next ih =>
    intro Rc
    have : ∀ o, (op o).mulVec (fun _ => 0) = fun _ => 0 := fun o => Matrix.mulVec_zero _
    simp [Prog.score, this, ih]

theorem jscore_zero [AddCommGroup V] (P : Prog C V W K) (aE : DB C V → ℝ) (aC : DB C V → C → ℝ)
    (Rc : DB C V) : jscore P aE aC (fun _ _ => 0) Rc = 0 := by simp [jscore, score_zero]

theorem nrm_eq_mass (Ψ : Reg C V W K → (C → V) → ℂ) : nrm Ψ = ∑ h, mass fun z => Ψ z h :=
  sum_comm

theorem jscore_stop [AddCommGroup V] (aE : DB C V → ℝ) (aC : DB C V → C → ℝ)
    (Ψ : Reg C V W K → (C → V) → ℂ) (Rc : DB C V) :
    jscore .stop aE aC Ψ Rc = aE Rc * nrm Ψ := by
  simp [jscore, Prog.score, nrm_eq_mass, mul_sum]

theorem jscore_call [AddCommGroup V] (c : C) (next : V → Prog C V W K) (aE : DB C V → ℝ)
    (aC : DB C V → C → ℝ) (Ψ : Reg C V W K → (C → V) → ℂ) (Rc : DB C V) :
    jscore (.call c next) aE aC Ψ Rc = (if Rc c = none then aC Rc c else 0) * nrm Ψ +
      ∑ v, jscore (next v) aE aC (cut c v Ψ) (Rc.put c v) := by
  simp only [jscore, Prog.score, sum_add_distrib, nrm_eq_mass, mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_eq_single (h c) (fun v _ hv => by simp [cut, Ne.symm hv, score_zero]) (by simp)]
  simp [cut]

theorem jscore_layer [AddCommGroup V] (slots : Finset (Fin K)) (next : Prog C V W K)
    (aE : DB C V → ℝ) (aC : DB C V → C → ℝ) (Ψ : Reg C V W K → (C → V) → ℂ) (Rc : DB C V) :
    jscore (.layer slots next) aE aC Ψ Rc = jscore next aE aC (shift slots Ψ) Rc := rfl

theorem jscore_act [AddCommGroup V] (m : ℕ) (op : Fin m → Matrix (Reg C V W K) (Reg C V W K) ℂ)
    (next : Fin m → Prog C V W K) (aE : DB C V → ℝ) (aC : DB C V → C → ℝ)
    (Ψ : Reg C V W K → (C → V) → ℂ) (Rc : DB C V) :
    jscore (.act m op next) aE aC Ψ Rc = ∑ o, jscore (next o) aE aC (app (op o) Ψ) Rc := by
  simp only [jscore, Prog.score]
  rw [Finset.sum_comm]
  rfl

theorem jscore_nonneg [AddCommGroup V] (P : Prog C V W K) (aC : DB C V → C → ℝ)
    (hC : ∀ D j, D j = none → 0 ≤ aC D j) :
    ∀ (Ψ : Reg C V W K → (C → V) → ℂ) (Rc : DB C V), 0 ≤ jscore P (fun _ => 0) aC Ψ Rc := by
  induction P with
  | stop => intro Ψ Rc; simp [jscore_stop]
  | call c next ih =>
    intro Ψ Rc
    rw [jscore_call]
    refine add_nonneg (mul_nonneg ?_ (by unfold nrm; positivity)) (sum_nonneg fun v _ => ih v _ _)
    split_ifs with h
    · exact hC _ _ h
    · exact le_rfl
  | layer slots next ih => intro Ψ Rc; exact ih _ _
  | act m op next ih => intro Ψ Rc; rw [jscore_act]; exact sum_nonneg fun o _ => ih o _ _

theorem meas_zero [AddCommGroup V] (F : DB C V → DB C V → ℝ) (P : Prog C V W K) :
    ∀ Rc : DB C V, meas F P (fun _ _ => 0) Rc = 0 := by
  induction P with
  | stop => intro Rc; simp [meas, pot, rho, comp]
  | call c next ih =>
    intro Rc
    have : ∀ v : V, cut c v (fun (_ : Reg C V W K) _ => 0) = fun _ _ => 0 := fun v => by
      funext b h; simp [cut]
    simp [meas, this, ih]
  | layer slots next ih => intro Rc; exact ih _
  | act m op next ih =>
    intro Rc
    have : ∀ o, app (op o) (fun _ (_ : C → V) => 0) = fun _ _ => 0 := fun o => by
      funext b h; simp [app, Matrix.mulVec, dotProduct]
    simp [meas, this, ih]

theorem jscore_eq_meas [AddCommGroup V] (P : Prog C V W K) (aE : DB C V → ℝ) :
    ∀ (Ψ : Reg C V W K → (C → V) → ℂ) (Rc : DB C V),
      jscore P aE (fun _ _ => 0) Ψ Rc = meas (fun R _ => aE R) P Ψ Rc := by
  have : Nonempty V := ⟨0⟩
  induction P with
  | stop => intro Ψ Rc; simp [jscore_stop, meas, pot, ← mul_sum, sum_rho]
  | call c next ih => intro Ψ Rc; simp [jscore_call, meas, ih]
  | layer slots next ih => intro Ψ Rc; exact ih _ _
  | act m op next ih => intro Ψ Rc; simp [jscore_act, meas, ih]

theorem start_occ [Nonempty V] (ψ : B → ℂ) :
    occ (fun _ => none : DB C V) (fun z (_ : C → V) => ψ z) = 0 := by simp [occ, rough, avg]

end Aggregate.Iop.Oracle.Flow
