import QuantumEngine.OneEnergyCorollary
import QuantumEngine.LinearChargedSum
/-! The theorems of the engine for any bound on the mean of Γ. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

open Classical
variable {σ : Sig} {Key : Type} [Fintype Key]
variable {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1)

include π0 π1
/-- The main theorem, with e_Θ cut at e₁ (so also with hits), for any bound Ψ on the mean of Γ. -/
theorem key_mean_bound_any {ν : Num} {y T Ψ x : ℝ} {I : Key → Inst σ} {Θ bad : ∀ κ, (I κ).M.U → Prop}
    (o : ∀ κ, (I κ).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) (h : SecondL π ν y I bad) (t : ν.Tail Key y T)
    (a : ∑ κ, π κ * (I κ).P.Gam (I κ).φ ≤ Ψ) (he : ∑ κ, π κ * min ν.P.e1 ((I κ).P.eT (I κ).φ (Θ κ)) ≤ x) :
    ∑ κ, π κ * (I κ).p (Θ κ) ≤ (Ψ + x) / ν.P.e1 + T := by
  have e0 := h.par.e0
  have k := h.tail π0 π1 o (fun κ u => Θ κ u ∧ (I κ).P.eT (I κ).φ (Θ κ) ≤ ν.P.e1) t
  have g := div_le_div_of_nonneg_right (add_le_add a he) e0.le
  have c : ∀ κ, (I κ).p (Θ κ) + ((I κ).P.eng ν.Φ (I κ).φ).en (fun u => Θ κ u ∧ (I κ).P.eT (I κ).φ (Θ κ) ≤ ν.P.e1) / ν.P.e1
      ≤ (I κ).p (fun u => Θ κ u ∧ (I κ).P.eT (I κ).φ (Θ κ) ≤ ν.P.e1)
        + ((I κ).P.Gam (I κ).φ + min ν.P.e1 ((I κ).P.eT (I κ).φ (Θ κ))) / ν.P.e1 := fun κ => by
    by_cases d : (I κ).P.eT (I κ).φ (Θ κ) ≤ ν.P.e1
    · simp only [d, and_true, min_eq_right d]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right ((o κ).ops.en_le _ _) e0.le)
    · have p1 : (I κ).p (Θ κ) ≤ 1 := ((pj_proj _).le _).trans_eq (o κ).unit
      have g0 : 0 ≤ (I κ).P.Gam (I κ).φ / ν.P.e1 := div_nonneg (sum_nonneg fun u _ => ((o κ).ops.Fs_pos u).nonneg _) e0.le
      have p0 : 0 ≤ (I κ).p fun _ => False := sq_nonneg _
      simp only [d, and_false, min_eq_left (not_le.1 d).le, Eng.en, if_false, sum_const_zero, zero_div, add_div,
        div_self e0.ne']
      linarith
  have s := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (c κ) (π0 κ)
  simp only [mul_add (π _), sum_add_distrib, ← mul_div_assoc, ← sum_div] at s
  linarith
theorem once_any0 {ν ν' : Num} {y y' Ψ : ℝ} {I I' : Key → Inst σ} {Θ bad : ∀ κ, (I κ).M.U → Prop} {Θ' bad' : ∀ κ, (I' κ).M.U → Prop}
    (o : ∀ κ, (I κ).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) (h : SecondL π ν y I bad)
    (g : ∑ κ, π κ * ((I κ).P.Gam (I κ).φ + (I κ).P.eT (I κ).φ (Θ κ)) ≤ Ψ)
    (h' : SecondL π ν' y' I' bad') (o' : ∀ κ, (I' κ).Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) {ρ x T T' : ℝ}
    (t : ν.Tail Key y T) (t' : ν'.Tail Key y' T') (he : ρ * ν.P.e1 ≤ ν'.P.e1)
    (en : ∀ κ, ((I' κ).P.eng ν'.Φ (I' κ).φ).en (Θ' κ)
      ≤ ρ * (∑ u, if Θ κ u then 0 else ev ((I κ).P.Fs u) (pj ((I κ).M.occ u) (I κ).φ)) + x) :
    ∑ κ, π κ * (I κ).p (Θ κ) + ∑ κ, π κ * (I' κ).p (Θ' κ) ≤ Ψ / ν.P.e1 + T + x / ν'.P.e1 + T' := by
  have a := h.tail π0 π1 o Θ t
  have a' := h'.tail π0 π1 o' Θ' t'
  replace g := div_le_div_of_nonneg_right g h.par.e0.le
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
  linarith
/-- The corollary of the main theorem for any bound Ψ on the mean of Γ + e_Θ. -/
theorem once_any {ν ν' : Num} {y y' : ℝ} {M : Key → Data σ} (S : ∀ κ, Std (M κ)) (φ : Key → σ.Hs) (N : ∀ κ, σ.Pt → (M κ).Lab → σ.Bs → Prop)
    (hw : ∀ κ, (M κ).Msg → (M κ).Dg) (Brk : ∀ κ, (M κ).U → σ.Bs → (M κ).Wit → (M κ).Msg × (M κ).Msg)
    {Θ bad bad' : ∀ κ, (M κ).U → Prop} {e Ψ T T' : ℝ} (s : ∀ κ, (S κ).Hyp e ν.cm)
    (o : ∀ κ, Inst.Ok ⟨M κ, (S κ).ops, φ κ⟩ ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η)
    (h : SecondL π ν y (fun κ => ⟨M κ, (S κ).ops, φ κ⟩) bad)
    (g : ∑ κ, π κ * ((S κ).ops.Gam (φ κ) + (S κ).ops.eT (φ κ) (Θ κ)) ≤ Ψ)
    (o' : ∀ κ, Inst.Ok ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩ ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η)
    (h' : SecondL π ν' y' (fun κ => ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩) bad')
    (t : ν.Tail Key y T) (t' : ν'.Tail Key y' T') (he : 1.03 * ν.P.e1 ≤ ν'.P.e1) :
    ∑ κ, π κ * ‖pj (fun b => ∃ u, Θ κ u ∧ (M κ).occ u b) (φ κ)‖ ^ 2
      + ∑ κ, π κ * ‖pj (fun b => ∃ u, ¬ Θ κ u ∧ ((M κ).charge (N κ) (hw κ) (Brk κ)).occ u b) (φ κ)‖ ^ 2
      ≤ Ψ / ν.P.e1 + T + T' := by
  have a := once_any0 π0 π1 o h g h' o' t t' (Θ' := fun κ u => ¬ Θ κ u) (x := 0) he fun κ => by
    rw [add_zero, mul_sum]
    refine sum_le_sum fun u _ => ?_
    by_cases d : Θ κ u
    · rw [if_neg (not_not.2 d), if_pos d, mul_zero]
    · rw [if_pos d, if_neg d]; exact (s κ).once_le (o κ).hyp u _
  rwa [zero_div, add_zero] at a

section dec
variable {G An : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [Fintype An] {I : Key → Inst σ}
  {D : ∀ k, Decider G (I k).M An} {Φ : FPar} {n lb m r t : ℕ} {cm : ℕ → ℝ} (o : ∀ k, (I k).Ok cm Φ r n t lb 0) (n0 : 0 < n)
  {Ψ Cf X : ℝ} (a : ∑ κ, π κ * (I κ).P.Gam (I κ).φ ≤ Ψ) (nv : ∀ k u, (I k).M.valid u = ∅) (w : ∀ k, (I k).WD (D k))
  (hm : 0 < m) (c : AdvD π I D Φ n lb m Cf X)
include o n0 a nv w hm c
theorem decider_bound_any {α : ℝ} (e : α = (4 * m ^ 2 - 1) / (3 * n)) (a1 : α ≤ 1 / 4) :
    (1 - Φ.ζ) * (1 - 1.1 * α) * ∑ k, π k * (I k).p (D k).sure
      ≤ Ψ + (Φ.J / 2 * (lb * Cf) + 4 * X) / α := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : 0 < α := e ▸ div_pos (by nlinarith) (by positivity)
  have k := sum_le_sum fun k (_ : k ∈ univ) => mul_le_mul_of_nonneg_left ((Eng.decider_bound_signed (M := (I k).engK Φ) ((I k).dc (D k)) n1 (o k).wt hm
    (o k).engK (fun u _ _ => (o k).coverK u) (w k).co (o k).fit.par.ζ1 (a := α) (p := (I k).p (D k).sure)
    (by rw [e]; field_simp) a1 (((pj_proj _).le _).trans_eq (o k).unit) (Ops.p_le (P := (I k).P) (Φ := Φ) _ _)).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((o k).enK (nv k)) a0.le) le_rfl)) (π0 k)
  simp only [mul_add, sum_add_distrib, mul_left_comm (π _), ← mul_sum] at k
  rw [← sub_le_iff_le_add', le_div_iff₀' a0]
  linarith [mul_le_mul_of_nonneg_left (a) a0.le, c.hash]
theorem decider_bound_any' [Unique Key] {ω0 : ℝ} (hω : n ≤ 2 * ω0 * m ^ 2) (c0 : 0 < 1 - Φ.ζ - 4 * (Φ.J / 2 * (lb * Cf) + 4 * X)) :
    (I default).b (D default).sure
      ≤ max ω0 ((Ψ) / (1 - Φ.ζ - 4 * (Φ.J / 2 * (lb * Cf) + 4 * X))) := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have g := a
  have h := c.hash
  have f := c.find
  rw [Fintype.sum_unique] at π1 g h f
  rw [π1, one_mul] at g h f
  have X0 : 0 ≤ X := le_trans (Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity) f
  exact (Eng.decider_bound_nokey (M := (I default).engK Φ) ((I default).dc (D default)) n1 (o _).wt hm (o _).engK (fun u _ _ => (o _).coverK u) (w _).co hω
    (by linarith [(mean_grid (J := Φ.J) (lb := lb) c.fill).2]) h c0).trans (max_le_max le_rfl
      (div_le_div_of_nonneg_right (((o _).enK (nv _)).trans g) c0.le))
end dec
set_option synthInstance.maxSize 1024
attribute [local irreducible] Nest.prj Nest.H Nest.J Nest.j Nest.form Eng.keptV
variable {ν ν' : NumU} {I : Key → One σ} {y y' T T' Ψ : ℝ}
/-- The one-energy theorem and its corollary for any bound Ψ on the mean of Γ' = 1.002Γ + ν x_Θ. -/
theorem nest_any {Θ bad : ∀ κ, (I κ).M.U → Prop} (h : SecondU π ν I bad) (t : ν.Tail Key y T)
    (a : ∑ κ, π κ * (I κ).Gam (Θ κ) ≤ Ψ) : ∑ κ, π κ * (I κ).inst.p (Θ κ) ≤ Ψ / ν.Q.e + T := by
  refine (h.tail π0 π1 t Θ _ (fun κ u => add_nonneg (mul_nonneg (by norm_num) (((h.ok κ).ops.Fs_pos u).nonneg _))
    (mul_nonneg (h.ok κ).ν0.le (((h.ok κ).nest u).pos.nonneg _))) fun κ u => h.lam κ ▸ (h.ok κ).start u).trans
    (add_le_add (le_trans ?_ (div_le_div_of_nonneg_right a h.par.e0.le)) le_rfl)
  rw [sum_div]
  exact sum_le_sum fun κ _ => (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((h.ok κ).gam _) h.par.e0.le)
    (π0 κ)).trans_eq (mul_div_assoc _ _ _).symm
theorem nest_once_any {Θ bad bad' : ∀ κ, (I κ).M.U → Prop} (a : ∑ κ, π κ * (I κ).Gam (Θ κ) ≤ Ψ)
    (h : SecondU π ν I bad) (t : ν.Tail Key y T) {C : ∀ κ, ChargeU (I κ)}
    (h' : SecondU π ν' (fun κ => (C κ).one) bad') (t' : ν'.Tail Key y' T') (he : ν.Q.e ≤ ν'.Q.e) :
    ∑ κ, π κ * (I κ).inst.p (Θ κ) + ∑ κ, π κ * (C κ).one.inst.p (fun u => ¬ Θ κ u) ≤ Ψ / ν.Q.e + T + T' := by
  have g0 : ∀ κ u, 0 ≤ 1.002 * ev ((I κ).ops.Fs u) (pj ((I κ).M.occ u) (I κ).φ) := fun κ u =>
    mul_nonneg (by norm_num) (((h.ok κ).ops.Fs_pos u).nonneg _)
  have k := SecondU.tail π0 π1 h t Θ _
    (fun κ u => add_nonneg (g0 κ u) (mul_nonneg (h.ok κ).ν0.le (((h.ok κ).nest u).pos.nonneg _)))
    fun κ u => h.lam κ ▸ (h.ok κ).start u
  have k' := h'.tail π0 π1 t' (fun κ u => ¬ Θ κ u) _ g0 fun κ u => h'.lam κ ▸ ChargeU.start (h.ok κ) (h'.ok κ) u
  refine (add_le_add k k').trans ?_
  rw [add_add_add_comm, add_assoc (Ψ / ν.Q.e), ← sum_add_distrib]
  refine add_le_add (le_trans ?_ (div_le_div_of_nonneg_right a h.par.e0.le)) le_rfl
  rw [sum_div]
  refine sum_le_sum fun κ _ => ?_
  rw [← mul_add, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add le_rfl (div_le_div_of_nonneg_left (sum_nonneg fun u _ => by
    split_ifs; exacts [le_rfl, g0 κ u]) h.par.e0 he)).trans_eq ?_) (π0 κ)
  rw [← add_div, One.Gam, Ops.Gam, One.xT, mul_sum, mul_sum]
  congr 1
  refine sum_add_distrib.symm.trans ((sum_congr rfl fun u _ => ?_).trans sum_add_distrib)
  by_cases d : Θ κ u
  · rw [if_pos d, if_pos d, if_neg (not_not.2 d), add_zero]; rfl
  · rw [if_neg d, if_neg d, if_pos d, zero_add, mul_zero, add_zero]

end QueryEngine
