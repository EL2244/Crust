import Aggregate.Inner.Proof.FoldGame.All
import Aggregate.Inner.Statement.OracleEnd
import Aggregate.Outer.Proof.Quantum.Root
import Aggregate.Outer.Proof.Quantum.Whole
open Aggregate.Iop.Chains Compressed

open Classical Finset

namespace Aggregate.Iop.OracleEnd

open Aggregate.Iop.Oracle Aggregate.Iop.Oracle.Flow

section Measured
variable {C V W : Type} {K : ℕ} [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V]

theorem measuredFrom_mono {E E' : DB C V → DB C V → Prop} (hE : ∀ R D, E R D → E' R D) :
    ∀ (P : Prog C V W K) (Ψ : (C → V) → Reg C V W K → ℂ) (R : DB C V),
      measuredFrom E P Ψ R ≤ measuredFrom E' P Ψ R
  | .stop, Ψ, R => by
      simp only [measuredFrom]
      refine sum_le_sum fun D _ => ?_
      by_cases h : E R D
      · simp [h, hE R D h]
      · simp only [h, if_false]
        split_ifs
        · exact mass_nonneg_acc _
        · exact le_rfl
  | .call c next, Ψ, R => by
      simp only [measuredFrom]
      exact sum_le_sum fun v _ => measuredFrom_mono hE (next v) _ _
  | .layer slots next, Ψ, R => by
      simp only [measuredFrom]
      exact measuredFrom_mono hE next _ _
  | .act _ op next, Ψ, R => by
      simp only [measuredFrom]
      exact sum_le_sum fun o _ => measuredFrom_mono hE (next o) _ _

theorem measured_mono {E E' : DB C V → DB C V → Prop} (hE : ∀ R D, E R D → E' R D)
    (P : Prog C V W K) (ψ : Reg C V W K → ℂ) :
    measured P ψ E ≤ measured P ψ E' :=
  measuredFrom_mono hE P _ _

end Measured

theorem core_le_yBound {N : Nums} (hN : N.Ok) (q d n : ℕ) {a e : ℝ} (ha : 0 < a) (he : 0 < e)
    (xSq : ℝ) : coreBound (liftParams N q n a e) q d n xSq ^ 2 ≤ yBound N q d n xSq a e ^ 2 := by
  have hs := lift_sums hN q n a e ha he
  have e1 : (liftParams N q n a e).lam = lam N := by
    simp only [Params.lam, liftParams, lam]; ring
  have hlam : 0 ≤ lam N := by
    have : (0 : ℝ) ≤ N.r2 := by
      have := hN.2.1; have := hN.2.2.1
      exact_mod_cast (by linarith : (0 : ℚ) ≤ N.r2)
    unfold lam; positivity
  have hr : 0 ≤ r0 N := by unfold r0; positivity
  have := Real.pi_pos
  unfold coreBound yBound
  rw [e1]
  refine pow_le_pow_left₀ ?_ ?_ 2
  · simp only [liftParams, Params.w, ampG]
    positivity
  · refine add_le_add (le_of_eq rfl) (Real.sqrt_le_sqrt (add_le_add (le_of_eq ?_) hs))
    simp only [liftParams, Params.w]
    ring

theorem define_whole : DefineWholeStmt := by
  intro T W _ _ _ _ K G N luck P ψ q d n a e hR hN hC hP hψ ha he
  exact (define_define T W K G N luck P ψ q d n hR hN hC hP hψ).1 lift a e ha he

theorem define_ext : DefineExtStmt := by
  intro T W _ _ _ _ K G N luck P ψ q d n a e hR hN hC hP hψ ha he
  have : Nonempty T.Val := ⟨0⟩
  have hM := (define_step T G N hR hN).1
  have hl := lastChance_le_luck_acc define_unique define_step hR hN hC
  have hc := lift_counts hM (define_rows _ _ _ N hM hN) hN luck hl q n a e ha he
  have hpp : ∀ (R D : DB (Cell T) T.Val), ExtFails G D → G.system.PP D := by
    intro R D h
    rcases h with hst | ⟨r, hacc, hext⟩
    · exact Or.inl hst
    · by_contra hpp
      exact hext ((define_accept T G N D hR).1 r hpp hacc).1
  refine (measured_mono (fun R D h => hpp R D h) P ψ).trans ?_
  refine (core_measured hc P ψ hP hψ).trans ?_
  exact core_le_yBound hN q d n ha he _

theorem fold_whole : FoldWholeStmt := by
  refine ⟨?_, ?_⟩
  · intro T _ _ _ E _ _ _ G F N Mem _ K luck P ψ q d n a e hR hF hN hC hP hψ ha he
    exact (FoldGame.fold_define T E G F N hR hF hN Mem K luck P ψ q d n hC hP hψ).1 lift a e ha he
  · intro T _ _ _ E _ _ _ G F N Mem _ K luck P ψ q d n a e hd hc hF hN hC hP hψ ha he
    exact ((FoldGame.fold_alone T E G F N hd hc hF hN).2 Mem K luck P ψ q d n hC hP hψ).1 lift
      a e ha he

end Aggregate.Iop.OracleEnd
