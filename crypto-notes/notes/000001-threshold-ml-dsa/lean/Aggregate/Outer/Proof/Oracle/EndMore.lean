import Aggregate.Outer.Proof.Chains.Law
import Aggregate.Outer.Proof.Oracle.End
open Aggregate.Iop.Chains Compressed

open Classical

namespace Aggregate.Iop.OracleEnd

open Aggregate.Iop.Oracle

def ExtZeroStmt : Prop :=
  ∀ (T : Sorts) (W : Type) [Fintype (Cell T)] [Fintype T.Val] [Fintype W] [AddCommGroup T.Val]
    (K : ℕ) (G : Game T) (N : Nums) (luck : DB (Cell T) T.Val → Cell T → ℚ)
    (P : Prog (Cell T) T.Val W K) (ψ : Reg (Cell T) T.Val W K → ℂ) (d n : ℕ),
    Rules G N → N.Ok → Charges G luck → P.Caps 0 d n → mass ψ = 1 →
    P.prob ψ (ExtFails G) ≤ P.lucky ψ luck + (N.β + 1) * n ^ 2 * N.r2 / 2

def ExtRecordedStmt : Prop :=
  ∀ (T : Sorts) (W : Type) [Fintype (Cell T)] [Fintype T.Val] [Fintype W] [AddCommGroup T.Val]
    (K : ℕ) (G : Game T) (N : Nums) (luck : DB (Cell T) T.Val → Cell T → ℚ)
    (P : Prog (Cell T) T.Val W K) (ψ : Reg (Cell T) T.Val W K → ℂ) (q d n : ℕ) (a e : ℝ),
    Rules G N → N.Ok → Charges G luck → P.Caps q d n → mass ψ = 1 → 0 < a → 0 < e →
    measured P ψ (fun R D => G.system.ST R ∨ G.system.ST D ∨
      ∃ r, G.Accepted R r ∧ ¬ G.ext (G.view D (.first r.chain.start))) ≤
      yBound N q d n (P.lucky ψ luck) a e ^ 2

theorem ext_zero : ExtZeroStmt := by
  intro T W _ _ _ _ K G N luck P ψ d n hR hN hC hP hψ
  have : Nonempty T.Val := ⟨0⟩
  have hl := lastChance_le_luck_acc define_unique define_step hR hN hC
  refine (FoldGame.prob_mono P ψ (B := G.system.PP) fun D h => ?_).trans
    (define_zero _ _ W K G.system N luck P ψ d n (define_step T G N hR hN).1 hN
      (fun D j hj => hl D D j (fun _ _ h => h) hj) hP hψ)
  rcases h with hst | ⟨r, hacc, hext⟩
  · exact Or.inl hst
  · by_contra hpp
    exact hext ((define_accept T G N D hR).1 r hpp hacc).1

theorem ext_recorded : ExtRecordedStmt := by
  intro T W _ _ _ _ K G N luck P ψ q d n a e hR hN hC hP hψ ha he
  refine (measured_mono_within P ψ fun R D hw h => ?_).trans
    (define_ext T W K G N luck P ψ q d n a e hR hN hC hP hψ ha he)
  rcases h with h | h | ⟨r, hr, hx⟩
  · exact Or.inl (h.mono hw)
  · exact Or.inl h
  · exact Or.inr ⟨r, hr.mono_acc hw, hx⟩

end Aggregate.Iop.OracleEnd
