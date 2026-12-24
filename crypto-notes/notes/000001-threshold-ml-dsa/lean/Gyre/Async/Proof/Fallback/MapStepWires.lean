import Gyre.Async.Proof.Model.WholeX
import Gyre.Async.Proof.Signing.MapStepWires
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Fallback
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Hiding Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {s : Sid ℕ (V L)}

theorem rows_flat (p : Setup L) (c : Ctx Fq (V L) ℕ) (s : Sid ℕ (V L)) (Ds : List (Stmts ℕ (V L))) (hn : s.n ≤ c.I.N)
    {C : List ℕ} (hC : C.length ≤ s.f) (T : ℕ × ℕ × ℕ → V L) (hT : ∀ q, T q ∈ Set.range (algebraMap Fq (V L)))
    (hy : ∀ b r e, T (b, r, e) ≠ 0 → Yields c .none s (c.shapes .none s Ds) (Ctx.countedAll .none s Ds) (.a b r e)) :
    ∃ R : ℕ → ℕ → ℕ → V L, (∀ b r, ∀ i ∈ C, R b r i = 0) ∧ (∀ b r i, R b r i ∈ Set.range (algebraMap Fq (V L))) ∧
      ∀ g : ℕ → Header ℕ (V L) → Val → V L, (∀ i H r, g i H (.a r) = R H.b r i) → ∀ b r e,
        c.wire .none s (c.shapes .none s Ds) (Ctx.countedAll .none s Ds) g (.a b r e) = T (b, r, e) := by
  obtain ⟨R, h0, hR⟩ := rows_onto c (F := .none) rfl s (c.shapes .none s Ds)
    (dealers_countedAll (F := .none) rfl s Ds hn) hC (fun w => match w with | .a b r e => T (b, r, e) | _ => 0) fun w hw => by
      cases w with
      | a b r e => exact by_contra fun hne => hw (hy b r e hne)
      | _ => rfl
  refine ⟨fun b r i => p.flat (R b r i), fun b r i hi => (congrArg p.flat (h0 b r i hi)).trans (map_zero _), fun _ _ _ => flat_mem ..,
    fun g hg b r e => ?_⟩
  refine Eq.trans ?_ ((congrArg p.flat (hR (fun i H v => match v with | .a r => R H.b r i | _ => 0)
    (fun _ _ _ => rfl) b r e)).trans (flat_scalar p (hT (b, r, e))))
  simp only [Values.wire_a, Ctx.rowVal]
  split_ifs
  · rw [map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
    simp only [Function.comp, hg, natPow_mul (K := Fq), map_smul]
  · exact (map_zero _).symm
end Gyre.Async.Fallback
