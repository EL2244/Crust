import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Plan
import Glaze.Game.Quantum.Proof.Joined.FrugalTools
/-! # The join with the engine: rules for budgets, and the calls of the argument on all replies -/
namespace Glaze.Game.At228.Quantum.Joining
export Glaze.Game.Quantum.Joining (costs_climb costs_grow)
end Glaze.Game.At228.Quantum.Joining
namespace Glaze.Game.At228.Quantum.Sessions.Paid
end Glaze.Game.At228.Quantum.Sessions.Paid
noncomputable section
namespace Glaze.Game.At228.Quantum.Joining
open Common hiding Vec
open Common.Threshold Classical Function Sessions.Paid
open Sess (Costs Pays)

variable {Γ : Setting}
attribute [local irreducible] HashTree.grow HashTree.climb each
theorem costs_ora₃ (z : Ora₃ Γ) : Costs (fun _ => 1) (ora₃ z) 1 := Costs.call le_rfl
theorem costs_node (l r) : Costs (fun _ => 1) (ora₃ (Γ := Γ) (.node l r)) 1 := costs_ora₃ _
theorem costs_tree (l r) : Costs (fun _ => 1) (ora₃ (Γ := Γ) (.tree l r)) 1 := costs_ora₃ _
theorem costs_proofCheck (π : Proof) (b : Name Γ) (s d x) : Costs (fun _ => 1) (π.check b s d x) 114693 := by
  refine Costs.bind_le (b := 114692) (costs_ora₃ _) (fun _ => Costs.bind_le (b := 114691) (costs_ora₃ _) (fun _ => Costs.bind_le (b := 114690)
    (costs_ora₃ _) (fun _ => Costs.bind_le (b := 114689) (costs_ora₃ _) (fun _ => Costs.bind_le (b := 8192 * 14) (costs_ora₃ _) (fun w => ?_)
    (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)
  exact Costs.bind_free (Costs.each fun p => Costs.elim Costs.pure fun _ =>
    Costs.bind (a := 1) (b := 13) (costs_ora₃ _) fun _ => costs_climb costs_node ..) fun _ => Costs.pure
theorem costs_openingCheck (o : Opening) (r : Root Γ) {B} (hB : depth Γ B ≤ 73) (s) : Costs (fun _ => 1) (o.check r B s) 114840 :=
  Costs.mono (Costs.bind (costs_ora₃ _) fun _ => Costs.bind (costs_climb costs_tree ..) fun _ =>
    Costs.bind (costs_climb costs_tree ..) fun _ => Costs.bind_free (costs_proofCheck ..) fun _ => Costs.pure) (by omega)
theorem costs_work (t : Start Γ) (q v k n) : Costs (fun _ => 1) (work t q v k n) k := by
  induction k generalizing n with
  | zero => trivial
  | succ k ih => exact Costs.bind_le (costs_ora₃ _) (fun _ => Costs.ite Costs.pure (ih _)) (by omega)
attribute [local irreducible] work
theorem costs_madeProve (m : Made) (id) (i : Party Γ.ρ) (s r) : Costs (fun _ => 1) (m.prove id i s r) (2 ^ 20 + 2) := by
  unfold Made.prove
  dsimp only
  split
  · refine Costs.elim Costs.pure fun z => Costs.bind_free ?_ fun _ => Costs.pure
    exact Costs.bind_le (costs_ora₃ _) (fun _ => Costs.bind (costs_ora₃ _) fun _ => Costs.sample_bind fun _ =>
      Costs.bind_free (costs_work ..) fun _ => Costs.pure) (by omega)
  · exact Costs.pure
theorem costs_sealed (x : Sealed) (b : Name Γ) : Costs (fun _ => 1) (x.commit b) 16385 := by
  refine Costs.bind_le (a := 8192 * 1) (b := 8193) (Costs.each fun _ => costs_ora₃ _) (fun _ => ?_) (by norm_num)
  exact Costs.bind_le (costs_grow costs_node 13 _) (fun _ => Costs.bind (costs_ora₃ _) fun _ =>
    Costs.bind_free (costs_ora₃ _) fun _ => Costs.pure) (by norm_num)
theorem costs_commitPool (K : 8 ≤ Γ.ρ.K) (id) (i : Party Γ.ρ) (B e) : Costs (fun _ => 1) (commitPool id i B e) (4000 * (B * Γ.ρ.K)) := by
  refine Costs.mono (Costs.bind (Costs.each (a := 16385) fun _ => Costs.sample_bind fun _ => (costs_sealed ..).map) fun _ =>
    Costs.bind (Costs.each (a := 1) fun _ => Costs.sample_bind fun _ => (costs_ora₃ _).map) fun _ =>
    Costs.bind_free (costs_grow costs_tree ..) fun _ => Costs.pure) ?_
  have := Nat.mul_le_mul_left B K
  rcases Nat.eq_zero_or_pos B with rfl | pos
  · simp [depth]
  have a : 2 ^ (depth Γ B - 1) < B + B * Γ.ρ.K := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have b : 2 ^ depth Γ B ≤ 2 ^ (depth Γ B - 1) * 2 := by rw [← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega)
  omega
end Glaze.Game.At228.Quantum.Joining
