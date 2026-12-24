import TwinCircuits.LedgerEndTwin
/-! The ledger end with its chance, the twin only, one row of the recursive design: one random function, the six terms of Gt.twinK, each at all Q calls. Collisions of the hashes left as code, and a preimage of the simulation trapdoor's public constant, are cases of EndsL. Bounding them would need a limit on running time, which the model does not have; a signature counts if a table verifies it. -/
namespace CompiledCircuits.Cfg.Lo
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open TowerProofs RecursiveGate RecursiveGate.Gt RecursiveVerifier.WholeMessageStep Finset DerivationTables
variable [Shp] {v : Lo} {kg : Bool}
attribute [local irreducible] led testGates EndsL closedH keyOk EndsM Bound AllK AllSK TwinH OnSl in
theorem endLedger (t : v.ok kg = true) : let x := v.h; (keyOk v.z.k v.z.b v.key = true ∧ v.g.TwinH kg x.H x.P x.Q x.b x.ν x.μ ∧ v.g.OnSl x) ∧ ∀ Q : ℕ, let n : ℝ := #v.g.R.ids.toFinset
    (rf (Wi ⊕ Rows.In) ChildLayoutSteps.Cell).Rare (fun E => ¬ (v.EndsL kg (row t) (pull .inl E) (pull .inr E) ∧ v.g.Steps kg (pull .inl E) ∧ v.g.Bound kg (pull .inl E))) ∅ Q ((Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) +
    (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) + ((2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 + Q ^ 2 / 2 / 2 ^ 256) + (Q * (1 / 2 ^ 160) + Q ^ 2 / 2 / 2 ^ 256) + (Q * (1 / 2 ^ 140) + Q ^ 2 / 2 / 2 ^ 256)) := by
  obtain ⟨u, ⟨k, a, b, -⟩, r⟩ := endGates (next_el (cs := v.cs) (row t) 0).2.1 (Bool.and_eq_true_iff.1 t).2
  refine ⟨⟨k, a, b⟩, fun Q => CipherLift.Rare.imp (fun _ => mt fun ⟨⟨e, d⟩, p, q⟩ => ?_) (r Q)⟩
  unfold EndsM at e; exact ⟨lo_chain (row t) t e.1.1 p q, e.1.1.1.1, d⟩
#print axioms endLedger
end CompiledCircuits.Cfg.Lo
