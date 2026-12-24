import Refine.GlazeEngine.Proof.Joined
import Refine.GlazeDealer.Witness
import Refine.Glaze.Proof.Game.Rows
/-! # Some keys are ready and paired, with a placed request -/
noncomputable section
namespace Refine.GlazeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_engine
open Refine.Glaze (setting)
theorem Witness.asked : SomeAsked := fun w => by
  obtain ⟨a, ea, near⟩ := spec_imp_exists Glaze.Play.rows_near
  have len : a.val ≠ [] := by have := a.property; intro e; rw [e] at this; cases this
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ len
  obtain ⟨ρ, hρ, e, -⟩ := near r hr
  obtain ⟨X, g, A, L, K, rfl, per, made, ready, paired, -⟩ := Glaze.Dealer.readyMet (words w) r (.inl ⟨a, ea, hr⟩)
  let Y : glaze_engine.Ext := { toGlaze := X, toMoulinUnaided := @moulin_unaided.Ext.mk ⟨0, 0, 0, 0, 0⟩ (fun _ => .div) (fun _ _ => .div) fun _ _ => .div }
  have row : 5 ≤ ρ.T ∧ ρ.T ≤ 20 ∧ ρ.N ≤ 20 ∧ 3 ≤ ρ.chain ∧ ρ.chain ≤ 22 ∧ 1 ≤ ρ.K ∧ ρ.K ≤ 375 := by
    revert ρ; simp [Glaze.Game.rows]
  simp only [Prod.mk.injEq, Glaze.lineOf] at e
  obtain ⟨n, up, low, -⟩ := ready.set
  simp only [setting] at n low
  let set : Slice Usize := .from (K.map (·.id)) (by rw [List.length_map] at n ⊢; rw [w]; omega)
  obtain ⟨q, eq, -⟩ := spec_imp_exists ((requests w).1 g set 1#usize made.ok)
  have asked : Asked g K 1#usize q := ⟨made.ok, ⟨A, ready⟩, paired, set, by simp [set], eq⟩
  refine ⟨Y, g, K, _, q, asked, ?_⟩
  rw [(asked.ask w).1]
  have count : min (1 * g.per_block.val) (2 ^ 64 - 1) = ρ.K := by rw [per]; omega
  refine ⟨by show 2 ≤ (K.map (·.id.val)).length; omega, n, List.isChain_iff_pairwise.2 up, fun i hi => ⟨by have := low i hi; omega, low i hi⟩, ?_,
    roomy _ ?_ ?_ ?_ ?_⟩
  · show g.row.chain.val ≤ _; split_ifs <;> omega
  · show 0 < min (1 * g.per_block.val) _; omega
  · show min (1 * g.per_block.val) _ ≤ _; omega
  · show 3 ≤ g.row.chain.val; omega
  · show g.row.chain.val ≤ 23; omega
end Refine.GlazeEngine
