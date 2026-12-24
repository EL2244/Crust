import Refine.GyreHelpedBatch.Main.Engine
import GyreHelped.Engine.Proof.Deal.Masks
import GyreHelped.Engine.Proof.Deal.Batch
/-! # The claims reach the model's check and dealing, and the guards have content -/
noncomputable section
namespace Refine.GyreHelpedBatch.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-- The model's check, on the first claim that the crate computes. -/
theorem check_eq {α : Type} (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] Fq) (n : ℕ) (τ τ' : ℕ → Fq)
    (log : List ((Show Fq × (Fin g.κ → Fq)) × Fq)) (k : Plan g.κ Fq α) :
    let l : List (Show Fq × Fq) := log.map fun x => (⟨x.1.1.pairs, x.1.1.lin + x.2⟩, kept pub x.2 x.1.2)
    GyreHelped.Engine.check g pub n τ τ' (log.map (·.1)) k =
      if 2 ^ 24 < n + l.length ∨ 16 ^ 8 < pairsOf l then .stop else
      .deal (checkCounts g.κ (pairsOf l)).1 (checkCounts g.κ (pairsOf l)).2 <| .echo <| .take <| .echo <| coinPlan g τ' 0 (.coin 0) fun γ =>
        GyreHelped.Engine.folds g pub τ' (fun i F G H => lastOpen g n τ τ' i F G H k) 0 (coinShares g.κ) (pairsOf l)
          ((lefts l γ).getD · 0) ((rights l).getD · 0) (total l γ) := by
  intro l
  have e : pairsOf l = ((log.map (·.1)).map (·.1.pairs.length)).sum := by simp [pairsOf, l, Function.comp_def]
  have e' : l.length = (log.map (·.1)).length := by simp [l]
  have c := fun γ => copies.2.2 pub log γ
  simp only at c
  rw [e, e']
  unfold GyreHelped.Engine.check
  simp only [l, fun γ => (c γ).1, (c 0).2.1, fun γ => (c γ).2.2]
/-- The inner products are the values that the fold shows, plus masks. -/
theorem inners_eq (K lo len : ℕ) (u v : ℕ → Ext Fq) (a b : Ext Fq) (m : ℕ → Fq) (e : Fin 16) :
    (inners K lo len u v a b).map (· e) = (shownNodes K lo).map fun c : ℕ => (prodShow ((List.range (entries K lo len)).map fun p =>
      (atNode K lo len u a (.of (c : Fq)) p, atNode K lo len v b (.of (c : Fq)) p)) (m c) e).value + m c := by
  unfold inners
  rw [List.map_map]
  refine List.map_congr_left fun c _ => ?_
  rw [copies.1, sub_add_cancel, List.map_map]
  simp only [Function.comp_def]
  rw [Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- Helpers on agreeing keys, one name of the batch and true deliveries hold sharings that fit. -/
theorem honest_fit (O : Oracles) (g : Geometry) (K : Fin g.M → Fin g.M → Bytes) (rid : Bytes) (phase : ℕ) (hK : ∀ i j, K i j = K j i)
    (c : Deal.Count) (ok : g.Ok) : ∀ x < (g.M - g.h) * Deal.dealings g c.random, FitsOn univ g.D₀ fun j =>
      Deal.tape g (streams O j (K j) rid phase) (fun i => Deal.sent g c (streams O i (K i) rid phase) i j) j x := by
  intro x hx
  have t := (Deal.tapesFit g c (table O K rid phase) ok).1 x hx
  have e : (fun j => Deal.tape g (streams O j (K j) rid phase) (fun i => Deal.sent g c (streams O i (K i) rid phase) i j) j x) =
      fun j => Deal.tape g (table O K rid phase) (fun i => Deal.sent g c (table O K rid phase) i j) j x := by
    funext j
    rw [(oneTable.1 O g K rid phase hK c j _).2.1]
    congr 2
    funext i
    rw [(oneTable.1 O g K rid phase hK c i fun _ => []).1]
  rw [e]; exact t
/-- A program that takes one fresh value and declares none: the premises of the second guard are met. -/
def greedy : shows.Program Unit where
  fresh _ := ok 0#usize
  shows _ := ok (Array.repeat 2#usize 0#usize)
  ask _ f := ok (alloc.vec.Vec.new _, (), { f with next := 1#usize })
  take _ _ := ok ()
theorem greedy_refused [wd : Wide] [X : Streams] (x : engine.Helper Unit) (geo) (h₁ : x.at_cover.val < 2 ^ 32) (h₂ : x.at_random.val < 2 ^ 32) :
    x.ask greedy geo ⦃ r _ => r = .Err .Rule ⦄ :=
  (guards wd greedy x).2 geo _ _ _ 0#usize rfl rfl (by simp [Refine.GyreHelped.Small]) h₁ h₂ (.inl (by simp))
end Refine.GyreHelpedBatch.Witness
