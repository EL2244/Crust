import Graupel.Proof.Resharing.OutCount
open Common.Hop
/-! # Graupel across resharing: two counts of calls for the solvers of the term on ML-KEM -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Finset Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Reshare.Out
open Common (onBelow Sends)
open Graupel.Out.Mu (calls_serveBy)

theorem calls_closed {Q α : Type} {R : Q → Type} (c : Q → Bool) (p : Closed α) : Law.Calls c (closed p : Prog Q R α) 0 :=
  calls_via (k := 0) (Out.calls_none p) fun e => e.elim
theorem calls_aside {Q Z α : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {c : Q → Bool}
    {p : Prog (Q ⊕ Z) (Two R V) α} {n} (h : Law.Calls (onBelow c) p n) : Law.Calls c (aside ν p) n := by
  refine Law.calls_map.2 (calls_serveBy (fun y T => ?_) h _)
  rcases y with y | z
  · exact Law.calls_map.2 (calls_call _ le_rfl)
  · simp only [keeps]; split; exacts [calls_pure _, Law.calls_map.2 (calls_sample _)]
end Graupel.Reshare.Keys
