import MoulinHelped.Adaptive.OnBytes.Solvers.Proof.Private
import MoulinHelped.Adaptive.OnBytes.Solvers.Proof.Verdict
/-! # The counts of the solver against ML-KEM -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Solvers
open Shared.Games Common Moulin.Proof
open Common.Hop (tools Flat)
open MoulinHelped.UniformRelay (kinds kinds_comp none_kind wider fun_kind flat_fun)
variable {G : Setup} {α : Type} (k : Kit G) (p : Party G × Party G)
theorem solver_run (A : ByteAdversary G α) : (kemSolver k α p).run A = (toKem k p).run ((safe k false).run ((above k mute).run A)) := by
  simp only [kemSolver, above, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
theorem stream_kind : Stream ∈ kinds := by simp [kinds]
theorem flat_stream {Z : Type} : Flat (V := fun _ : Z => Stream) fun _ => unif _ := fun _ => ⟨_, inferInstance, rfl⟩
theorem kem_kind : Flat (toKem k p).ν ∧ ∀ z, (toKem k p).V z ∈ kinds := ⟨flat_stream, fun _ => stream_kind⟩
theorem safe_kind : Flat (safe k false).ν ∧ ∀ z, (safe k false).V z ∈ kinds :=
  ⟨fun | .inl f => flat_fun.1 f | .inr z => flat_stream z, fun | .inl f => fun_kind f | .inr _ => stream_kind⟩
theorem core_kind : Flat (core (G := G) (mute (α := α))).ν ∧ ∀ z, (core (G := G) (mute (α := α))).V z ∈ kinds :=
  ⟨KeyOnly.flat_ora.1, fun z => wider (KeyOnly.ans_kind z)⟩
theorem solver_kind : Hop.Uniform (kemSolver k α p).ν kinds :=
  kinds_comp none_kind (kinds_comp none_kind (kinds_comp core_kind (kinds_comp (safe_kind k) (kem_kind k p))))
theorem kemCalls : KemCalls := fun G k α A n M p y ok c => by
  refine ⟨congrFun (solver_run k p A) y, rfl, ?_, ?_, private_calls k ok p c y, solver_kind k p⟩ <;> rw [solver_run]
  exacts [challenges k p _ y, @Linking.Solver.calls_of_counts Linking.counts G k α mute A n M p y ok c]
end MoulinHelped.Adaptive.OnBytes.Solvers
