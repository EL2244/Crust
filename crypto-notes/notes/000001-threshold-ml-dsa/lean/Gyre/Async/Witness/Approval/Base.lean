import Gyre.Async.Proof.Approval
import Gyre.Async.Witness.Approval.Spec
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Approval
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {u : Public} {c : Ctx Fq (V L) ℕ}

theorem reach_moves {τ ς} : ∀ (acts : List (Act ℕ (V L))) {σ σ' : State ℕ (V L)}, c.Reachable .none σ →
    acts.foldlM (fun σ a => p.move τ ς (c.step .none) a σ) σ = some σ' → c.Reachable .none σ'
  | [], _, _, h, e => by cases e; exact h
  | a :: acts, σ, _, h, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨σ₁, e₁, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨a', -, e₁⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 e₁).1
    exact reach_moves acts (h.tail ⟨a', e₁⟩) e
theorem some_unapproved (σ : State ℕ (V L)) (k : Key) : ∃ msg, ¬ Approved p u c σ k msg := by
  let l : List Bytes := σ.procs.flatMap (·.mem.filterMap fun | .ok (.msg _ m) => some (p.enc m) | _ => none)
  obtain ⟨msg, h⟩ := Infinite.exists_notMem_finset l.toFinset
  refine ⟨msg, fun ⟨s, _, m, _, hn, _, _, _, x, hx, _, _, key, _, hm⟩ => h (List.mem_toFinset.2 ?_)⟩
  exact List.mem_flatMap.2 ⟨x, hx, List.mem_filterMap.2 ⟨_, hm, congrArg some hn.2.2⟩⟩

theorem bothSides : BothSides := by
  obtain ⟨p, u, τ, υ, ς, π, H, acts, σ, ok, -, -, -, run, s, j, m, z, -, -, -, -, y, hy, hm, -⟩ := Coupling.reaches_holds
  have hσ := reach_moves acts Relation.ReflTransGen.refl run
  exact ⟨p, u, τ, υ, π, H, σ, ok, hσ, y, hy, ⟨_, backed_of_given hσ hy hm⟩, some_unapproved σ y.1⟩
end Gyre.Async.Approval
