import Gyre.Async.Witness.Keys.Val
/-! # The steps before Give have values -/
namespace Gyre.Async.Game.Wit
open Gyre.Async.Base.Wit Gyre.Async.Base Gyre.Async.Wit48

/-- In the witness's setting and for some session of key generation, on all wires, both steps that Give reads have values in the relation. -/
theorem preOn_built [Pick] : ∃ s : Sid ℕ U, s.hd.kind = .keygen ∧ ∀ η x, ∃ vals : List (Step × List U),
    vals.map (·.1) = ctx.circ.reads s η .give ∧ vals.length = 2 ∧ ∀ y ∈ vals, ctx.PreOn s η x y.1 y.2 := by
  refine ⟨⟨⟨0, .keygen, JoinRun.r4, 0, 0, []⟩, []⟩, rfl, ?_⟩
  generalize e : (⟨⟨0, .keygen, JoinRun.r4, 0, 0, []⟩, []⟩ : Sid ℕ U) = s
  have hk : s.hd.kind = .keygen := e ▸ rfl
  have hs : s.hd.kind ≠ .sign := by simp [hk]
  intro η x
  have a : ctx.PreOn s η x (.pre 0) _ := .pre (vals := []) (by rw [ctx_circ, reads_eq, if_neg hs, nsteps_keygen _ hk]; rfl) (by simp) rfl
  have b : ctx.PreOn s η x (.pre 1) _ := .pre (vals := [(.pre 0, _)]) (by rw [ctx_circ, reads_eq, if_neg hs, nsteps_keygen _ hk]; rfl)
    (List.forall_mem_singleton.2 a) rfl
  exact ⟨[(.pre 0, _), (.pre 1, _)], by rw [ctx_circ, reads_eq, if_neg hs, nsteps_keygen _ hk]; rfl, rfl,
    List.forall_mem_cons.2 ⟨a, List.forall_mem_singleton.2 b⟩⟩

end Gyre.Async.Game.Wit
