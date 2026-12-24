import Gyre.Async.Proof.Signing.From
import Gyre.Async.Statement.Game.Values
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Fallback
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L] {σ : State ℕ (V L)}
variable {s : Sid ℕ (V L)} {D : Stmts ℕ (V L)} {k j : ℕ}

theorem counted_key' {c : Ctx Fq (V L) ℕ} (hG : c.Good) (hR : c.From .none σ) {D : Stmts ℕ (V L)} (h : σ.Had (.held (.deal s 1 D)))
    {i l : ℕ} (hi : i ∈ (Ctx.counted .none s 1 D).map (·.1)) (hh : c.honest s i = true) (hl : l ∈ s.members) (hil : l ≠ i) :
    ∃ x ∈ σ.procs, ∃ ks H sh, .joined s i sh ∈ x.mem ∧ .dealt s ks H ∈ x.mem ∧
      c.trueKey .none s D i l = (Ctx.keyOf ks l).headD 0 ∧ (Ctx.counted .none s 1 D).lookup i = some H := by
  obtain ⟨x, hx, k⟩ := h
  have hI := Dealing.inv_reachF hG hR
  obtain ⟨hd, hr⟩ := hI.facts x hx _ k s 1 D rfl
  cases e : (Ctx.counted .none s 1 D).lookup i with
  | none =>
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hi
    simpa using List.lookup_eq_none_iff.1 e d hd'
  | some H =>
    obtain ⟨m1, m2⟩ := Dealing.counted_mem (Values.mem_of_lookup e)
    obtain ⟨z, hz, ks, sh, h1, h2⟩ := Dealing.counted_dealt hI hd hr (Dealing.members_bounds m1).1 m2 hh
    refine ⟨z, hz, ks, H, sh, h1, h2, ?_, rfl⟩
    rw [Ctx.trueKey, e, ((c.always_keysBoundF hG σ hR z hz s i sh h1).2.1 ks H h2 l hl hil).2]
    rfl
end Gyre.Async.Fallback
