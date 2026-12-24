import Gyre.Async.Proof.Signing.Run
open Common
noncomputable section
namespace Gyre.Async.Fallback
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical Gyre.Async.Dealing
variable {L : Type} [Field L] [Algebra Fq L]
variable {σ σf : State ℕ (V L)} {x : Proc ℕ (V L)}

omit [Field L] [Algebra Fq L] in
theorem Below.dealtBy (hb : Below σ σf) {s i ks H} (h : DealtBy σ s i ks H) : DealtBy σf s i ks H := by
  obtain ⟨x, hx, ⟨sh, h1⟩, h2⟩ := h
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨x', hx', -, hm⟩ := hb n x hn
  exact ⟨x', List.mem_of_getElem? hx', ⟨sh, hm _ h1⟩, hm _ h2⟩
end Gyre.Async.Fallback
