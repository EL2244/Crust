import Gyre.Async.Statement.Game.Values
import Gyre.Async.Statement.Model.Knowledge
import Gyre.Async.Statement.Model.Lagrange
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]

theorem truePt_strm (c : Ctx Fq (V L) ℕ) (S : Sid ℕ (V L) → ℕ → ℕ → ℕ → V L → Use → V L) {s : Sid ℕ (V L)} {i : ℕ}
    (hS : ∀ b l key u, S s b i l key u = c.strm s b i l key u) (x : ℕ) :
    ({ c with strm := S } : Ctx Fq (V L) ℕ).truePt s x i = c.truePt s x i := by
  have h1 : ({ c with strm := S } : Ctx Fq (V L) ℕ).ptFrom s i = c.ptFrom s i := by
    funext H l key item v
    simp only [Ctx.ptFrom, Ctx.stream, hS]
    rfl
  have h2 : ({ c with strm := S } : Ctx Fq (V L) ℕ).pass s i = c.pass s i := by
    funext H l key item
    have h3 : ({ c with strm := S } : Ctx Fq (V L) ℕ).agree s i = c.agree s i := by
      funext H l k
      simp only [Ctx.agree, Ctx.stream, hS]
      rfl
    unfold Ctx.pass Ctx.totalOk
    rw [h1, h3]
    rfl
  funext H v
  simp only [Ctx.truePt, Ctx.passers, Ctx.rebuilds, Ctx.boundPt, h1, h2]
  rfl
theorem poly_eq {g g' : ℕ → V L} {S : List ℕ} {f : ℕ} (hnd : S.Nodup) (hN : ∀ l ∈ S, l ≤ (nodes : Nodes Fq).N)
    (hl : f < S.length) (hg : IsPoly Fq f g) (hg' : IsPoly Fq f g') (h : ∀ l ∈ S, g l = g' l) : g = g' := by
  rw [← Hiding.interp_eq nodes hnd hN hl hg fun _ _ => rfl, ← Hiding.interp_eq nodes hnd hN hl hg' fun _ _ => rfl]
  exact interp_congr nodes h
theorem wires_strm (c : Ctx Fq (V L) ℕ) (S : Sid ℕ (V L) → ℕ → ℕ → ℕ → V L → Use → V L) :
    ({ c with strm := S } : Ctx Fq (V L) ℕ).wires = c.wires := by
  funext F s pub pt w
  have e : ({ c with strm := S } : Ctx Fq (V L) ℕ).shapes = c.shapes := rfl
  simp only [Ctx.wires, e]
  unfold Ctx.wire
  rfl
end Gyre.Async.Base
