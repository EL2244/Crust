import Gyre.Async.Proof.Keys.Trial
open Common
noncomputable section
namespace Gyre.Async.Game
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L] (c : Ctx Fq (V L) ℕ) (s : Sd L) (η : Shape)
  (vals : List (Step × List (V L))) (x y d : Wire → V L) (a : Fq)

theorem chunk_moved (k j : ℕ) : c.newChunk s η vals (x + a • d) k j +
    a • (c.newChunk s η vals y k j - c.newChunk s η vals (y + d) k j) = c.newChunk s η vals x k j := by
  have h := com_moved { c with b1 := .id, b2 := 0 } s η vals x y d a k j
  simp only [Ctx.com, LinearMap.id_apply, LinearMap.zero_apply, zero_add, Prod.ext_iff] at h
  exact Prod.ext h.2 h.1
def halves (w : Vec 6 Fq) : V L × V L := (vec fun i : Fin 256 => nth w i, vec fun i : Fin 1280 => nth w (256 + i))
theorem vec_zero {n : ℕ} (v : Fin n → Fq) (i : Fin 3584) (h : n ≤ i.1) : (vec v : V L) i = 0 := by
  simp [vec, nth, Nat.not_lt.2 h]
theorem forms_moved {ι : Type} (φs : List (Form Fq (V L) ι)) (x y d : ι → V L) (w : ℕ → V L)
    (h : ∀ v (hv : v < φs.length), w v = φs[v].ev y) :
    ((φs.zipIdx.map fun (φ, v) => (⟨φ.lin, φ.cst + a • (w v - φ.ev (y + d))⟩ : Form Fq (V L) ι)).map fun φ =>
      φ.ev (x + a • d)) = φs.map fun φ => φ.ev x := by
  refine List.ext_getElem (by simp) fun v h1 _ => ?_
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add, h v (by simpa using h1), Form.ev, map_add, map_smul]
  module
end Gyre.Async.Game
