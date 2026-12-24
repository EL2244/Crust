import Refine.GlazeLasting.Statement.Code
import Refine.GlazeLasting.Proof.Use.Arith
/-! # The laws of the code of rows as steps, and facts on readings -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical

section
variable [L : Code.Laws]
@[step] theorem Code.erase_spec : type_of% (@Code.Laws.erase L) := @Code.Laws.erase L
@[step] theorem Code.row_spec : type_of% (@Code.Laws.row L) := @Code.Laws.row L
@[step] theorem Code.encode_spec : type_of% (@Code.Laws.encode L) := @Code.Laws.encode L
@[step] theorem Code.dot_spec : type_of% (@Code.Laws.dot L) := @Code.Laws.dot L
@[step] theorem Code.grouped_spec : type_of% (@Code.Laws.grouped L) := @Code.Laws.grouped L
@[step] theorem Code.dots_spec : type_of% (@Code.Laws.dots L) := @Code.Laws.dots L
@[step] theorem Code.extend_spec : type_of% (@Code.Laws.extend L) := @Code.Laws.extend L
@[step] theorem Code.total_spec : type_of% (@Code.Laws.total L) := @Code.Laws.total L
@[step] theorem Code.complete_spec : type_of% (@Code.Laws.complete L) := @Code.Laws.complete L
end

theorem IsCols.get {a v} (h : IsCols a v) (c : Fin 31) : IsZ a.val[c.val]! (v c) := by
  have := AreZ.get! h (i := c.val) (by have := a.property; have := c.2; simp_all)
  rwa [getElem!_pos (List.ofFn v) c.val (by simp), List.getElem_ofFn] at this
theorem IsCols.get' {a v} (h : IsCols a v) {c : ℕ} (hc : c < 31) : IsZ a.val[c]! (v ⟨c, hc⟩) := h.get ⟨c, hc⟩
theorem IsCols.of_get {a : Std.Array zq.Zq 31#usize} {v : Cols} (h : ∀ c : Fin 31, IsZ a.val[c.val]! (v c)) : IsCols a v := by
  have l : a.val.length = 31 := by simpa using a.property
  refine AreZ.of_get (by simp [l]) fun i hi => ?_
  rw [getElem!_pos (List.ofFn v) i (by simp; omega), List.getElem_ofFn]
  exact h ⟨i, by omega⟩
theorem IsCols.congr {a u v} (h : IsCols a u) (e : u = v) : IsCols a v := e ▸ h
theorem IsTable.congr {t U V} (h : IsTable t U) (e : U = V) : IsTable t V := e ▸ h
@[simp] theorem Code.encode_length (v : List ZQ) : (Code.encode v).length = (v.length + 11) / 12 := by simp [Code.encode]
end Refine.GlazeLasting
