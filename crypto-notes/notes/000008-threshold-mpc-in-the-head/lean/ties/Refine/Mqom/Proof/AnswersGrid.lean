import Refine.Mqom.Proof.Equations
import Refine.Mqom.Proof.Pairs
/-! A table with one row for each repetition, which is filled column by column -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

theorem Words.cast {l n n'} {g : Nat → L P} (h : Words l n g) (e : n = n') : Words l n' g := e ▸ h
theorem lanes_one {l} {v : Vector (L P) P.n} : Lanes l 1 (fun _ => v) ↔ Words l 64 (v.getD · 0) := by simp [Lanes]
theorem getD_lt {α : Type} {n i : Nat} (v : Vector α n) (a : α) (h : i < n) : v.getD i a = v[i] := by
  simp [Vector.getD, h]

/-- The columns before `i` and the first `e` entries of column `i` are those of `Z`. -/
def Filled (l : List U16) (Z : Nat → Vector (L P) P.m) (i e : Nat) : Prop := l.length = P.tau * P.m ∧
  ∀ e' < P.tau, ∀ j : Fin P.m, j < i ∨ j = i ∧ e' < e → l[e' * P.m + j]! = word (Z e')[j]

variable {l : List U16} {Z : Nat → Vector (L P) P.m} {i e : Nat}

theorem cell_le (he : e < P.tau) : (e + 1) * P.m ≤ P.tau * P.m := Nat.mul_le_mul_right _ he
theorem cell_lt (he : e < P.tau) (hi : i < P.m) : e * P.m + i < P.tau * P.m := by
  have := cell_le he; rw [Nat.add_mul] at this; omega

theorem Filled.start (h : l.length = P.tau * P.m) : Filled l Z 0 0 := ⟨h, fun _ _ _ h => by omega⟩
theorem Filled.next (h : Filled l Z i P.tau) : Filled l Z (i + 1) 0 := ⟨h.1, fun e he j hj => h.2 e he j (by omega)⟩
theorem Filled.set (h : Filled l Z i e) (he : e < P.tau) (hi : i < P.m) :
    Filled (l.set (e * P.m + i) (word (Z e)[i])) Z i (e + 1) := by
  refine ⟨by simp [h.1], fun e' he' j hj => ?_⟩
  by_cases c : j = i ∧ e' = e
  · obtain ⟨rfl, rfl⟩ := c
    simp [h.1, cell_lt he hi]
  · have : e * P.m + i ≠ e' * P.m + j := fun q => by
      have hj : i = j := by simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt j.isLt] using congrArg (· % P.m) q
      exact c ⟨hj.symm, (Nat.eq_of_mul_eq_mul_right (m := P.m) (by omega) (by omega))⟩
    rw [← h.2 e' he' j (by omega)]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne this]
theorem Filled.row (h : Filled l Z P.m 0) (he : e < P.tau) :
    Words (l.slice (e * P.m) ((e + 1) * P.m)) P.m ((Z e).getD · 0) := by
  have := cell_le he
  have hl := h.1
  rw [Nat.add_mul] at *
  refine .intro (by simp [List.slice]; omega) fun j hj => ?_
  rw [getD_lt _ _ hj, ← Fin.getElem_fin (Z e) ⟨j, hj⟩, ← h.2 e he ⟨j, hj⟩ (.inl hj)]
  simp [List.slice, List.getElem!_eq_getElem?_getD, hj]

theorem elem_pack' {n k : Nat} (v : Vector (L P) n) (hk : n * P.b = k) (c : Fin n) : elem (pack v k) c = v[c] := by
  apply L.ext; apply bv_ext; intro i hi
  have h1 : P.b * c + i < k := by
    have : P.b * (c + 1) ≤ P.b * n := Nat.mul_le_mul_left _ c.isLt
    rw [Nat.mul_comm _ n, hk, Nat.mul_add] at this; omega
  simp only [elem, pack, BitVec.getLsbD_extractLsb', getLsbD_bvOfFn, hi, h1, decide_true, Bool.true_and,
    Nat.mul_add_div b_pos, Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.add_zero]
  simp [Vector.getD]

theorem Words.deref {v : alloc.vec.Vec U16} {n} {g : Nat → L P} (h : Words v.val n g) : Words v.deref.val n g :=
  deref_val v ▸ h
theorem Lanes.deref {v : alloc.vec.Vec U16} {n} {g : Nat → Vector (L P) P.n} (h : Lanes v.val n g) : Lanes v.deref.val n g :=
  Words.deref h
theorem vec_word {v : alloc.vec.Vec U16} {n} {g : Nat → L P} (h : Words v.val n g) (i : Usize) (hi : i.val < n) :
    v.index_usize i ⦃ x => x = word (g i.val) ⦄ := by
  have := h.length
  step*
  simp [*, h.getElem]
theorem slice_word {v : Slice U16} {n} {g : Nat → L P} (h : Words v.val n g) (i : Usize) (hi : i.val < n) :
    v.index_usize i ⦃ x => x = word (g i.val) ⦄ := by
  have := h.length
  step*
  simp [*, h.getElem]
theorem xor_word (a b : L P) : Std.lift (word a ^^^ word b) ⦃ x => x = word (a + b) ⦄ := by simp [Std.lift, word_add]

/-- Row `e` of a full table. -/
theorem row_spec {z : alloc.vec.Vec U16} (h : Filled z.val Z P.m 0) (he : e < P.tau) (a b : Usize) (ha : a.val = e * P.m)
    (hb : b.val = (e + 1) * P.m) : z.index (core.slice.index.SliceIndexRangeUsizeSlice U16) ⟨a, b⟩ ⦃ s =>
      Words s.val P.m ((Z e).getD · 0) ⦄ := by
  have := cell_le he
  have := h.1
  have : a.val ≤ b.val := by rw [ha, hb]; exact Nat.mul_le_mul_right _ (by omega)
  step*
  rw [s_post, ha, hb]; exact h.row he

def EquationsOf (l : alloc.vec.Vec equations.Equation) (eqs : Equations P) : Prop :=
  l.val.length = P.m ∧ ∀ i (hi : i < l.val.length) (hi' : i < P.m), EquationOf l.val[i] eqs[i]

theorem equation_spec {l} {eqs : Equations P} (h : EquationsOf l eqs) (i : Usize) (hi : i.val < P.m) :
    l.index_usize i ⦃ q => EquationOf q eqs[i.val] ⦄ := by
  have := h.1
  step*
  rw [q_post]; exact h.2 ..

end Refine.Mqom
