import Rust.Pingo.Funs
import Refine.Pingo.Proof.Steering.Shape
import Refine.Pingo.Proof.Base
import Refine.Glaze.Proof.Game.Steer
/-! # The table of steering -/
noncomputable section
namespace Refine.Pingo.St
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow Finset
open Common (Bytes Fq q)
open _root_.JointTest (Rules bestOffset largest offsetVec)
open Refine.Glaze.Steer (Has Upto u32 row_set rows_spec)
open Refine.Glaze.Play (key65 Cols)
open Refine.Glaze.Steering (phase coarse turn sign grid)
open Refine.Mldsa (Poly read_spec set_get)
open Refine.Glaze.Ans (get_set q_eq)
open Ch
abbrev Pub := Common.KeyOnly.Public
/-- Coefficient x of the entry of the matrix in row r and column s. -/
def col (k : Pub) (s r x : ℕ) : ℤ := if h : r < 6 ∧ s < 5 ∧ x < 256 then (k.1.2 ⟨r, h.1⟩ ⟨s, h.2.1⟩ ⟨x, h.2.2⟩).val else 0
theorem cols (k : Pub) : Cols k (col k) := fun r s x => dif_pos ⟨r.2, s.2, x.2⟩
theorem col_range (k s r x) : 0 ≤ col k s r x ∧ col k s r x < q := by
  unfold col; split
  · exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · decide
theorem row_place (v) (x : Place6) : row v (x.val / 256) (x.val % 256) = v x := by
  rw [row, dif_pos (by omega)]; exact congrArg v (Fin.ext (by dsimp only; omega))
def reach (dev : ℕ) : ℕ := (dev ^ 2 + 49 * 2 ^ 26 / 12).sqrt * 24 / 10 * 2 ^ 16 / q / 16

/-- The table T holds the key k and the deviation dev. -/
structure TableIs (T : steer.Table) (k : Pub) (dev : ℕ) : Prop where
  lens : T.first.length = 6 ∧ T.second.length = 6
  cols : ∀ s < 2, Has u32 (T.columns.val[s]!).val 6 (col k s)
  first : ∀ r < 6, ∀ n < 768, (((T.first.val[r]!).val[n]!).val : ℤ) = coarse (-ext (fun i => phase (col k 0 r i)) n)
  second : ∀ r < 6, ∀ n < 512, (((T.second.val[r]!).val[n]!).val : ℤ) = ext (fun i => phase (col k 1 r i)) n % 2 ^ 16
  near : T.near.val = reach dev ∧ reach dev ≤ 61
  rows : LowRows T (Common.low k.2) dev
theorem K_eq : params.K = ok 6#usize := by
  simp only [params.K, params.FORMAT, glaze.params.Format.k, glaze.params.Format.set, mldsa.params.Set.params, bind_tc_ok]
variable {T : Type} [Inhabited T] {N : Usize}
/-- One write into row r. -/
def poked (v : List (Std.Array T N)) (r : ℕ) (i : Usize) (x : T) : List (Std.Array T N) := v.set r ((v[r]!).set i x)
theorem poked_length (v : List (Std.Array T N)) (r i x) : (poked v r i x).length = v.length := List.length_set
theorem poked_get (v : List (Std.Array T N)) {r : ℕ} {i : Usize} (x) (hr : r < v.length) (hi : i.val < N.val) (r' n : ℕ) :
    ((poked v r i x)[r']!).val[n]! = if r' = r ∧ n = i.val then x else (v[r']!).val[n]! := by
  rw [poked, get_set _ _ _ _ hr]
  by_cases c : r' = r
  · rw [if_pos c, set_get _ _ _ _ hi, c]; simp
  · rw [if_neg c, if_neg (fun h => c h.1)]
theorem poke_vec (v : alloc.vec.Vec (Std.Array T N)) (r : Usize) (hr : r.val < v.val.length) : ∃ back,
    alloc.vec.Vec.index_mut_usize v r = ok (v.val[r.val]!, back) ∧
    ∀ (i : Usize) x, (back ((v.val[r.val]!).set i x)).val = poked v.val r.val i x := by
  have : alloc.vec.Vec.index_mut_usize v r ⦃ a back => a = v.val[r.val]! ∧ back = v.set r ⦄ := by
    step as ⟨a, back, ea, eb⟩
    exact ⟨by rw [ea, getElem!_pos], eb⟩
  obtain ⟨⟨a, back⟩, e, rfl, rfl⟩ := spec_imp_exists this
  exact ⟨_, e, fun i x => alloc.vec.Vec.set_val_eq ..⟩
theorem poke_arr {M : Usize} (v : Std.Array (Std.Array T N) M) (r : Usize) (hr : r.val < M.val) : ∃ back,
    Array.index_mut_usize v r = ok (v.val[r.val]!, back) ∧ ∀ (i : Usize) x, (back ((v.val[r.val]!).set i x)).val = poked v.val r.val i x := by
  have : Array.index_mut_usize v r ⦃ a back => a = v.val[r.val]! ∧ back = v.set r ⦄ := by
    step as ⟨a, back, ea, eb⟩
    exact ⟨by rw [ea, getElem!_pos], eb⟩
  obtain ⟨⟨a, back⟩, e, rfl, rfl⟩ := spec_imp_exists this
  exact ⟨_, e, fun i x => Array.set_val_eq ..⟩
omit [Inhabited T] in
theorem upd (a : Std.Array T N) (i : Usize) (x : T) (h : i.val < N.val) : Array.update a i x = ok (a.set i x) := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists (Array.update_spec a i x (by simpa using h)); exact e
theorem rd (a : Std.Array T N) (i : Usize) (h : i.val < N.val) : Array.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists (read_spec a i h); exact e
theorem rdv (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val]! := by
  have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ a => a = v.val[i.val]! ⦄ := by
    step as ⟨a, ea⟩; rw [ea, getElem!_pos]
  obtain ⟨r, e, rfl⟩ := spec_imp_exists this; exact e
theorem rds (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val]! := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists (Glaze.Steer.slice_read v i h); exact e
theorem plus (a b : Usize) (h : a.val + b.val < 2 ^ 32) : ∃ c : Usize, a + b = ok c ∧ c.val = a.val + b.val :=
  spec_imp_exists (Usize.add_spec (by have := usize_big; omega))
theorem minus (a b : Usize) (h : b.val ≤ a.val) : ∃ c : Usize, a - b = ok c ∧ c.val = a.val - b.val := by
  obtain ⟨c, e, h1, -⟩ := spec_imp_exists (Usize.sub_spec h); exact ⟨c, e, h1⟩
theorem times (a b : Usize) (h : a.val * b.val < 2 ^ 32) : ∃ c : Usize, a * b = ok c ∧ c.val = a.val * b.val :=
  spec_imp_exists (Usize.mul_spec (by have := usize_big; omega))
theorem phase_spec (x : U32) : steer.phase x ⦃ r => (r.val : ℤ) = phase x.val ⦄ := by
  have hx := x.hBounds
  simp only [UScalarTy.numBits] at hx
  have hQ : steer.Q = ok 8380417#u64 := by simp [steer.Q, mldsa.ring.Q]; rfl
  unfold steer.phase
  simp only [hQ, lift, bind_tc_ok]
  have c : (UScalar.cast .U64 x).val = x.val := by scalar_tac
  generalize UScalar.cast .U64 x = y at c
  step as ⟨i, ei⟩
  have ei' : i.val = x.val * 2 ^ 16 := by rw [ei, c, Nat.shiftLeft_eq]; simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [UScalar.cast_val_eq, phase, q_eq, e3, e2, ei', e1]
  simp only [UScalarTy.numBits]
  push_cast; rfl
theorem coarse_word (v : U16) : steer.coarse v ⦃ r => (r.val : ℤ) = coarse v.val ⦄ := Glaze.Steer.Tab.coarse_word v

end Refine.Pingo.St
