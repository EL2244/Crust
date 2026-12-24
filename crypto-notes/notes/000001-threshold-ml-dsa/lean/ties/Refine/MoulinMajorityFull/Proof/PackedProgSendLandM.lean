import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import Rust.MoulinMajorityFull.Funs.PackedProgram
import MoulinMajority.Proof.Packed.SizeForms
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

def partW (v : List field.Fp) (at' count : ℕ) : List field.Fp :=
  if v = [] then List.replicate count field.Fp.ZERO else (v.drop at').take count
abbrev LSt := List (ℕ × List field.Fp) × List (ℕ × List field.Fp) × ℕ × ℕ × ℕ × ℕ × List field.Fp ×
  List (packed.program.Ends × ℕ × ℕ × ℕ)
def lstep (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (st : LSt) (i : ℕ)
    (x : ℕ × ℕ × packed.program.Ends) : LSt :=
  let (cl, rd, s, w, c, tot, vals, lat) := st
  let (pl, n, e) := x
  let rd' := if i < rds.length then rd ++ [(pl, rds.getD i [])] else rd
  match e with
  | .Roots => (cl, rd', s + 2 * n, w, c, tot + n, vals ++ partW toS s n, lat ++ [(.Roots, s + n, n, i)])
  | .Receives => (cl, rd', s + n, w, c, tot + n, vals ++ partW toS s n, lat ++ [(.Receives, s, n, i)])
  | .Mixed m => (cl, rd', s + n, w, c, tot + n, vals ++ partW toS s n, lat ++ [(.Mixed m, s, n, i)])
  | .Bits => (cl ++ [(pl, (clr.drop c).take (k * n))], rd', s, w, c + k * n, tot + n,
      vals ++ List.replicate n field.Fp.ZERO, lat ++ [(.Bits, c, k * n, i)])
  | .Kept q => (cl, rd', s, w + k * n, c, tot + n, vals ++ List.replicate n field.Fp.ZERO, lat ++ [(.Kept q, w, k * n, i)])
  | .Clear q => (cl, rd', s, w, c + k * n, tot + n, vals ++ List.replicate n field.Fp.ZERO, lat ++ [(.Clear q, c, k * n, i)])
def lfold (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (st0 : LSt)
    (F : List (ℕ × ℕ × packed.program.Ends)) : ℕ → LSt
  | 0 => st0
  | j + 1 => lstep k toS clr rds (lfold k toS clr rds st0 F j) j (F.getD j (0, 0, .Receives))

theorem fp_to_vec (s : Slice field.Fp) : alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec field.Fp.Insts.CoreCloneClone s fun x _ => rfl)
  rw [e]; exact (spec_ok _).2 rfl
theorem part_spec (v : Slice field.Fp) (at' count : Usize) (h : v.val ≠ [] → at'.val + count.val ≤ v.val.length) :
    packed.program.part v at' count ⦃ r => (r : alloc.vec.Vec field.Fp).val = partW v.val at'.val count.val ⦄ := by
  unfold packed.program.part
  step*
  · rfl
  · simp_all [partW, Slice.length]
  · intro x _; rfl
  · simp_all [partW, List.slice, Slice.length]
    first | assumption | (simp [alloc.vec.Vec.val] at *; assumption) | rfl

theorem partW_len (v : List field.Fp) (a n : ℕ) : (partW v a n).length ≤ n := by
  unfold partW; split <;> simp
theorem lstep_lens (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (st : LSt) (i : ℕ)
    (x : ℕ × ℕ × packed.program.Ends) :
    (lstep k toS clr rds st i x).2.2.2.2.2.2.1.length ≤ st.2.2.2.2.2.2.1.length + x.2.1 ∧
    (lstep k toS clr rds st i x).2.2.2.2.2.1 = st.2.2.2.2.2.1 + x.2.1 ∧
    (lstep k toS clr rds st i x).2.2.2.2.2.2.2.length = st.2.2.2.2.2.2.2.length + 1 := by
  obtain ⟨cl, rd, s, w, c, tot, vals, lat⟩ := st
  obtain ⟨pl, n, e⟩ := x
  have := partW_len toS s n
  cases e <;> simp [lstep] <;> omega
theorem lfold_lens (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (cl rd : List (ℕ × List field.Fp))
    (F : List (ℕ × ℕ × packed.program.Ends)) (j : ℕ) :
    (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j).2.2.2.2.2.2.1.length ≤
      (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j).2.2.2.2.2.1 ∧
    (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j).2.2.2.2.2.2.2.length = j := by
  induction j with
  | zero => simp [lfold]
  | succ j ih =>
    have := lstep_lens k toS clr rds (lfold k toS clr rds (cl, rd, 0, 0, 0, 0, [], []) F j) j (F.getD j (0, 0, .Receives))
    simp only [lfold]
    omega

theorem fp_vec_clone' (v : alloc.vec.Vec field.Fp) :
    alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := field.Fp.Insts.CoreCloneClone.clone) (s := v.slice)
    fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem reads_push_spec (reads : Slice (alloc.vec.Vec field.Fp)) (rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp))
    (i pl : Usize) (hb : rdV.val.length < Usize.max) :
    (if i < Slice.len reads then do
        let v4 ← Slice.index_usize reads i
        let v5 ← alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone v4
        alloc.vec.Vec.push rdV (pl, v5)
      else ok rdV) ⦃ r => r.val.map (fun e => (e.1.val, e.2.val)) = rdV.val.map (fun e => (e.1.val, e.2.val)) ++
        (if i.val < reads.val.length then [(pl.val, (reads.val.getD i.val (alloc.vec.Vec.new _)).val)] else []) ⦄ := by
  by_cases h : i.val < reads.val.length
  · have h' : i < Slice.len reads := by show i.val < (Slice.len reads).val; simpa using h
    rw [if_pos h']
    step as ⟨v4, hv4⟩
    rw [fp_vec_clone']
    simp only [bind_tc_ok]
    step as ⟨r, hr⟩
    rw [hr, if_pos h, List.getD_eq_getElem _ _ h, ← hv4]
    simp
  · have h' : ¬ i < Slice.len reads := by show ¬ i.val < (Slice.len reads).val; simpa using h
    rw [if_neg h']
    simp [h]

def sendOf (fl : List (Usize × packed.reveal.Reveal × packed.program.Ends)) : List (ℕ × ℕ × packed.program.Ends) :=
  fl.map fun x => (x.1.val, x.2.1.covers.val.length, x.2.2)
def LStepOk (k : ℕ) (toS clr : List field.Fp) (rds : List (List field.Fp)) (st0 : LSt)
    (F : List (ℕ × ℕ × packed.program.Ends)) (j : ℕ) : Prop :=
  let st := lfold k toS clr rds st0 F j
  let st' := lfold k toS clr rds st0 F (j + 1)
  let x := F.getD j (0, 0, .Receives)
  ((x.2.2 = .Roots ∨ x.2.2 = .Receives ∨ ∃ m, x.2.2 = .Mixed m) → toS ≠ [] → st.2.2.1 + x.2.1 ≤ toS.length) ∧
  (x.2.2 = .Bits → st.2.2.2.2.1 + k * x.2.1 ≤ clr.length) ∧
  st'.2.2.1 < Usize.max ∧ st'.2.2.2.1 < Usize.max ∧ st'.2.2.2.2.1 < Usize.max ∧ st'.2.2.2.2.2.1 < Usize.max ∧
  st'.1.length < Usize.max ∧ st'.2.1.length < Usize.max ∧ k * x.2.1 < Usize.max

end Refine.MoulinMajorityFull.Packed
