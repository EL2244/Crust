import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import Rust.MoulinMajorityFull.Types.PackedProgram
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}
  {c : packed.program.Packed}

def namedCovers (c : packed.program.Packed) : List ℕ := c.named.val.flatMap fun e => e.2.1.covers.val.map (·.val)
def hiddenWires (t : MoulinMajority.Task G) (xs : List ℕ) : List ℕ :=
  (List.range (t.slots * xs.length)).map fun y =>
    (count t true).1 - rest t true + tieAt t (xs.getD (y / t.slots) 0 - Packed.width t * mixing t) (y % t.slots)
def maskWires (t : MoulinMajority.Task G) (xs : List ℕ) : List ℕ := xs.map fun x => (count t false).1 - rest t false + x
structure Same (c c' : packed.program.Packed) : Prop where
  layout : c'.layout = c.layout
  summed : c'.summed = c.summed
  next : c'.next = c.next
  reads : c'.reads = c.reads
  shows : c'.reveals = c.reveals
  outputs : c'.outputs = c.outputs
def NamesOne (c c' : packed.program.Packed) (p : ℕ) (κ : packed.reveal.Kind) (xs : List ℕ) : Prop :=
  (c'.named.val.map fun e => (e.1.val, e.2.1.kind, e.2.1.covers.val.map (·.val))) =
    (c.named.val.map fun e => (e.1.val, e.2.1.kind, e.2.1.covers.val.map (·.val))) ++ [(p, κ, xs)] ∧
  c.named.val <+: c'.named.val
def AddsRecord (c c' : packed.program.Packed) (len : ℕ) : Prop :=
  ∃ r, c'.wide.claims.val = c.wide.claims.val ++ [r] ∧ r.len.val = len ∧ c'.wide.received = c.wide.received

def findBody (l : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)) (place : Usize) (i : Usize) :
    Result (ControlFlow Usize (alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp) × Usize)) := do
  let i1 := alloc.vec.Vec.len l
  if i < i1
  then
    let (i2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × alloc.vec.Vec field.Fp)) l i
    if i2 != place
    then let i3 ← i + 1#usize
         ok (ControlFlow.cont i3)
    else ok (ControlFlow.done (l, i))
  else ok (ControlFlow.done (l, i))
theorem find_spec (l : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)) (place : Usize) :
    loop (findBody l place) 0#usize ⦃ r => r.1 = l ∧ r.2.val ≤ l.val.length ∧
      (∀ j < r.2.val, (l.val[j]?.map (·.1)) ≠ some place) ∧
      (r.2.val < l.val.length → (l.val[r.2.val]?.map (·.1)) = some place) ⦄ := by
  refine loop.spec_decr_nat (fun i => l.val.length - i.val)
    (fun i => i.val ≤ l.val.length ∧ ∀ j < i.val, (l.val[j]?.map (·.1)) ≠ some place) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro i ⟨hi, hj⟩
  unfold findBody
  have hlen : l.val.length ≤ Usize.max := by scalar_tac
  by_cases hlt : i.val < l.val.length
  · have hlt' : i < alloc.vec.Vec.len l := by show i.val < (alloc.vec.Vec.len l).val; simpa using hlt
    simp only [hlt', if_true]
    step*
    · refine ⟨by omega, fun j hj' => ?_, by omega⟩
      by_cases ej : j < i.val
      · exact hj j ej
      · have ejv : j = i.val := by omega
        subst ejv
        rw [List.getElem?_eq_getElem hlt, ← i2_post]
        intro hh
        simp only [Option.map_some, Option.some.injEq] at hh
        simp_all
    · refine ⟨hi, hj, fun _ => ?_⟩
      rw [List.getElem?_eq_getElem hlt, ← i2_post]
      have e1 : i2 = place := UScalar.eq_of_val_eq (by simp_all)
      simp [e1]
  · have hlt' : ¬ i < alloc.vec.Vec.len l := by show ¬ i.val < (alloc.vec.Vec.len l).val; simpa using hlt
    simp only [hlt', if_false]
    simp only [spec_ok]
    exact ⟨by simp, hi, hj, fun h' => absurd h' hlt⟩

theorem fp_vec_clone (v : alloc.vec.Vec field.Fp) :
    alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := field.Fp.Insts.CoreCloneClone.clone) (s := v.slice)
    fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]

theorem and_pow_ne_zero (b k : ℕ) : b &&& 2 ^ k ≠ 0 ↔ b.testBit k = true := by
  constructor
  · intro e
    by_contra hb
    apply e
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases e' : k = j
    · subst e'; simpa using hb
    · simp [e']
  · intro hb e
    have := congrArg (fun x => x.testBit k) e
    simp [Nat.testBit_and, hb] at this
theorem and_val64 (x y : U64) : (x &&& y).val = x.val &&& y.val := by
  show (x &&& y).bv.toNat = x.bv.toNat &&& y.bv.toNat
  rw [UScalar.bv_and, BitVec.toNat_and]
end Refine.MoulinMajorityFull.Packed
